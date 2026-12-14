use core::fmt;

use super::{Challenge, SPOILER_MAX_STATES, Spoiler, SpoilerQuery, Steps};
use crate::{Error, Frame, Limits, Resource};

/// Strong bisimilarity on the supplied relations, ignoring atomic valuations.
#[derive(Debug, PartialEq, Eq)]
pub enum Comparison<'a> {
    /// A stable bisimulation contains the pair.
    Bisimilar,
    /// A spoiler graph whose root has minimum distinguishing depth.
    Apart(Spoiler<'a>),
}

/// Failed search. Partial output carries no verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchError {
    /// The two systems must use the same action alphabet.
    Alphabet,
    /// Invalid left table or world, or a limit on that input.
    Left(Error),
    /// Invalid right table or world, or a limit on that input.
    Right(Error),
    /// Insufficient pair storage or work.
    Resource(Error),
    /// No slot left for another challenge.
    Records,
    /// No space left for a complete reply list.
    Replies,
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Alphabet => f.write_str("different label counts"),
            Self::Left(e) => write!(f, "left system: {e}"),
            Self::Right(e) => write!(f, "right system: {e}"),
            Self::Resource(e) => e.fmt(f),
            Self::Records => f.write_str("challenge storage exhausted"),
            Self::Replies => f.write_str("reply storage exhausted"),
        }
    }
}

impl core::error::Error for SearchError {}

struct Work {
    used: usize,
    limit: usize,
}

impl Work {
    fn charge(&mut self, amount: usize) -> Result<(), SearchError> {
        self.used = Resource::Work
            .add(self.used, amount)
            .map_err(SearchError::Resource)?;
        Resource::Work
            .check(self.used, self.limit)
            .map_err(SearchError::Resource)
    }
}

// One bit per eliminated pair in both directions. A whole round becomes
// visible at once, so every cited reply has strictly smaller rank.
struct Apart {
    left: [u64; SPOILER_MAX_STATES],
    right: [u64; SPOILER_MAX_STATES],
}

fn targets(mut mask: u64) -> impl Iterator<Item = usize> {
    core::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let target = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(target)
    })
}

struct Win {
    label: usize,
    from_left: bool,
    target: usize,
    defenders: u64,
}

impl Apart {
    fn winning_move(
        &self,
        left: &[Steps],
        right: &[Steps],
        p: usize,
        q: usize,
        work: &mut Work,
    ) -> Result<Option<Win>, SearchError> {
        for (label, (a, b)) in left.iter().zip(right).enumerate() {
            work.charge(1)?;
            let l = a.targets(p);
            let r = b.targets(q);
            for (from_left, moves, defenders, lost) in
                [(true, l, r, &self.left), (false, r, l, &self.right)]
            {
                for target in targets(moves) {
                    work.charge(1)?;
                    if defenders & !lost[target] == 0 {
                        return Ok(Some(Win {
                            label,
                            from_left,
                            target,
                            defenders,
                        }));
                    }
                }
            }
        }
        Ok(None)
    }
}

/// Computes the greatest bisimulation by eliminating losing pairs in rounds.
///
/// The label slices must have the same nonzero length and label order.
/// `indices` needs one entry per cross-system pair. [`super::SpoilerBudget::for_sizes`]
/// gives sufficient record and reply capacities. Smaller buffers may succeed.
/// On refusal, scratch and partial outputs are unspecified.
///
/// Frame limits apply per system. `cells` also bounds the pair table. Work
/// counts input rows, pair visits, labels tried, moves tried, and citations
/// written. Each round either eliminates a pair or establishes a fixed point.
/// No allocation or recursion is used.
pub fn compare<'a>(
    left: &[Steps],
    right: &[Steps],
    query: SpoilerQuery,
    limits: Limits,
    indices: &mut [usize],
    records: &'a mut [Challenge],
    replies: &'a mut [usize],
) -> Result<Comparison<'a>, SearchError> {
    if left.len() != right.len() {
        return Err(SearchError::Alphabet);
    }
    let mut work = Work {
        used: 0,
        limit: limits.work,
    };
    let mut validate = |table: &[Steps], world, side: fn(Error) -> SearchError| {
        let frame = Frame::from_steps(
            table,
            Limits {
                work: limits.work - work.used,
                ..limits
            },
        )
        .map_err(side)?;
        work.charge(frame.worlds() * frame.labels())?;
        if world >= frame.worlds() {
            return Err(side(Error::World(world)));
        }
        Ok(frame.worlds())
    };
    let n = validate(left, query.left, SearchError::Left)?;
    let m = validate(right, query.right, SearchError::Right)?;
    let pairs = n * m; // Each side has at most 64 states.
    Resource::Cells
        .check(pairs, limits.cells)
        .map_err(SearchError::Resource)?;
    if indices.len() < pairs {
        return Err(SearchError::Resource(Error::Scratch {
            required: pairs,
            actual: indices.len(),
        }));
    }

    let mut apart = Apart {
        left: [0; SPOILER_MAX_STATES],
        right: [0; SPOILER_MAX_STATES],
    };
    let mut count = 0;
    let mut next_reply = 0;
    let mut depth = 1;
    loop {
        let start = count;
        for p in 0..n {
            for q in 0..m {
                work.charge(1)?;
                if apart.left[p] & (1 << q) != 0 {
                    continue;
                }
                let Some(win) = apart.winning_move(left, right, p, q, &mut work)? else {
                    continue;
                };
                let slot = records.get_mut(count).ok_or(SearchError::Records)?;
                let len = win.defenders.count_ones() as usize;
                work.charge(len)?;
                if len > replies.len() - next_reply {
                    return Err(SearchError::Replies);
                }
                *slot = Challenge {
                    left: p,
                    right: q,
                    label: win.label,
                    from_left: win.from_left,
                    target: win.target,
                    replies_start: next_reply,
                    replies_len: len,
                    depth,
                };
                for reply in targets(win.defenders) {
                    let (x, y) = if win.from_left {
                        (win.target, reply)
                    } else {
                        (reply, win.target)
                    };
                    // The winning mask guarantees a record in a prior round.
                    replies[next_reply] = indices[x * m + y];
                    next_reply += 1;
                }
                indices[p * m + q] = count;
                count += 1;
                if p == query.left && q == query.right {
                    return Ok(Comparison::Apart(Spoiler {
                        challenges: &records[..count],
                        replies: &replies[..next_reply],
                        root: count - 1,
                    }));
                }
            }
        }
        if start == count {
            return Ok(Comparison::Bisimilar);
        }
        for record in &records[start..count] {
            apart.left[record.left] |= 1 << record.right;
            apart.right[record.right] |= 1 << record.left;
        }
        depth += 1;
    }
}
