//! Negative certificates over bounded labelled transition tables.
//!
//! A spoiler graph records one real challenge at each pair and cites an earlier
//! record for every reply. [`Spoiler::check`] recomputes these obligations,
//! rejects repeated pairs and duplicate replies, and verifies each depth as one
//! more than its deepest citation. Acceptance proves the root pair apart, hence
//! non-bisimilar.
//!
//! [`Steps`] holds one label's relation over at most [`SPOILER_MAX_STATES`]
//! states. Both systems use the same label order. The raw checker accepts valid
//! graphs of any height and reports verified witness depth, not minimum rank.
//! Distinct pair keys bound accepted records by `n * m`; exact reply coverage
//! bounds the citations read per accepted record by per-label branching.
//! Unused reply storage does not contribute to the graph's edges.
//!
//! [`Spoiler::check_with_budget`] binds a requested pair and limits labels,
//! supplied records, supplied reply storage, and depth. [`SpoilerBudget::for_sizes`]
//! gives a complete envelope: some witness of every apart pair fits, with depth
//! at most `n + m - 1`. Smaller operational limits may refuse every witness.
//! Invalid evidence and resource refusals never establish bisimilarity.
//! Certificate search and authenticated table identity belong to the caller.

mod budget;
pub use budget::{SpoilerBudget, SpoilerQuery, SpoilerRefusal, SpoilerResource};

/// The largest state count a [`Steps`] carries: the width of a row.
pub const SPOILER_MAX_STATES: usize = 64;

/// The step relation of one label over `states` states.
///
/// `rows[source]` holds bit `target` exactly when `source` steps to `target`
/// under the label. Rows of states at or beyond `states`, and bits at or
/// beyond `states` in any row, are clear. A labelled system is a slice of
/// these, one per label, all over one state count.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Steps {
    states: usize,
    rows: [u64; SPOILER_MAX_STATES],
}

impl Steps {
    /// The empty relation over `states` states: no state steps.
    ///
    /// Returns `None` when `states` is zero or exceeds
    /// [`SPOILER_MAX_STATES`].
    #[must_use]
    pub const fn empty(states: usize) -> Option<Self> {
        if states == 0 || states > SPOILER_MAX_STATES {
            return None;
        }
        Some(Self {
            states,
            rows: [0u64; SPOILER_MAX_STATES],
        })
    }

    /// The number of states the relation ranges over.
    #[must_use]
    pub const fn states(&self) -> usize {
        self.states
    }

    /// Records the step from `source` to `target`, and reports whether both
    /// states are in range. Out-of-range states leave the relation unchanged.
    #[must_use]
    pub const fn connect(&mut self, source: usize, target: usize) -> bool {
        if source < self.states && target < self.states {
            self.rows[source] |= 1u64 << target;
            true
        } else {
            false
        }
    }

    /// Whether `source` steps to `target`. States out of range step nowhere.
    #[must_use]
    pub const fn steps(&self, source: usize, target: usize) -> bool {
        source < self.states && target < self.states && self.rows[source] & (1u64 << target) != 0
    }

    /// The targets of `source`, as a row mask; empty out of range.
    #[must_use]
    pub const fn targets(&self, source: usize) -> u64 {
        if source < self.states {
            self.rows[source]
        } else {
            0
        }
    }
}

/// One record of a spoiler graph: a pair, the spoiler's challenge at it, the
/// records answering every reply, and the depth the record claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Challenge {
    /// The pair's state in the left system.
    pub left: usize,
    /// The pair's state in the right system.
    pub right: usize,
    /// The label of the challenging step.
    pub label: usize,
    /// Whether the left state moves; otherwise the right state moves.
    pub from_left: bool,
    /// The target of the challenging step, in the mover's system.
    pub target: usize,
    /// The offset of the record's reply indices in the reply slice.
    pub replies_start: usize,
    /// The number of reply indices.
    pub replies_len: usize,
    /// The claimed depth: one more than the largest depth of a cited record,
    /// `1` at a record with no reply.
    pub depth: usize,
}

/// A spoiler graph: the negative certificate that a pair is not bisimilar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spoiler<'a> {
    /// The records, in an order where every citation points backwards.
    pub challenges: &'a [Challenge],
    /// The reply indices of every record, concatenated.
    pub replies: &'a [usize],
    /// The index of the record of the queried pair.
    pub root: usize,
}

/// Why the systems or the certificate cannot be checked at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    /// The two systems carry different label counts, or no label.
    Alphabet,
    /// A system's state count is zero, exceeds the width, or differs
    /// between its labels.
    States,
    /// The root index is not a record.
    Root,
}

/// The local obligation a record failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    /// The pair names a state outside its system.
    State,
    /// The label is outside the alphabet.
    Label,
    /// The pair already has a record.
    Repeated,
    /// The challenged target is out of range or not a step.
    Target,
    /// The reply range lies outside the reply slice.
    Replies,
    /// A cited record is not earlier.
    Later,
    /// A cited record does not carry the challenged target.
    Key,
    /// A cited record's reply state is not a step of the defender.
    Invented,
    /// Two cited records carry the same reply.
    Duplicate,
    /// Some reply of the defender is not cited.
    Omitted,
    /// The claimed depth is not one more than the deepest cited record.
    Depth,
}

/// The outcome of checking a spoiler graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Verdict {
    /// Every record checked. The root pair is not bisimilar, and `depth` is
    /// the verified height of the root record, an upper bound on the pair's
    /// rank.
    Apart {
        /// The verified height of the root record.
        depth: usize,
    },
    /// Record `record` failed a local obligation. Nothing about the pair
    /// follows.
    Invalid {
        /// The index of the failing record.
        record: usize,
        /// The obligation it failed.
        fault: Fault,
    },
    /// The inputs lie outside the checkable shape. Nothing about the pair
    /// follows.
    Malformed(Shape),
}

impl Spoiler<'_> {
    /// Checks the graph against `left` and `right`, one [`Steps`] per label
    /// each.
    ///
    /// [`Verdict::Apart`] proves the root pair non-bisimilar in the two
    /// systems and reports the verified depth of the root record. Every other
    /// verdict proves nothing about the pair. Work is linear in the labels,
    /// records, and citations read before the verdict.
    #[must_use]
    pub const fn check(&self, left: &[Steps], right: &[Steps]) -> Verdict {
        check_parts(left, right, self.challenges, self.replies, self.root)
    }
}

/// Whether every relation of a system carries `states` states.
const fn same_states(system: &[Steps], states: usize) -> bool {
    let mut label = 0;
    while label < system.len() {
        if system[label].states != states {
            return false;
        }
        label += 1;
    }
    true
}

/// The state counts of two systems over one alphabet, once the shape checks
/// pass: at least one label, equal label counts, a root that names a record,
/// and one state count per system within the width.
const fn shape(
    left: &[Steps],
    right: &[Steps],
    records: usize,
    root: usize,
) -> Result<(usize, usize), Shape> {
    let labels = left.len();
    if labels == 0 || right.len() != labels {
        return Err(Shape::Alphabet);
    }
    let left_states = left[0].states;
    let right_states = right[0].states;
    if left_states == 0
        || left_states > SPOILER_MAX_STATES
        || right_states == 0
        || right_states > SPOILER_MAX_STATES
    {
        return Err(Shape::States);
    }
    if root >= records {
        return Err(Shape::Root);
    }
    if !same_states(left, left_states) || !same_states(right, right_states) {
        return Err(Shape::States);
    }
    Ok((left_states, right_states))
}

/// The replies `record` cites, as a mask over the defender's states, and the
/// deepest cited record: every cited record is earlier, carries the
/// challenged target, answers with a step of `defender`, and no reply is
/// cited twice. The reply range is the caller's to check.
const fn cited(
    record: &Challenge,
    challenges: &[Challenge],
    replies: &[usize],
    index: usize,
    defender: u64,
) -> Result<(u64, usize), Fault> {
    let mut covered = 0u64;
    let mut deepest = 0usize;
    let mut offset = 0;
    while offset < record.replies_len {
        let cited_index = replies[record.replies_start + offset];
        if cited_index >= index {
            return Err(Fault::Later);
        }
        let answer = challenges[cited_index];
        let (key, reply) = if record.from_left {
            (answer.left, answer.right)
        } else {
            (answer.right, answer.left)
        };
        if key != record.target {
            return Err(Fault::Key);
        }
        if defender & (1u64 << reply) == 0 {
            return Err(Fault::Invented);
        }
        if covered & (1u64 << reply) != 0 {
            return Err(Fault::Duplicate);
        }
        covered |= 1u64 << reply;
        if answer.depth > deepest {
            deepest = answer.depth;
        }
        offset += 1;
    }
    Ok((covered, deepest))
}

/// The local obligations of record `index`, against the records before it.
/// `seen` holds the pairs of those records.
const fn check_record(
    left: &[Steps],
    right: &[Steps],
    challenges: &[Challenge],
    replies: &[usize],
    index: usize,
    seen: &[u64; SPOILER_MAX_STATES],
) -> Result<(), Fault> {
    let record = challenges[index];
    let left_states = left[0].states;
    let right_states = right[0].states;
    if record.left >= left_states || record.right >= right_states {
        return Err(Fault::State);
    }
    if record.label >= left.len() {
        return Err(Fault::Label);
    }
    if seen[record.left] & (1u64 << record.right) != 0 {
        return Err(Fault::Repeated);
    }
    let (mover, defender, bound) = if record.from_left {
        (
            left[record.label].rows[record.left],
            right[record.label].rows[record.right],
            left_states,
        )
    } else {
        (
            right[record.label].rows[record.right],
            left[record.label].rows[record.left],
            right_states,
        )
    };
    if record.target >= bound || mover & (1u64 << record.target) == 0 {
        return Err(Fault::Target);
    }
    if record.replies_start > replies.len()
        || record.replies_len > replies.len() - record.replies_start
    {
        return Err(Fault::Replies);
    }
    let (covered, deepest) = match cited(&record, challenges, replies, index, defender) {
        Ok(found) => found,
        Err(fault) => return Err(fault),
    };
    if covered != defender {
        return Err(Fault::Omitted);
    }
    if record.depth == 0 || record.depth - 1 != deepest {
        return Err(Fault::Depth);
    }
    Ok(())
}

/// Every record in order, each against the records before it; the first
/// failing record and its fault, if any.
const fn check_records(
    left: &[Steps],
    right: &[Steps],
    challenges: &[Challenge],
    replies: &[usize],
) -> Result<(), (usize, Fault)> {
    let mut seen = [0u64; SPOILER_MAX_STATES];
    let mut index = 0;
    while index < challenges.len() {
        if let Err(fault) = check_record(left, right, challenges, replies, index, &seen) {
            return Err((index, fault));
        }
        seen[challenges[index].left] |= 1u64 << challenges[index].right;
        index += 1;
    }
    Ok(())
}

/// The checker over its parts: the shape, then every record in order.
const fn check_parts(
    left: &[Steps],
    right: &[Steps],
    challenges: &[Challenge],
    replies: &[usize],
    root: usize,
) -> Verdict {
    if let Err(shape) = shape(left, right, challenges.len(), root) {
        return Verdict::Malformed(shape);
    }
    match check_records(left, right, challenges, replies) {
        Err((record, fault)) => Verdict::Invalid { record, fault },
        Ok(()) => Verdict::Apart {
            depth: challenges[root].depth,
        },
    }
}

// A free-standing root keeps Charon selection on the shipped checker.
#[allow(dead_code)]
pub(super) const fn spoiler_check_extraction_root(
    left: &[Steps],
    right: &[Steps],
    challenges: &[Challenge],
    replies: &[usize],
    root: usize,
) -> Verdict {
    check_parts(left, right, challenges, replies, root)
}

// Charon selects free functions. Include both ways to build packed rows.
#[allow(dead_code)]
const fn steps_extraction_root(
    states: usize,
    relation: &mut Steps,
    source: usize,
    target: usize,
) -> (Option<Steps>, bool) {
    (Steps::empty(states), relation.connect(source, target))
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::{Challenge, Fault, SPOILER_MAX_STATES, Shape, Spoiler, Steps, Verdict};
    use alloc::vec::Vec;

    /// A system from successor lists: `sys[state][label]` are the targets.
    fn system(sys: &[&[&[usize]]]) -> Vec<Steps> {
        let labels = sys[0].len();
        (0..labels)
            .map(|label| {
                let mut steps = Steps::empty(sys.len()).expect("within the width");
                for (source, rows) in sys.iter().enumerate() {
                    for &target in rows[label] {
                        assert!(steps.connect(source, target));
                    }
                }
                steps
            })
            .collect()
    }

    /// `a.(b + c)`: `0 -a-> 1`, `1 -b-> 2`, `1 -c-> 3`.
    fn late() -> Vec<Steps> {
        system(&[
            &[&[1], &[], &[]],
            &[&[], &[2], &[3]],
            &[&[], &[], &[]],
            &[&[], &[], &[]],
        ])
    }

    /// `a.b + a.c`: `0 -a-> 1`, `0 -a-> 2`, `1 -b-> 3`, `2 -c-> 4`.
    fn early() -> Vec<Steps> {
        system(&[
            &[&[1, 2], &[], &[]],
            &[&[], &[3], &[]],
            &[&[], &[], &[4]],
            &[&[], &[], &[]],
            &[&[], &[], &[]],
        ])
    }

    const fn record(
        pair: (usize, usize),
        label: usize,
        from_left: bool,
        target: usize,
        replies: (usize, usize),
        depth: usize,
    ) -> Challenge {
        Challenge {
            left: pair.0,
            right: pair.1,
            label,
            from_left,
            target,
            replies_start: replies.0,
            replies_len: replies.1,
            depth,
        }
    }

    /// The graph separating the two roots: challenge `a` from the left, then
    /// each reply lacks one of `b` and `c`.
    fn graph() -> (Vec<Challenge>, Vec<usize>) {
        let challenges = alloc::vec![
            record((1, 1), 2, true, 3, (0, 0), 1),
            record((1, 2), 1, true, 2, (0, 0), 1),
            record((0, 0), 0, true, 1, (0, 2), 2),
        ];
        (challenges, alloc::vec![0, 1])
    }

    fn verdict(challenges: &[Challenge], replies: &[usize], root: usize) -> Verdict {
        Spoiler {
            challenges,
            replies,
            root,
        }
        .check(&late(), &early())
    }

    #[test]
    fn steps_record_and_read_within_range() {
        let mut steps = Steps::empty(3).expect("in range");
        assert_eq!(steps.states(), 3);
        assert!(steps.connect(0, 2));
        assert!(!steps.connect(3, 0));
        assert!(!steps.connect(0, 3));
        assert!(steps.steps(0, 2));
        assert!(!steps.steps(2, 0));
        assert!(!steps.steps(3, 0));
        assert_eq!(steps.targets(0), 0b100);
        assert_eq!(steps.targets(3), 0);
        assert!(Steps::empty(0).is_none());
        assert!(Steps::empty(SPOILER_MAX_STATES + 1).is_none());
        assert!(Steps::empty(SPOILER_MAX_STATES).is_some());
    }

    #[test]
    fn the_graph_is_apart_at_depth_two() {
        let (challenges, replies) = graph();
        assert_eq!(
            verdict(&challenges, &replies, 2),
            Verdict::Apart { depth: 2 }
        );
        assert_eq!(
            verdict(&challenges, &replies, 0),
            Verdict::Apart { depth: 1 }
        );
    }

    #[test]
    fn every_local_obligation_is_enforced() {
        let (challenges, replies) = graph();
        let invalid = |record: usize, fault: Fault| Verdict::Invalid { record, fault };

        let mut omitted = challenges.clone();
        omitted[2].replies_len = 1;
        assert_eq!(verdict(&omitted, &replies, 2), invalid(2, Fault::Omitted));

        let mut later = challenges.clone();
        later[2].replies_len = 1;
        assert_eq!(verdict(&later, &[2], 2), invalid(2, Fault::Later));

        let mut repeated = challenges.clone();
        repeated[1] = record((1, 1), 2, true, 3, (0, 0), 1);
        assert_eq!(verdict(&repeated, &replies, 2), invalid(1, Fault::Repeated));

        let mut depth = challenges.clone();
        depth[2].depth = 3;
        assert_eq!(verdict(&depth, &replies, 2), invalid(2, Fault::Depth));
        depth[2].depth = 0;
        assert_eq!(verdict(&depth, &replies, 2), invalid(2, Fault::Depth));

        let mut target = challenges.clone();
        target[2].target = 2;
        assert_eq!(verdict(&target, &replies, 2), invalid(2, Fault::Target));
        target[2].target = 9;
        assert_eq!(verdict(&target, &replies, 2), invalid(2, Fault::Target));

        let mut state = challenges.clone();
        state[0].left = 4;
        assert_eq!(verdict(&state, &replies, 2), invalid(0, Fault::State));
        state[0].left = 1;
        state[0].right = 5;
        assert_eq!(verdict(&state, &replies, 2), invalid(0, Fault::State));

        let mut label = challenges.clone();
        label[0].label = 3;
        assert_eq!(verdict(&label, &replies, 2), invalid(0, Fault::Label));

        let mut range = challenges.clone();
        range[2].replies_start = 1;
        assert_eq!(verdict(&range, &replies, 2), invalid(2, Fault::Replies));
        range[2].replies_start = 3;
        range[2].replies_len = 0;
        assert_eq!(verdict(&range, &replies, 2), invalid(2, Fault::Replies));

        assert_eq!(
            verdict(&challenges, &[0, 0], 2),
            invalid(2, Fault::Duplicate)
        );

        let mut key = challenges.clone();
        key[1].left = 2;
        key[1].label = 0;
        key[1].target = 1;
        key[1].replies_len = 0;
        assert_eq!(verdict(&key, &replies, 2), invalid(1, Fault::Target));
        let mut invented = challenges.clone();
        invented[1] = record((1, 3), 2, true, 3, (0, 0), 1);
        assert_eq!(verdict(&invented, &replies, 2), invalid(2, Fault::Invented));
        let mut mismatch = challenges;
        mismatch[1] = record((2, 2), 2, false, 4, (0, 0), 1);
        assert_eq!(verdict(&mismatch, &replies, 2), invalid(2, Fault::Key));
    }

    #[test]
    fn the_shape_is_checked_first() {
        let (challenges, replies) = graph();
        let spoiler = Spoiler {
            challenges: &challenges,
            replies: &replies,
            root: 2,
        };
        assert_eq!(
            spoiler.check(&late()[..2], &early()),
            Verdict::Malformed(Shape::Alphabet)
        );
        assert_eq!(spoiler.check(&[], &[]), Verdict::Malformed(Shape::Alphabet));
        let mut uneven = late();
        uneven[1] = Steps::empty(2).expect("in range");
        assert_eq!(
            spoiler.check(&uneven, &early()),
            Verdict::Malformed(Shape::States)
        );
        assert_eq!(
            Spoiler {
                challenges: &challenges,
                replies: &replies,
                root: 3,
            }
            .check(&late(), &early()),
            Verdict::Malformed(Shape::Root)
        );
    }

    #[test]
    fn an_empty_graph_has_no_root() {
        assert_eq!(verdict(&[], &[], 0), Verdict::Malformed(Shape::Root));
    }
}
