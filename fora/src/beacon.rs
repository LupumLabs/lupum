//! The anti-entropy summary, and how a store compares with one.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter;
use core::num::NonZeroU32;

use minerva::metis::Dot;
use rhapsody::domain::{DotRuns, Fingerprint, Record as _, Run, Told};

use crate::causal::Causal;
use crate::delta::Delta;
use crate::id::BoardId;
use crate::limits::Refusal;
use crate::record::Sealed;
use crate::wire::{self, DecodeError};

/// What a board has seen and what survives of that, range by range.
///
/// It cuts the dots into rows: about √n of them for n runs and live records, or as many as surely fit a
/// small frame. An answer to one difference repeats one row at most. Boards that agree owe each other
/// nothing, and under the same limits they say the same.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Beacon {
    board_id: BoardId,
    total_runs: u64,
    total_live: u64,
    whole_digest: [u8; 16],
    listed: DotRuns,
    rows: Vec<Row>,
}

/// One range of dots, up to where the next row begins. The last has no end, and nothing was seen
/// before the first.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Row {
    pub(crate) from: Dot,
    /// Whether the beacon lists the runs seen here. If not, the print is of them too.
    pub(crate) is_listed: bool,
    /// How many records are live here. A record can leave a print as it was, and never this.
    pub(crate) live: u64,
    pub(crate) print: Fingerprint,
}

impl Beacon {
    /// Refuses rows that do not ascend, runs outside listed rows, or whole-board summary headers
    /// that contradict the rows.
    pub(crate) fn new(
        board_id: BoardId,
        total_runs: u64,
        total_live: u64,
        whole_digest: [u8; 16],
        listed: DotRuns,
        rows: Vec<Row>,
    ) -> Result<Self, DecodeError> {
        if !rows.is_sorted_by(|one, next| one.from < next.from) {
            return Err(DecodeError::NotCanonical("beacon rows descend"));
        }
        // The rows that a run lies in: that of its first dot, and any that begins before its end.
        let is_inside = |run: Run| {
            let begun = |by: Dot| rows.partition_point(|row| row.from <= by);
            let first = begun(run.first()).checked_sub(1);
            first.is_some_and(|first| {
                rows[first..begun(run.last())]
                    .iter()
                    .all(|row| row.is_listed)
            })
        };
        if !listed.runs().all(is_inside) {
            return Err(DecodeError::NotCanonical("run in no row that lists it"));
        }
        let row_live = rows
            .iter()
            .try_fold(0u64, |sum, row| sum.checked_add(row.live));
        let summary_ok = (!rows.is_empty() || total_runs == 0)
            && (total_runs != 0 || (total_live == 0 && whole_digest == [0; 16]))
            && row_live == Some(total_live);
        if !summary_ok {
            return Err(DecodeError::NotCanonical(
                "beacon summary disagrees with rows",
            ));
        }
        Ok(Self {
            board_id,
            total_runs,
            total_live,
            whole_digest,
            listed,
            rows,
        })
    }

    /// The board this beacon summarizes.
    #[must_use]
    pub const fn board_id(&self) -> BoardId {
        self.board_id
    }

    /// Whole-board summary `(total_runs, total_live, whole_digest)`.
    pub(crate) const fn whole_summary(&self) -> (u64, u64, [u8; 16]) {
        (self.total_runs, self.total_live, self.whole_digest)
    }

    /// The runs of every row that lists them.
    pub(crate) const fn listed(&self) -> &DotRuns {
        &self.listed
    }

    pub(crate) fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// Encodes the beacon as one frame.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        wire::encode_beacon(self)
    }
}

impl Causal {
    /// A summary of at most `max` bytes, which must have room for a message.
    ///
    /// Each row but the last covers about as many runs and live records as there are rows, and more
    /// where so many rows might not fit. A row lists its runs where these take less room than its live
    /// records, which an answer would otherwise repeat, and no more than an even share of the room that
    /// is left when the longest rows are set aside for the rest.
    pub(crate) fn beacon(&self, board_id: BoardId, max: usize) -> Beacon {
        let room = max - wire::BEACON_OVERHEAD;
        let count = self.seen().run_count() + self.live_len();
        // At least two, as a run and its first record share a dot, and no two rows may.
        let each = (count.isqrt() + 1).max(count.div_ceil(room / wire::ROW));
        let mut left = count.div_ceil(each);
        let mut spare = room - left * wire::ROW;
        let (mut listed, mut rows) = (DotRuns::new(), Vec::with_capacity(left));
        let (mut items, mut tail) = (self.items().peekable(), None);
        while let Some(from) = items.peek().map(Item::dot) {
            let mut part = Part::starting(tail);
            items.by_ref().take(each).for_each(|item| part.push(item));
            tail = items.peek().and_then(|next| part.cut(next.dot()));

            let cost: usize = part.runs.iter().map(|run| wire::run_len(*run)).sum();
            let records: usize = part.live.iter().map(|(_, held)| held.encoded_len()).sum();
            let is_listed = cost < records && cost <= spare / left;
            let row = part.row(from, is_listed);
            if is_listed {
                part.runs.iter().for_each(|run| listed.insert(*run));
                spare -= cost;
            }
            spare += wire::ROW - wire::row_len(&row);
            left -= 1;
            rows.push(row);
        }
        let (total_runs, total_live, whole_digest) = self.whole_summary();
        Beacon::new(board_id, total_runs, total_live, whole_digest, listed, rows)
            .expect("rows ascend, cover what they list, and match whole summary")
    }

    /// What brings the beacon's sender up to this store.
    ///
    /// Returns immediately in O(1) when the whole-board summary `(run_count, live_count,
    /// whole_digest)` matches. Otherwise compares row by row, falling back to sending full board
    /// state only on a contradiction where the whole-board header disagrees yet every row matched
    /// with zero novel local spans and all peer listed runs covered.
    pub(crate) fn owed(&self, board_id: BoardId, peer: &Beacon) -> Result<Delta, Refusal> {
        self.owed_impl(board_id, peer, None)
    }

    /// As [`owed`](Self::owed), restricted strictly to dots authored by `station`.
    pub(crate) fn owed_station(
        &self,
        board_id: BoardId,
        peer: &Beacon,
        station: NonZeroU32,
    ) -> Result<Delta, Refusal> {
        self.owed_impl(board_id, peer, Some(station))
    }

    fn owed_impl(
        &self,
        board_id: BoardId,
        peer: &Beacon,
        only_station: Option<NonZeroU32>,
    ) -> Result<Delta, Refusal> {
        if peer.board_id() != board_id {
            return Err(Refusal::WrongBoard {
                expected: board_id,
                actual: peer.board_id(),
            });
        }
        if self.whole_summary() == peer.whole_summary() {
            return Ok(Delta::empty(board_id));
        }
        let admits_station = |station: u32| only_station.is_none_or(|want| station == want.get());
        let (mut spans, mut told) = (DotRuns::new(), BTreeMap::new());
        let mut all_same = true;
        for (row, part) in self.parts(peer.rows()) {
            let (novel, rest) = part.beside(row, peer.listed());
            if novel.is_empty() && rest == Rest::Same {
                continue;
            }
            all_same = false;
            let mut untold = DotRuns::new();
            for &(dot, held) in &part.live {
                if !admits_station(dot.station()) {
                    continue;
                }
                let claim = if novel.contains(dot) {
                    Told::Live(Arc::clone(held))
                } else if rest == Rest::Level {
                    Told::Withheld(held.fingerprint())
                } else {
                    untold.insert(dot.into());
                    continue;
                };
                let _ = told.insert(dot, claim);
            }
            let row_spans = match rest {
                Rest::Same => novel,
                Rest::Level | Rest::Uneven => part.seen().difference(&untold),
            };
            if only_station.is_some() {
                for run in row_spans.runs().filter(|run| admits_station(run.station())) {
                    spans.insert(run);
                }
            } else {
                spans.extend(&row_spans);
            }
        }
        if all_same && self.seen().covers(peer.listed()) {
            if let Some(want) = only_station {
                let want = want.get();
                let authored_spans: DotRuns = self
                    .seen()
                    .runs()
                    .filter(|run| run.station() == want)
                    .collect();
                let authored_told: BTreeMap<Dot, Told<Arc<Sealed>>> = self
                    .live()
                    .filter(|(dot, _)| dot.station() == want)
                    .map(|(dot, held)| (dot, Told::Live(Arc::clone(held))))
                    .collect();
                return Ok(Delta::from_parts(board_id, authored_spans, authored_told));
            }
            return Ok(Delta::new(board_id, self.snapshot_change()));
        }
        Ok(Delta::from_parts(board_id, spans, told))
    }

    /// Whether the beacon's sender may know something this store does not.
    pub(crate) fn is_behind(&self, board_id: BoardId, peer: &Beacon) -> Result<bool, Refusal> {
        if peer.board_id() != board_id {
            return Err(Refusal::WrongBoard {
                expected: board_id,
                actual: peer.board_id(),
            });
        }
        if self.whole_summary() == peer.whole_summary() {
            return Ok(false);
        }
        if !self.seen().covers(peer.listed()) {
            return Ok(true);
        }
        let mut has_novel = false;
        for (row, part) in self.parts(peer.rows()) {
            let (novel, rest) = part.beside(row, peer.listed());
            if rest != Rest::Same {
                return Ok(true);
            }
            has_novel |= !novel.is_empty();
        }
        // Contradiction: whole-board header disagreed yet row walk found complete agreement.
        Ok(!has_novel)
    }

    /// What lies before the first of these rows, and then in each.
    pub(crate) fn parts<'a>(
        &'a self,
        rows: &'a [Row],
    ) -> impl Iterator<Item = (Option<&'a Row>, Part<'a>)> {
        let ends = rows.iter().map(|row| Some(row.from)).chain([None]);
        let rows = iter::once(None).chain(rows.iter().map(Some));
        let (mut items, mut tail) = (self.items().peekable(), None);
        rows.zip(ends).map(move |(row, end)| {
            let mut part = Part::starting(tail);
            let comes_before = |item: &Item<'_>| end.is_none_or(|end| item.dot() < end);
            while let Some(item) = items.next_if(comes_before) {
                part.push(item);
            }
            tail = end.and_then(|end| part.cut(end));
            (row, part)
        })
    }

    /// Every run seen and every live record, in dot order.
    fn items(&self) -> impl Iterator<Item = Item<'_>> {
        let mut runs = self.seen().runs().peekable();
        let mut live = self.live().peekable();
        iter::from_fn(move || {
            let dot = live.peek().map(|(dot, _)| *dot);
            let run = runs.next_if(|run| dot.is_none_or(|dot| run.first() <= dot));
            let live = || live.next().map(|(dot, held)| Item::Live(dot, held));
            run.map(Item::Run).or_else(live)
        })
    }
}

/// A run that a store has seen, or a live record in it. The run comes first.
enum Item<'a> {
    Run(Run),
    Live(Dot, &'a Arc<Sealed>),
}

impl Item<'_> {
    const fn dot(&self) -> Dot {
        match self {
            Self::Run(run) => run.first(),
            Self::Live(dot, _) => *dot,
        }
    }
}

/// What a store holds in one range of dots, in dot order.
pub(crate) struct Part<'a> {
    pub(crate) runs: Vec<Run>,
    pub(crate) live: Vec<(Dot, &'a Arc<Sealed>)>,
}

/// How a part compares with its row in what the beacon's sender is known to have seen there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Rest {
    Same,
    /// It differs, and as many records are live.
    Level,
    /// It differs, and not as many are live, or all that is here is told anyway.
    Uneven,
}

impl<'a> Part<'a> {
    /// `tail` is what the part before had to leave of its last run.
    fn starting(tail: Option<Run>) -> Self {
        Self {
            runs: Vec::from_iter(tail),
            live: Vec::new(),
        }
    }

    fn push(&mut self, item: Item<'a>) {
        match item {
            Item::Run(run) => self.runs.push(run),
            Item::Live(dot, held) => self.live.push((dot, held)),
        }
    }

    /// Ends the part before `end`, and returns what its last run has from there on.
    fn cut(&mut self, end: Dot) -> Option<Run> {
        let run = self.runs.pop_if(|run| end <= run.last())?;
        self.runs.extend(wire::up_to(run.first(), end));
        Run::new(end, run.last())
    }

    pub(crate) fn seen(&self) -> DotRuns {
        self.runs.iter().copied().collect()
    }

    /// The row that speaks for this part.
    pub(crate) fn row(&self, from: Dot, is_listed: bool) -> Row {
        let runs = if is_listed { &[] } else { &*self.runs };
        Row {
            from,
            is_listed,
            live: self.live.len() as u64,
            print: print(runs, &self.live),
        }
    }

    /// Compares the part with the row of its range, or with none before the first. Returns what was
    /// seen here and is not known to have been seen there, and how the rest compares.
    fn beside(&self, row: Option<&Row>, listed: &DotRuns) -> (DotRuns, Rest) {
        let Some(row) = row else {
            return (self.seen(), Rest::Same);
        };
        if !row.is_listed {
            let is_same = self.row(row.from, false) == *row;
            return if is_same {
                (DotRuns::new(), Rest::Same)
            } else {
                (self.seen(), Rest::Uneven)
            };
        }
        let novel = self.seen().difference(listed);
        let known = || self.live.iter().filter(|(dot, _)| !novel.contains(*dot));
        let rest = if known().count() as u64 != row.live {
            Rest::Uneven
        } else if print(&[], known()) != row.print {
            Rest::Level
        } else {
            Rest::Same
        };
        (novel, rest)
    }
}

/// The print of a row, as `src/wire.rs` defines it.
fn print<'a>(
    runs: &[Run],
    live: impl IntoIterator<Item = &'a (Dot, &'a Arc<Sealed>)>,
) -> Fingerprint {
    let start = Fingerprint::from_bits(runs.len() as u64);
    let runs = runs.iter().map(|run| (run.first(), run.last().counter()));
    let live = live.into_iter();
    let live = live.map(|(dot, held)| (*dot, held.fingerprint().to_bits()));
    runs.chain(live).fold(start, |print, (dot, word)| {
        let words = [print.to_bits(), dot.station().into(), dot.counter(), word];
        Fingerprint::of(words.map(u64::to_le_bytes).as_flattened())
    })
}
