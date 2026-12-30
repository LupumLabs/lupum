//! Claims, changes, and admission into a retained history.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Reverse;
use core::fmt;
use core::num::NonZeroU32;
use core::ops::{Range, RangeInclusive};

use minerva::metis::{Anchor, Dot, Locus, RawDot, Rhapsody};

use super::run::{InsertionRun, tick_of};
use super::{DocumentId, Snapshot, TextDelta, TextError, TextLimits};
use crate::domain::{DotRuns, Run};

/// What a replica already holds, offered in exchange for what it lacks.
///
/// A claim lists each station's retained prefix and the removed runs within
/// it. Its size follows stations and removed runs, not document length. It
/// carries no text, authentication, or evidence of durability.
#[derive(Clone, PartialEq, Eq)]
pub struct Claim {
    document: DocumentId,
    // Strictly ascending by station; every end is nonzero.
    held: Vec<(u32, u64)>,
    // Every removed dot lies within its station's held prefix.
    removed: DotRuns,
}

impl Claim {
    pub(crate) fn try_new(
        document: DocumentId,
        held: Vec<(u32, u64)>,
        removed: DotRuns,
    ) -> Option<Self> {
        let ordered = held.windows(2).all(|pair| pair[0].0 < pair[1].0);
        let nonzero = held.iter().all(|&(_, end)| end != 0);
        if !ordered || !nonzero {
            return None;
        }
        let claim = Self {
            document,
            held,
            removed,
        };
        let covered = claim
            .removed
            .runs()
            .all(|run| run.last().counter() <= claim.held_by(run.station()));
        covered.then_some(claim)
    }

    /// Document and generation the claim describes.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.document
    }

    pub(crate) fn held(&self) -> &[(u32, u64)] {
        &self.held
    }

    pub(crate) const fn removed(&self) -> &DotRuns {
        &self.removed
    }

    pub(crate) fn held_by(&self, station: u32) -> u64 {
        self.held
            .binary_search_by_key(&station, |&(s, _)| s)
            .map_or(0, |index| self.held[index].1)
    }
}

impl fmt::Debug for Claim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Claim")
            .field("document", &self.document)
            .field("stations", &self.held.len())
            .field("removed", &self.removed.len())
            .finish()
    }
}

/// Edits to deliver to a peer: one local edit, or everything a claim lacks.
///
/// Its size follows the edits it carries. Delivery may repeat, overlap, or
/// arrive out of order. A replica refuses a change that builds on history it
/// does not hold, and recovers by sending a fresh [`Claim`].
#[derive(Clone)]
pub struct Change {
    document: DocumentId,
    // Maximal runs that some history could hold, ascending by first tick then
    // station. An anchor has a lower tick than its dependents, so it never
    // follows them.
    inserted: Vec<ChangeRun>,
    // Flat UTF-8 buffer referenced by visible runs in `inserted`.
    text: String,
    // Elements removed from history the peer is expected to hold.
    removed: DotRuns,
}

impl PartialEq for Change {
    fn eq(&self, other: &Self) -> bool {
        self.document == other.document
            && self.removed == other.removed
            && self.inserted.len() == other.inserted.len()
            && self.runs().eq(other.runs())
    }
}

impl Eq for Change {}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct ChangeRun {
    pub(crate) span: InsertionRun,
    // `(byte_start, byte_len)` within the owning `Change::text`, or nothing once removed.
    pub(crate) text: Option<(u32, NonZeroU32)>,
}

fn push_text(buffer: &mut String, slice: &str) -> (u32, NonZeroU32) {
    let start = u32::try_from(buffer.len()).expect("retained text fits u32 byte offsets");
    let len = u32::try_from(slice.len())
        .ok()
        .and_then(NonZeroU32::new)
        .expect("visible run has nonzero UTF-8 byte length");
    buffer.push_str(slice);
    (start, len)
}

impl ChangeRun {
    pub(crate) fn text<'a>(&self, buffer: &'a str) -> Option<&'a str> {
        self.text.map(|(start, len)| {
            let start = start as usize;
            &buffer[start..start + len.get() as usize]
        })
    }

    /// Each element with its locus and, unless since removed, its character.
    pub(crate) fn elements<'a>(
        &self,
        buffer: &'a str,
    ) -> impl Iterator<Item = (Dot, Locus, Option<char>)> + 'a {
        let span = self.span;
        let mut glyphs = self.text(buffer).map(str::chars);
        (0..span.len.get()).map(move |offset| {
            let glyph = glyphs.as_mut().and_then(Iterator::next);
            (span.dot_at(offset), span.locus_at(offset), glyph)
        })
    }

    fn start(
        dot: Dot,
        anchor: Anchor,
        tick: u64,
        glyph: Option<char>,
        buffer: &mut String,
    ) -> Self {
        let text = glyph.map(|ch| {
            let start = u32::try_from(buffer.len()).expect("retained text fits u32 byte offsets");
            buffer.push(ch);
            let len = NonZeroU32::new(ch.len_utf8() as u32).expect("char has nonzero UTF-8 length");
            (start, len)
        });
        Self {
            span: InsertionRun {
                first: dot,
                anchor,
                len: NonZeroU32::MIN,
                first_tick: tick,
            },
            text,
        }
    }

    // Whether an element would continue this run rather than start another.
    fn continues(&self, anchor: Anchor, tick: u64, visible: bool) -> bool {
        anchor == Anchor::After(self.span.last().into())
            && tick == self.span.last_tick() + 1
            && visible == self.text.is_some()
    }

    // The canonical successor of this run within one station.
    fn precedes(&self, next: &Self) -> bool {
        next.span.first.counter() == self.span.last().counter() + 1
            && next.span.first_tick > self.span.last_tick()
            && !self.continues(next.span.anchor, next.span.first_tick, next.text.is_some())
    }
}

/// Validates that decoded edits have their one canonical arrangement, returning
/// the inserted runs sorted by first dot for follow-up checks.
pub(crate) fn canonical_by_dot(
    inserted: &[ChangeRun],
    removed: &DotRuns,
) -> Option<Vec<ChangeRun>> {
    let mut previous = None;
    for run in inserted {
        let position = Some((run.span.first_tick, run.span.first.station()));
        if previous >= position || removed.intersects(run.span.dots()) {
            return None;
        }
        previous = position;
    }
    let mut by_dot = inserted.to_vec();
    by_dot.sort_unstable_by_key(|run| run.span.first);
    let ordered = by_dot.windows(2).all(|pair| {
        pair[0].span.first.station() != pair[1].span.first.station() || pair[0].precedes(&pair[1])
    });
    ordered.then_some(by_dot)
}

impl Change {
    /// Assembles a local edit. The removed dots precede the inserted run.
    pub(crate) fn from_edit(
        document: DocumentId,
        inserted: Option<(InsertionRun, String)>,
        removed: DotRuns,
    ) -> Self {
        match inserted {
            None => Self {
                document,
                inserted: Vec::new(),
                text: String::new(),
                removed,
            },
            Some((span, text)) => {
                let len = u32::try_from(text.len())
                    .ok()
                    .and_then(NonZeroU32::new)
                    .expect("local insertion run has nonzero UTF-8 byte length");
                let run = ChangeRun {
                    span,
                    text: Some((0, len)),
                };
                Self {
                    document,
                    inserted: alloc::vec![run],
                    text,
                    removed,
                }
            }
        }
    }

    /// Accepts decoded parts only in their one canonical arrangement.
    pub(crate) fn try_new(
        document: DocumentId,
        inserted: Vec<ChangeRun>,
        text: String,
        removed: DotRuns,
    ) -> Option<Self> {
        let valid_ranges = inserted.iter().all(|run| {
            run.text.is_none_or(|(start, len)| {
                let start = start as usize;
                start
                    .checked_add(len.get() as usize)
                    .and_then(|end| text.get(start..end))
                    .is_some()
            })
        });
        if !valid_ranges {
            return None;
        }
        let by_dot = canonical_by_dot(&inserted, &removed)?;
        // The change itself can show that an anchor's tick is too high. No
        // history could ever admit that anchor's dependent.
        let least_tick = |anchor| {
            let dot = Dot::try_from(anchor).ok()?;
            let after = by_dot.partition_point(|run| run.span.first <= dot);
            by_dot[after.checked_sub(1)?].span.least_tick(dot)
        };
        let consistent = inserted.iter().all(|run| {
            let floor = run.span.anchor.dot().and_then(least_tick);
            run.span.is_assignable() && floor.is_none_or(|floor| floor < run.span.first_tick)
        });
        consistent.then_some(Self {
            document,
            inserted,
            text,
            removed,
        })
    }

    /// Document and generation under which the change may be applied.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.document
    }

    /// Whether the change carries no edits.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.inserted.is_empty() && self.removed.is_empty()
    }

    pub(crate) fn inserted(&self) -> &[ChangeRun] {
        &self.inserted
    }

    pub(crate) fn text(&self) -> &str {
        &self.text
    }

    pub(crate) fn run_text(&self, run: &ChangeRun) -> Option<&str> {
        run.text(&self.text)
    }

    pub(crate) fn runs(&self) -> impl Iterator<Item = (InsertionRun, Option<&str>)> + '_ {
        self.inserted
            .iter()
            .map(|run| (run.span, run.text(&self.text)))
    }

    pub(crate) const fn removed(&self) -> &DotRuns {
        &self.removed
    }

    /// The largest of one station's counters that the change names, or zero.
    pub(crate) fn named_by(&self, station: u32) -> u64 {
        let named = self.named().filter(|dot| dot.station() == station);
        named.map(Dot::counter).max().unwrap_or(0)
    }

    /// Every anchor and the last dot of every run.
    ///
    /// Naming an element proves that its writer reached it. An anchor may be
    /// the only trace of births that a restored writer has lost.
    pub(crate) fn named(&self) -> impl Iterator<Item = Dot> + '_ {
        let inserted = self.inserted.iter().flat_map(|run| {
            let anchor = run.span.anchor.dot().and_then(|dot| dot.try_into().ok());
            [Some(run.span.last()), anchor].into_iter().flatten()
        });
        inserted.chain(self.removed.runs().map(Run::last))
    }
}

/// The whole history as a change, which suits any replica.
impl From<&Snapshot> for Change {
    fn from(snapshot: &Snapshot) -> Self {
        snapshot.history()
    }
}

impl fmt::Debug for Change {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let inserted: u64 = self
            .inserted
            .iter()
            .map(|run| u64::from(run.span.len.get()))
            .sum();
        f.debug_struct("Change")
            .field("document", &self.document)
            .field("inserted", &inserted)
            .field("removed", &self.removed.len())
            .finish()
    }
}

/// Metadata for one canonical snapshot history run, without cloning visible text.
#[derive(Clone, Copy)]
pub(crate) struct HistoryRun {
    pub(crate) span: InsertionRun,
    /// UTF-8 byte length of visible characters in `span`, or `None` if tombstoned.
    pub(crate) text_bytes: Option<u32>,
}

impl Snapshot {
    /// Collects canonical history run headers (sorted by `(first_tick, station)`)
    /// without materializing a flat `String` copy of visible text.
    pub(crate) fn history_runs(&self) -> Vec<HistoryRun> {
        let mut runs = Vec::with_capacity(self.sequence.woven().stations().count());
        for row in self.sequence.woven().stations() {
            self.collect_history_runs(row.station(), 1..=row.high_water(), &mut runs);
        }
        runs.sort_unstable_by_key(|run| (run.span.first_tick, run.span.first.station()));
        runs
    }

    fn collect_history_runs(
        &self,
        station: u32,
        counters: RangeInclusive<u64>,
        runs: &mut Vec<HistoryRun>,
    ) {
        let (&start, &end) = (counters.start(), counters.end());
        if start > end {
            return;
        }
        let first_dot = Dot::from_parts(station, start).expect("one-based counter");
        let last_dot = Dot::from_parts(station, end).expect("one-based counter");
        let mut chars = self.characters.range(first_dot..=last_dot).peekable();
        let mut open: Option<HistoryRun> = None;
        for counter in start..=end {
            let dot = Dot::from_parts(station, counter).expect("one-based counter");
            let (locus, tick) = self.placement(dot).expect("the prefix is retained");
            debug_assert!(chars.peek().is_none_or(|&(&key, _)| key >= dot));
            let glyph = if chars.peek().is_some_and(|&(&key, _)| key == dot) {
                chars.next().map(|(_, &ch)| ch)
            } else {
                None
            };
            let continues = open.as_ref().is_some_and(|run| {
                locus.anchor == Anchor::After(run.span.last().into())
                    && tick == run.span.last_tick() + 1
                    && glyph.is_some() == run.text_bytes.is_some()
            });
            if continues {
                let run = open.as_mut().expect("checked above");
                run.span.len = run.span.len.saturating_add(1);
                if let (Some(bytes), Some(glyph)) = (&mut run.text_bytes, glyph) {
                    *bytes += glyph.len_utf8() as u32;
                }
            } else {
                if let Some(run) = open.take() {
                    runs.push(run);
                }
                open = Some(HistoryRun {
                    span: InsertionRun {
                        first: dot,
                        anchor: locus.anchor,
                        len: NonZeroU32::MIN,
                        first_tick: tick,
                    },
                    text_bytes: glyph.map(|ch| ch.len_utf8() as u32),
                });
            }
        }
        if let Some(run) = open {
            runs.push(run);
        }
    }

    /// Describes the held history, so a peer can answer with what is missing.
    #[must_use]
    pub fn claim(&self) -> Claim {
        let mut held: Vec<(u32, u64)> = self
            .sequence
            .woven()
            .stations()
            .map(|row| (row.station(), row.high_water()))
            .collect();
        if !held.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            held.sort_unstable_by_key(|&(station, _)| station);
        }
        Claim {
            document: self.document,
            held,
            removed: self.removed.clone(),
        }
    }

    /// Collects every edit the claim lacks.
    ///
    /// Work follows the missing edits, the stations, and both sides' removed
    /// runs, not the shared text. For an honest claim the result applies to the claimant
    /// with the effect of this whole snapshot, even if it has since advanced.
    ///
    /// # Errors
    ///
    /// Refuses a claim for another document.
    pub fn changes_since(&self, claim: &Claim) -> Result<Change, TextError> {
        if self.document != claim.document {
            return Err(TextError::DocumentMismatch {
                expected: self.document,
                received: claim.document,
            });
        }
        let mut inserted = if claim.held.is_empty() {
            Vec::with_capacity(self.sequence.woven().stations().count())
        } else {
            Vec::new()
        };
        let mut text = if claim.held.is_empty() {
            String::with_capacity(self.characters.len())
        } else {
            String::new()
        };
        for row in self.sequence.woven().stations() {
            let station = row.station();
            let first = claim.held_by(station).saturating_add(1);
            self.collect_runs(station, first..=row.high_water(), &mut inserted, &mut text);
        }
        inserted.sort_unstable_by_key(|run| (run.span.first_tick, run.span.first.station()));

        // Later removals travel as tombstones among the inserted runs.
        let mut removed = DotRuns::default();
        if !claim.held.is_empty() && !self.removed.is_empty() {
            for run in self.removed.difference(&claim.removed).runs() {
                let held = Dot::from_parts(run.station(), claim.held_by(run.station())).ok();
                if let Some(known) =
                    held.and_then(|held| Run::new(run.first(), run.last().min(held)))
                {
                    removed.insert(known);
                }
            }
        }
        Ok(Change {
            document: self.document,
            inserted,
            text,
            removed,
        })
    }

    fn collect_runs(
        &self,
        station: u32,
        counters: RangeInclusive<u64>,
        runs: &mut Vec<ChangeRun>,
        text: &mut String,
    ) {
        let (&start, &end) = (counters.start(), counters.end());
        if start > end {
            return;
        }
        let first_dot = Dot::from_parts(station, start).expect("one-based counter");
        let last_dot = Dot::from_parts(station, end).expect("one-based counter");
        let mut chars = self.characters.range(first_dot..=last_dot).peekable();
        let mut open: Option<ChangeRun> = None;
        for counter in start..=end {
            let dot = Dot::from_parts(station, counter).expect("one-based counter");
            let (locus, tick) = self.placement(dot).expect("the prefix is retained");
            debug_assert!(chars.peek().is_none_or(|&(&key, _)| key >= dot));
            let glyph = if chars.peek().is_some_and(|&(&key, _)| key == dot) {
                chars.next().map(|(_, &ch)| ch)
            } else {
                None
            };
            match &mut open {
                Some(run) if run.continues(locus.anchor, tick, glyph.is_some()) => {
                    run.span.len = run.span.len.saturating_add(1);
                    if let (Some((start, len)), Some(glyph)) = (&mut run.text, glyph) {
                        text.push(glyph);
                        let bytes = u32::try_from(text.len() - *start as usize)
                            .ok()
                            .and_then(NonZeroU32::new)
                            .expect("retained text fits u32 byte offsets");
                        *len = bytes;
                    }
                }
                _ => {
                    let next = ChangeRun::start(dot, locus.anchor, tick, glyph, text);
                    runs.extend(open.replace(next));
                }
            }
        }
        runs.extend(open);
    }

    /// Refuses evidence that `station` reached a counter this history lacks.
    pub(crate) fn check_writer(&self, station: u32, incoming: u64) -> Result<(), TextError> {
        let held = self.end_of(station);
        if incoming > held {
            return Err(TextError::WriterBehind {
                station,
                held,
                incoming,
            });
        }
        Ok(())
    }

    /// A retained element's locus and the tick of its rank.
    fn placement(&self, dot: Dot) -> Option<(Locus, u64)> {
        let locus = self.sequence().locus(dot)?;
        let tick = tick_of(dot, locus.rank).expect("snapshots admit only assigned ranks");
        Some((locus, tick))
    }

    // The station's last counter and tick, or zeros before its first element.
    fn frontier(&self, station: u32) -> (u64, u64) {
        let end = self.end_of(station);
        let last = Dot::from_parts(station, end).ok();
        let tick = last.and_then(|dot| self.placement(dot));
        (end, tick.map_or(0, |(_, tick)| tick))
    }
}

/// Admitted runs, kept inline for the common 0- and 1-run live edit paths.
enum Admitted<'a> {
    Empty,
    One((InsertionRun, Option<&'a str>)),
    Many(Vec<(InsertionRun, Option<&'a str>)>),
}

impl<'a> Admitted<'a> {
    fn as_slice(&self) -> &[(InsertionRun, Option<&'a str>)] {
        match self {
            Self::Empty => &[],
            Self::One(run) => core::slice::from_ref(run),
            Self::Many(runs) => runs.as_slice(),
        }
    }

    fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    fn len(&self) -> usize {
        self.as_slice().len()
    }
}

/// The part of a checked change that is new to one snapshot.
///
/// Holding one proves that applying it to that snapshot preserves complete
/// station prefixes, reachable anchors, and ranks within retained history.
pub(crate) struct Admission<'a> {
    inserted: Admitted<'a>,
    removed: DotRuns,
    last_rank: u64,
}

/// Where a run belongs in application order.
///
/// Anchors come before their dependents. Runs that share an anchor go from the
/// highest rank down, which is their stored order, so each one is appended to
/// its siblings instead of shifting them.
type Position = (u32, Reverse<(u64, u32)>);

impl<'a> Admission<'a> {
    /// Checks a peer's change against held history without modifying it.
    pub(crate) fn check(
        snapshot: &Snapshot,
        writer: u32,
        limits: TextLimits,
        change: &'a Change,
    ) -> Result<Self, TextError> {
        if snapshot.document == change.document {
            snapshot.check_writer(writer, change.named_by(writer))?;
        }
        Self::check_from_any(snapshot, limits, change)
    }

    /// Checks a change that may also hold the local writer's own edits.
    pub(crate) fn check_from_any(
        snapshot: &Snapshot,
        limits: TextLimits,
        change: &'a Change,
    ) -> Result<Self, TextError> {
        if snapshot.document != change.document {
            return Err(TextError::DocumentMismatch {
                expected: snapshot.document,
                received: change.document,
            });
        }

        let mut retained = snapshot.sequence().skeleton_len();
        let mut novel = Novel::new(snapshot);
        let mut removed = DotRuns::default();
        let mut one = None;
        let mut placed = Vec::new();
        match change.inserted.as_slice() {
            [] => {}
            [run] => {
                let (end, _) = novel.frontier(run.span.first.station());
                let known = check_known(snapshot, end, run, &change.text, &mut removed)?;
                if let Some(span) = run.span.skip(known) {
                    let _ = novel.place(span, false)?;
                    retained += span.len.get() as usize;
                    limits.check(retained)?;
                    let text = run.text(&change.text).map(|text| suffix(text, known));
                    one = Some((span, text));
                }
            }
            runs => {
                let last = runs.len() - 1;
                for (index, run) in runs.iter().enumerate() {
                    let (end, _) = novel.frontier(run.span.first.station());
                    let known = check_known(snapshot, end, run, &change.text, &mut removed)?;
                    let Some(span) = run.span.skip(known) else {
                        continue;
                    };
                    let position = novel.place(span, index < last)?;
                    retained += span.len.get() as usize;
                    limits.check(retained)?;
                    let text = run.text(&change.text).map(|text| suffix(text, known));
                    placed.push((position, (span, text)));
                }
            }
        }
        if let Some(dot) = novel.missing {
            return Err(TextError::Premature { dot });
        }
        if !change.removed.is_empty() {
            for run in change.removed.runs() {
                let end = snapshot.end_of(run.station());
                if run.last().counter() > end {
                    let missing = run.first().counter().max(end + 1);
                    let dot = Dot::from_parts(run.station(), missing).expect("one-based counter");
                    return Err(TextError::Premature { dot });
                }
            }
            removed.extend(&change.removed.difference(&snapshot.removed));
        }
        let inserted = if let Some(run) = one {
            Admitted::One(run)
        } else {
            match placed.len() {
                0 => Admitted::Empty,
                1 => Admitted::One(placed.pop().expect("single element").1),
                _ => {
                    placed.sort_unstable_by_key(|&(position, _)| position);
                    Admitted::Many(placed.into_iter().map(|(_, run)| run).collect())
                }
            }
        };
        Ok(Self {
            inserted,
            removed,
            last_rank: novel.last_rank,
        })
    }

    /// Admits a local edit, which holds one run past everything retained.
    pub(crate) fn of_edit(snapshot: &Snapshot, edit: &'a Change) -> Self {
        let inserted = match edit.inserted.as_slice() {
            [] => Admitted::Empty,
            [run] => Admitted::One((run.span, run.text(&edit.text))),
            runs => Admitted::Many(
                runs.iter()
                    .map(|run| (run.span, run.text(&edit.text)))
                    .collect(),
            ),
        };
        let last_rank = inserted.as_slice().last().map(|(span, _)| span.last_tick());
        Self {
            inserted,
            removed: edit.removed.clone(),
            last_rank: last_rank.unwrap_or(snapshot.last_rank),
        }
    }

    /// The admitted part as a change of its own, without what was known.
    pub(crate) fn change(&self, document: DocumentId) -> Change {
        let mut text = String::new();
        let runs = self
            .inserted
            .as_slice()
            .iter()
            .map(|&(span, slice)| ChangeRun {
                span,
                text: slice.map(|slice| push_text(&mut text, slice)),
            });
        let mut inserted: Vec<_> = runs.collect();
        inserted.sort_unstable_by_key(|run| (run.span.first_tick, run.span.first.station()));
        Change {
            document,
            inserted,
            text,
            removed: self.removed.clone(),
        }
    }

    /// How long the body of [`Self::change`] is, without building it.
    pub(crate) fn body_len(&self) -> usize {
        crate::wire::edits_len(self.inserted.as_slice().iter().copied(), &self.removed)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.inserted.is_empty() && self.removed.is_empty()
    }

    /// Captures pre-apply visible delete deltas and newly admitted visible dots
    /// without mutating `snapshot`. Call [`PendingDeltas::finish`] after the
    /// admission has been applied (and, for durable writers, committed).
    pub(crate) fn prepare_deltas(&self, snapshot: &Snapshot) -> PendingDeltas<'a> {
        let mut deletes = Vec::new();
        if !self.removed.is_empty() {
            let mut removed_offsets: Vec<usize> = self
                .removed
                .runs()
                .flat_map(Run::dots)
                .filter_map(|dot| snapshot.sequence().offset_of(dot))
                .collect();
            removed_offsets.sort_unstable_by(|a, b| b.cmp(a));
            removed_offsets.dedup();

            let mut current: Option<Range<usize>> = None;
            for offset in removed_offsets {
                match &mut current {
                    Some(range) if offset + 1 == range.start => {
                        range.start = offset;
                    }
                    _ => {
                        if let Some(range) = current.replace(offset..offset + 1) {
                            deletes.push(TextDelta::Delete { range });
                        }
                    }
                }
            }
            if let Some(range) = current {
                deletes.push(TextDelta::Delete { range });
            }
        }

        let inserted = match &self.inserted {
            Admitted::Empty | Admitted::One((_, None)) => PendingInserted::Empty,
            Admitted::One((span, Some(text))) => {
                // Single newly admitted run: none of its dots existed in `snapshot`
                // and no other incoming run can interleave inside its subtree, so its
                // scalars are guaranteed contiguous starting at `offset_of(span.first)`.
                PendingInserted::Single {
                    first: span.first,
                    #[cfg(debug_assertions)]
                    last: span.last(),
                    #[cfg(debug_assertions)]
                    len: span.len.get() as usize,
                    text,
                }
            }
            Admitted::Many(runs) => {
                let inserted_count: usize = runs
                    .iter()
                    .filter_map(|(span, text)| text.map(|_| span.len.get() as usize))
                    .sum();
                if inserted_count == 0 {
                    PendingInserted::Empty
                } else {
                    let mut inserted_dots = Vec::with_capacity(inserted_count);
                    for &(span, text) in runs {
                        if let Some(text) = text {
                            for (offset, ch) in text.chars().enumerate() {
                                inserted_dots.push((span.dot_at(offset as u32), ch));
                            }
                        }
                    }
                    PendingInserted::Many(inserted_dots)
                }
            }
        };

        PendingDeltas {
            deltas: deletes,
            inserted,
        }
    }

    // Siblings share one ordered list, so each arrival moves the held ones
    // behind it. Past this many moves per element, ordering all of them afresh
    // costs less. That bounds the work of any change by the document's size.
    fn crowds(&self, sequence: &Rhapsody) -> bool {
        const MOVES: u64 = 1024;
        // This few arrivals cannot get there, whatever the list holds.
        if self.inserted.len() as u64 <= MOVES {
            return false;
        }
        let mut arrivals = BTreeMap::<Anchor, u64>::new();
        for (span, _) in self.inserted.as_slice() {
            *arrivals.entry(span.anchor).or_default() += 1;
        }
        let moves = |(anchor, count)| count * sequence.children_of(anchor).count() as u64;
        arrivals.into_iter().map(moves).sum::<u64>() > MOVES * sequence.skeleton_len() as u64
    }

    /// Applies the checked change to the snapshot it was checked against.
    pub(crate) fn apply(self, snapshot: &mut Snapshot) {
        let fresh = "an admitted run is fresh and within capacity";
        if self.crowds(&snapshot.sequence) {
            let mut apart = Rhapsody::new();
            for (span, _) in self.inserted.as_slice() {
                assert!(span.weave_singly(&mut apart), "{fresh}");
            }
            snapshot.join(&apart);
        } else {
            for (span, _) in self.inserted.as_slice() {
                assert!(span.weave(&mut snapshot.sequence), "{fresh}");
            }
        }
        let mut removed = self.removed;
        for &(span, text) in self.inserted.as_slice() {
            match text {
                Some(text) => snapshot
                    .characters
                    .extend((0..).map(|offset| span.dot_at(offset)).zip(text.chars())),
                None => removed.insert(span.dots()),
            }
        }
        if !removed.is_empty() {
            snapshot.remove(&removed);
        }
        snapshot.last_rank = self.last_rank;
    }
}

enum PendingInserted<'a> {
    Empty,
    Single {
        first: Dot,
        #[cfg(debug_assertions)]
        last: Dot,
        #[cfg(debug_assertions)]
        len: usize,
        text: &'a str,
    },
    Many(Vec<(Dot, char)>),
}

/// Pre-apply delete deltas and visible newly admitted dots awaiting final
/// post-apply offset resolution.
pub(crate) struct PendingDeltas<'a> {
    deltas: Vec<TextDelta>,
    inserted: PendingInserted<'a>,
}

impl PendingDeltas<'_> {
    /// Resolves newly admitted visible dots in `post_snapshot` order and
    /// appends coalesced ascending `TextDelta::Insert` ops.
    pub(crate) fn finish(mut self, post_snapshot: &Snapshot) -> Vec<TextDelta> {
        let inserted_dots = match self.inserted {
            PendingInserted::Empty => return self.deltas,
            PendingInserted::Single {
                first,
                #[cfg(debug_assertions)]
                last,
                #[cfg(debug_assertions)]
                len,
                text,
            } => {
                let sequence = post_snapshot.sequence();
                let offset = sequence
                    .offset_of(first)
                    .expect("admitted visible dot is present");
                #[cfg(debug_assertions)]
                debug_assert_eq!(sequence.offset_of(last), Some(offset + len - 1));
                self.deltas.push(TextDelta::Insert {
                    offset,
                    text: String::from(text),
                });
                return self.deltas;
            }
            PendingInserted::Many(dots) => dots,
        };
        let sequence = post_snapshot.sequence();
        let mut positioned: Vec<(usize, char)> = inserted_dots
            .into_iter()
            .map(|(dot, ch)| {
                let offset = sequence
                    .offset_of(dot)
                    .expect("admitted visible dot is present");
                (offset, ch)
            })
            .collect();
        positioned.sort_unstable_by_key(|&(offset, _)| offset);

        let mut open: Option<(usize, usize, String)> = None;
        for (offset, ch) in positioned {
            match &mut open {
                Some((start, len, buf)) if offset == *start + *len => {
                    buf.push(ch);
                    *len += 1;
                }
                _ => {
                    if let Some((start, _, text)) = open.take() {
                        self.deltas.push(TextDelta::Insert {
                            offset: start,
                            text,
                        });
                    }
                    let mut buf = String::new();
                    buf.push(ch);
                    open = Some((offset, 1, buf));
                }
            }
        }
        if let Some((start, _, text)) = open {
            self.deltas.push(TextDelta::Insert {
                offset: start,
                text,
            });
        }
        self.deltas
    }
}

// Compares the elements that a run shares with the held prefix and returns
// their count. Collects the
// visible ones that the sender has seen removed.
fn check_known(
    snapshot: &Snapshot,
    end: u64,
    run: &ChangeRun,
    buffer: &str,
    removed: &mut DotRuns,
) -> Result<u32, TextError> {
    let known = (end + 1)
        .saturating_sub(run.span.first.counter())
        .min(u64::from(run.span.len.get())) as u32;
    for (dot, locus, glyph) in run.elements(buffer).take(known as usize) {
        let held = snapshot.characters.get(&dot);
        if snapshot.sequence().locus(dot) != Some(locus)
            || held.zip(glyph).is_some_and(|(held, glyph)| *held != glyph)
        {
            return Err(TextError::Conflict { dot });
        }
        if held.is_some() && glyph.is_none() {
            removed.insert(dot.into());
        }
    }
    Ok(known)
}

/// Runs admitted so far, read together with the snapshot beneath them. Both
/// follow the rank law, so checking a run against them checks the whole state.
struct Novel<'a> {
    snapshot: &'a Snapshot,
    // Each run with its anchor depth above the snapshot.
    runs: BTreeMap<Dot, (InsertionRun, u32)>,
    frontiers: BTreeMap<u32, (u64, u64)>,
    last_rank: u64,
    // The first run that builds on absent history.
    missing: Option<Dot>,
}

impl<'a> Novel<'a> {
    const fn new(snapshot: &'a Snapshot) -> Self {
        Self {
            snapshot,
            runs: BTreeMap::new(),
            frontiers: BTreeMap::new(),
            last_rank: snapshot.last_rank,
            missing: None,
        }
    }

    fn frontier(&mut self, station: u32) -> (u64, u64) {
        if let Some(&frontier) = self.frontiers.get(&station) {
            return frontier;
        }
        self.snapshot.frontier(station)
    }

    // Refuses a run that no history could admit beside what is held. One that
    // only lacks history is noted as missing, and later runs are still checked.
    //
    // Runs arrive in tick order with their anchors first, so an anchor or tick
    // that is absent here is missing from the change as well.
    fn place(&mut self, span: InsertionRun, record: bool) -> Result<Position, TextError> {
        let dot = span.first;
        let tick = span.first_tick;
        let (mut floor, mut held) = (0, true);
        let mut depth = 0;
        if let Some(anchor) = span.anchor.dot() {
            match self.find(anchor) {
                Some(found) => (floor, depth) = found,
                None => (floor, held) = (self.least_tick(anchor), false),
            }
        }
        let previous = RawDot::new(dot.station(), dot.counter() - 1);
        if tick <= floor.max(self.least_tick(previous)) {
            return Err(TextError::InvalidRank { dot });
        }
        let (end, _) = self.frontier(dot.station());
        if !held || dot.counter() > end + 1 || tick > self.last_rank + 1 {
            self.missing.get_or_insert(dot);
        }
        self.last_rank = self.last_rank.max(span.last_tick());
        if record {
            self.frontiers
                .insert(dot.station(), (span.last().counter(), span.last_tick()));
            self.runs.insert(dot, (span, depth));
        }
        Ok((depth, Reverse((tick, dot.station()))))
    }

    // The tick of a station's last element, or the least one that an element
    // past it can have.
    fn least_tick(&mut self, dot: RawDot) -> u64 {
        let (mut end, mut last_tick) = self.frontier(dot.station);
        if dot.counter < end {
            // The dot sits in the gap before a run that lacks history.
            (end, last_tick) = self.snapshot.frontier(dot.station);
        }
        last_tick + (dot.counter - end)
    }

    // A held anchor's tick, and the depth of a run placed beside it.
    fn find(&self, anchor: RawDot) -> Option<(u64, u32)> {
        let dot = Dot::try_from(anchor).ok()?;
        if let Some((_, tick)) = self.snapshot.placement(dot) {
            return Some((tick, 0));
        }
        let (_, (run, depth)) = self.runs.range(..=dot).next_back()?;
        let tick = run.least_tick(dot).filter(|_| dot <= run.last())?;
        Some((tick, depth + 1))
    }
}

fn suffix(text: &str, skipped: u32) -> &str {
    text.char_indices()
        .nth(skipped as usize)
        .map_or("", |(start, _)| &text[start..])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Text, Writer};
    use proptest::{prelude::*, sample::Index};

    #[test]
    fn a_crowd_of_siblings_is_ordered_afresh() {
        let limits = TextLimits::default();
        let mut base = Text::new(DocumentId(1), Writer::assume_exclusive(0), limits);
        base.insert(0, "[]").unwrap();
        let restore = |station, base: &Snapshot| {
            Text::restore(base.clone(), Writer::assume_exclusive(station), limits).unwrap()
        };
        // Everyone writes between the brackets, a crowd of them twice.
        let edits: Vec<_> = (1..=4_300)
            .map(|station| restore(station, base.snapshot()).insert(1, "ab").unwrap())
            .collect();
        let gather = |edits: &[Change]| {
            let mut hub = restore(u32::MAX, base.snapshot());
            for edit in edits {
                hub.receive(edit).unwrap();
            }
            hub.into_snapshot()
        };
        let (held, all) = (gather(&edits[..2_150]), gather(&edits));
        for (known, crowded) in [(&held, true), (base.snapshot(), false)] {
            let owed = all.changes_since(&known.claim()).unwrap();
            let admission = Admission::check(known, 0, limits, &owed).unwrap();
            assert_eq!(admission.crowds(known.sequence()), crowded);
            let mut joined = known.clone();
            admission.apply(&mut joined);
            assert_eq!(joined, all);
        }
    }

    #[test]
    fn runs_follow_their_anchors_and_append_to_their_siblings() {
        let document = DocumentId(1);
        let replica = |station| {
            Text::new(
                document,
                Writer::assume_exclusive(station),
                TextLimits::default(),
            )
        };
        let mut hub = replica(9);
        for station in 1..=4 {
            let mut writer = replica(station);
            writer.insert(0, "ab").unwrap();
            hub.receive(&writer.changes_since(&hub.claim()).unwrap())
                .unwrap();
        }
        // Concurrent replies between the first writer's characters.
        let base = hub.snapshot().clone();
        for station in 5..=8 {
            let writer = Writer::assume_exclusive(station);
            let mut writer = Text::restore(base.clone(), writer, TextLimits::default()).unwrap();
            let edit = writer.insert(1, "-").unwrap();
            hub.receive(&edit).unwrap();
        }

        let late = replica(10);
        let change = hub.changes_since(&late.claim()).unwrap();
        let admission =
            Admission::check(late.snapshot(), 10, TextLimits::default(), &change).unwrap();
        let mut placed = DotRuns::default();
        let mut slots = BTreeMap::new();
        for (span, _) in admission.inserted.as_slice() {
            if let Some(anchor) = span.anchor.dot() {
                let anchor = Dot::try_from(anchor).unwrap();
                assert!(placed.intersects(anchor.into()));
            }
            let rank = span.locus_at(0).rank;
            let above = slots.insert(span.anchor, rank);
            assert!(above.is_none_or(|above| rank < above));
            placed.insert(span.dots());
        }
        assert_eq!(slots.len(), 2);
        assert_eq!(admission.inserted.len(), 8);
    }

    proptest! {
        // However much a peer repeats, the admitted part is what it would send
        // to someone who claims exactly what is held.
        #[test]
        fn an_admission_stands_for_its_new_part(
            steps in prop::collection::vec(
                (0..3usize, any::<Index>(), 0..5usize, "[a-c]{0,4}", any::<bool>()), 1..40,
            ),
        ) {
            let limits = TextLimits::default();
            let document = DocumentId(1);
            let mut replicas = [0, 1, 2].map(|station| {
                Text::new(document, Writer::assume_exclusive(station), limits)
            });
            let mut claims = replicas.each_ref().map(Text::claim);
            for (at, start, width, text, remember) in steps {
                let start = start.index(replicas[at].len() + 1);
                let end = (start + width).min(replicas[at].len());
                replicas[at].replace(start..end, &text).unwrap();
                if remember {
                    claims[at] = replicas[at].claim();
                }
                let to = (at + 1) % 3;
                let answer = replicas[at].changes_since(&claims[to]).unwrap();
                let held = replicas[to].snapshot().clone();
                let admission = Admission::check(&held, to as u32, limits, &answer).unwrap();
                let admitted = admission.change(document);
                prop_assert_eq!(&admitted, &replicas[at].changes_since(&held.claim()).unwrap());
                let bytes = admitted.to_bytes().unwrap();
                // The rest is the envelope and the document.
                prop_assert_eq!(bytes.len(), 7 + 16 + admission.body_len() + 4);
                let decoded = Change::from_bytes(&bytes, limits).unwrap();
                prop_assert_eq!(&decoded, &admitted);
                replicas[to].receive(&answer).unwrap();
                let mut alone = held.clone();
                let again = Admission::check(&held, to as u32, limits, &decoded).unwrap();
                prop_assert_eq!(&again.change(document), &decoded);
                again.apply(&mut alone);
                prop_assert_eq!(&alone, replicas[to].snapshot());
            }
        }
    }
}
