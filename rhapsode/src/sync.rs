//! Claims, changes, and admission into a retained history.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Reverse;
use core::fmt;
use core::num::NonZeroU32;
use core::ops::RangeInclusive;

use minerva::metis::{Anchor, Dot, Locus, RawDot, Rhapsody};

use crate::dots::{DotRuns, Run};
use crate::run::{InsertionRun, tick_of};
use crate::snapshot::Caret;
use crate::{DocumentId, Error, Limits, Snapshot};

/// What a replica already holds, offered in exchange for what it lacks.
///
/// A claim lists each station's retained prefix and the removed runs within
/// it. Its size follows stations and removed runs, not document length. It
/// carries no text, authentication, or evidence of durability.
#[derive(Clone, PartialEq, Eq)]
pub struct Claim {
    document: DocumentId,
    held: BTreeMap<u32, u64>,
    // Every removed dot lies within its station's held prefix.
    removed: DotRuns,
}

impl Claim {
    pub(crate) fn try_new(
        document: DocumentId,
        held: BTreeMap<u32, u64>,
        removed: DotRuns,
    ) -> Option<Self> {
        let claim = Self {
            document,
            held,
            removed,
        };
        let covered = claim
            .removed
            .runs()
            .all(|run| run.last().counter() <= claim.held_by(run.station()));
        (covered && claim.held.values().all(|&end| end != 0)).then_some(claim)
    }

    /// Document and generation the claim describes.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.document
    }

    pub(crate) const fn held(&self) -> &BTreeMap<u32, u64> {
        &self.held
    }

    pub(crate) const fn removed(&self) -> &DotRuns {
        &self.removed
    }

    pub(crate) fn held_by(&self, station: u32) -> u64 {
        self.held.get(&station).copied().unwrap_or(0)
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
#[derive(Clone, PartialEq, Eq)]
pub struct Change {
    document: DocumentId,
    // Maximal runs that some history could hold, ascending by first tick then
    // station. An anchor has a lower tick than its dependents, so it never
    // follows them.
    inserted: Vec<ChangeRun>,
    // Elements removed from history the peer is expected to hold.
    removed: DotRuns,
}

/// What an accepted snapshot or change did. Later versions may report more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Received {
    pub(crate) changed: bool,
}

impl Received {
    /// Whether the replica learned any history, even without a visible effect.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.changed
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ChangeRun {
    pub(crate) span: InsertionRun,
    // One scalar per dot, or nothing once the whole run has been removed.
    pub(crate) text: Option<String>,
}

impl ChangeRun {
    /// Each element with its locus and, unless since removed, its character.
    pub(crate) fn elements(&self) -> impl Iterator<Item = (Dot, Locus, Option<char>)> {
        let mut glyphs = self.text.as_deref().map(str::chars);
        (0..self.span.len.get()).map(move |offset| {
            let glyph = glyphs.as_mut().and_then(Iterator::next);
            (self.span.dot_at(offset), self.span.locus_at(offset), glyph)
        })
    }

    fn start(dot: Dot, anchor: Anchor, tick: u64, glyph: Option<char>) -> Self {
        Self {
            span: InsertionRun {
                first: dot,
                anchor,
                len: NonZeroU32::MIN,
                first_tick: tick,
            },
            text: glyph.map(String::from),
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

impl Change {
    /// Assembles a local edit. The removed dots precede the inserted run.
    pub(crate) fn from_edit(
        document: DocumentId,
        inserted: Option<ChangeRun>,
        removed: DotRuns,
    ) -> Self {
        Self {
            document,
            inserted: inserted.into_iter().collect(),
            removed,
        }
    }

    /// Accepts decoded parts only in their one canonical arrangement.
    pub(crate) fn try_new(
        document: DocumentId,
        inserted: Vec<ChangeRun>,
        removed: DotRuns,
    ) -> Option<Self> {
        let mut previous = None;
        let mut latest = BTreeMap::new();
        for run in &inserted {
            let station = run.span.first.station();
            let position = (run.span.first_tick, station);
            let canonical = previous.is_none_or(|previous| previous < position)
                && latest
                    .insert(station, run)
                    .is_none_or(|prior: &ChangeRun| prior.precedes(run))
                && !removed.intersects(run.span.dots());
            if !canonical {
                return None;
            }
            previous = Some(position);
        }
        // The change itself can show that an anchor's tick is too high. No
        // history could ever admit that anchor's dependent.
        let spans: BTreeMap<_, _> = inserted
            .iter()
            .map(|run| (run.span.first, &run.span))
            .collect();
        let least_tick = |anchor| {
            let dot = Dot::try_from(anchor).ok()?;
            spans.range(..=dot).next_back()?.1.least_tick(dot)
        };
        let consistent = inserted.iter().all(|run| {
            let floor = run.span.anchor.dot().and_then(least_tick);
            run.span.is_assignable() && floor.is_none_or(|floor| floor < run.span.first_tick)
        });
        consistent.then_some(Self {
            document,
            inserted,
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

    pub(crate) const fn removed(&self) -> &DotRuns {
        &self.removed
    }

    /// The largest of one station's counters that the change names, or zero.
    pub(crate) fn named_by(&self, station: u32) -> u64 {
        let named = self.named().filter(|dot| dot.station() == station);
        named.map(Dot::counter).max().unwrap_or(0)
    }

    /// The largest counter the change names for each station.
    pub(crate) fn frontiers(&self) -> BTreeMap<u32, u64> {
        let mut frontiers = BTreeMap::new();
        for dot in self.named() {
            let end: &mut u64 = frontiers.entry(dot.station()).or_default();
            *end = (*end).max(dot.counter());
        }
        frontiers
    }

    /// Every anchor and the last dot of every run.
    ///
    /// Naming an element proves that its writer reached it. An anchor may be
    /// the only trace of births that a restored writer has lost.
    fn named(&self) -> impl Iterator<Item = Dot> + '_ {
        let inserted = self.inserted.iter().flat_map(|run| {
            let anchor = run.span.anchor.dot().and_then(|dot| dot.try_into().ok());
            [Some(run.span.last()), anchor].into_iter().flatten()
        });
        inserted.chain(self.removed.runs().map(Run::last))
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

impl Snapshot {
    /// Describes the held history, so a peer can answer with what is missing.
    #[must_use]
    pub fn claim(&self) -> Claim {
        Claim {
            document: self.document,
            held: self
                .sequence
                .woven()
                .stations()
                .map(|row| (row.station(), row.high_water()))
                .collect(),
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
    pub fn changes_since(&self, claim: &Claim) -> Result<Change, Error> {
        if self.document != claim.document {
            return Err(Error::DocumentMismatch {
                expected: self.document,
                received: claim.document,
            });
        }
        let mut inserted = Vec::new();
        for row in self.sequence.woven().stations() {
            let station = row.station();
            let first = claim.held_by(station).saturating_add(1);
            self.collect_runs(station, first..=row.high_water(), &mut inserted);
        }
        inserted.sort_unstable_by_key(|run| (run.span.first_tick, run.span.first.station()));

        // Later removals travel as tombstones among the inserted runs.
        let mut removed = DotRuns::default();
        for run in self.removed.difference(&claim.removed).runs() {
            let held = Dot::from_parts(run.station(), claim.held_by(run.station())).ok();
            if let Some(known) = held.and_then(|held| Run::new(run.first(), run.last().min(held))) {
                removed.insert(known);
            }
        }
        Ok(Change {
            document: self.document,
            inserted,
            removed,
        })
    }

    fn collect_runs(&self, station: u32, counters: RangeInclusive<u64>, runs: &mut Vec<ChangeRun>) {
        let mut open: Option<ChangeRun> = None;
        for counter in counters {
            let dot = Dot::from_parts(station, counter).expect("one-based counter");
            let (locus, tick) = self.placement(dot).expect("the prefix is retained");
            let glyph = self.characters.get(&dot).copied();
            match &mut open {
                Some(run) if run.continues(locus.anchor, tick, glyph.is_some()) => {
                    run.span.len = run.span.len.saturating_add(1);
                    if let (Some(text), Some(glyph)) = (&mut run.text, glyph) {
                        text.push(glyph);
                    }
                }
                _ => {
                    let next = ChangeRun::start(dot, locus.anchor, tick, glyph);
                    runs.extend(open.replace(next));
                }
            }
        }
        runs.extend(open);
    }

    /// Refuses evidence that `station` reached a counter this history lacks.
    pub(crate) fn check_writer(&self, station: u32, incoming: u64) -> Result<(), Error> {
        let held = self.end_of(station);
        if incoming > held {
            return Err(Error::WriterAhead {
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

/// The part of a checked change that is new to one snapshot.
///
/// Holding one proves that applying it to that snapshot preserves complete
/// station prefixes, reachable anchors, and ranks within retained history.
pub(crate) struct Admission<'a> {
    inserted: Vec<(InsertionRun, Option<&'a str>)>,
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
    /// Checks a change against held history without modifying it.
    pub(crate) fn check(
        snapshot: &Snapshot,
        writer: u32,
        limits: Limits,
        change: &'a Change,
    ) -> Result<Self, Error> {
        if snapshot.document != change.document {
            return Err(Error::DocumentMismatch {
                expected: snapshot.document,
                received: change.document,
            });
        }
        snapshot.check_writer(writer, change.named_by(writer))?;

        let mut retained = snapshot.sequence().skeleton_len();
        let mut novel = Novel::new(snapshot);
        let mut inserted = Vec::new();
        let mut removed = DotRuns::default();
        for run in &change.inserted {
            let (end, _) = novel.frontier(run.span.first.station());
            let known = check_known(snapshot, end, run, &mut removed)?;
            let Some(span) = run.span.skip(known) else {
                continue;
            };
            let position = novel.place(span)?;
            retained += span.len.get() as usize;
            limits.check(retained)?;
            let text = run.text.as_deref().map(|text| suffix(text, known));
            inserted.push((position, (span, text)));
        }
        if let Some(dot) = novel.missing {
            return Err(Error::Premature { dot });
        }
        for run in change.removed.runs() {
            let end = snapshot.end_of(run.station());
            if run.last().counter() > end {
                let missing = run.first().counter().max(end + 1);
                let dot = Dot::from_parts(run.station(), missing).expect("one-based counter");
                return Err(Error::Premature { dot });
            }
        }
        removed.extend(&change.removed.difference(&snapshot.removed));
        inserted.sort_unstable_by_key(|&(position, _)| position);
        Ok(Self {
            inserted: inserted.into_iter().map(|(_, run)| run).collect(),
            removed,
            last_rank: novel.last_rank,
        })
    }

    /// Admits a local edit, which holds one run past everything retained.
    pub(crate) fn of_edit(snapshot: &Snapshot, edit: &'a Change) -> Self {
        let inserted = edit.inserted.iter();
        let inserted: Vec<_> = inserted
            .map(|run| (run.span, run.text.as_deref()))
            .collect();
        let last_rank = inserted.last().map(|(span, _)| span.last_tick());
        Self {
            inserted,
            removed: edit.removed.clone(),
            last_rank: last_rank.unwrap_or(snapshot.last_rank),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.inserted.is_empty() && self.removed.is_empty()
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
        for (span, _) in &self.inserted {
            *arrivals.entry(span.anchor).or_default() += 1;
        }
        let moves = |(anchor, count)| count * sequence.children_of(anchor).count() as u64;
        arrivals.into_iter().map(moves).sum::<u64>() > MOVES * sequence.skeleton_len() as u64
    }

    /// Applies the checked change to the snapshot it was checked against.
    pub(crate) fn apply(self, snapshot: &mut Snapshot) {
        let fresh = "an admitted run is fresh and within capacity";
        if self.crowds(&snapshot.sequence) {
            // Anchors are absent here, and Minerva checks a bulk run against
            // every waiting element. Single elements wait without that scan.
            let mut apart = Rhapsody::new();
            for (span, _) in &self.inserted {
                for offset in 0..span.len.get() {
                    let woven = apart.weave(span.dot_at(offset), span.locus_at(offset));
                    assert!(woven, "{fresh}");
                }
            }
            snapshot.join(&apart);
        } else {
            for (span, _) in &self.inserted {
                assert!(span.weave(&mut snapshot.sequence), "{fresh}");
            }
        }
        let mut removed = self.removed;
        for (span, text) in self.inserted {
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
        snapshot.caret = Caret::default();
    }
}

// Compares the elements that a run shares with the held prefix and returns
// their count. Collects the
// visible ones that the sender has seen removed.
fn check_known(
    snapshot: &Snapshot,
    end: u64,
    run: &ChangeRun,
    removed: &mut DotRuns,
) -> Result<u32, Error> {
    let known = (end + 1)
        .saturating_sub(run.span.first.counter())
        .min(u64::from(run.span.len.get())) as u32;
    for (dot, locus, glyph) in run.elements().take(known as usize) {
        let held = snapshot.characters.get(&dot);
        if snapshot.sequence().locus(dot) != Some(locus)
            || held.zip(glyph).is_some_and(|(held, glyph)| *held != glyph)
        {
            return Err(Error::BindingConflict { dot });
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
        *self
            .frontiers
            .entry(station)
            .or_insert_with(|| self.snapshot.frontier(station))
    }

    // Refuses a run that no history could admit beside what is held. One that
    // only lacks history is noted as missing, and later runs are still checked.
    //
    // Runs arrive in tick order with their anchors first, so an anchor or tick
    // that is absent here is missing from the change as well.
    fn place(&mut self, span: InsertionRun) -> Result<Position, Error> {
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
            return Err(Error::InvalidRank { dot });
        }
        let (end, _) = self.frontier(dot.station());
        if !held || dot.counter() > end + 1 || tick > self.last_rank + 1 {
            self.missing.get_or_insert(dot);
        }
        self.last_rank = self.last_rank.max(span.last_tick());
        self.frontiers
            .insert(dot.station(), (span.last().counter(), span.last_tick()));
        self.runs.insert(dot, (span, depth));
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
    use crate::{Rhapsode, Writer};

    #[test]
    fn a_crowd_of_siblings_is_ordered_afresh() {
        let limits = Limits::default();
        let mut base = Rhapsode::new(DocumentId(1), Writer::assume_exclusive(0), limits);
        base.insert(0, "[]").unwrap();
        let restore = |station, base: &Snapshot| {
            Rhapsode::restore(Writer::assume_exclusive(station), base.clone(), limits).unwrap()
        };
        // Everyone writes between the brackets, a crowd of them twice.
        let edits: Vec<_> = (1..=4_300)
            .map(|station| restore(station, base.snapshot()).insert(1, "ab").unwrap())
            .collect();
        let gather = |edits: &[Change]| {
            let mut hub = restore(u32::MAX, base.snapshot());
            for edit in edits {
                hub.receive_change(edit).unwrap();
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
            Rhapsode::new(
                document,
                Writer::assume_exclusive(station),
                Limits::default(),
            )
        };
        let mut hub = replica(9);
        for station in 1..=4 {
            let mut writer = replica(station);
            writer.insert(0, "ab").unwrap();
            hub.receive_change(&writer.changes_since(&hub.claim()).unwrap())
                .unwrap();
        }
        // Concurrent replies between the first writer's characters.
        let base = hub.snapshot().clone();
        for station in 5..=8 {
            let writer = Writer::assume_exclusive(station);
            let mut writer = Rhapsode::restore(writer, base.clone(), Limits::default()).unwrap();
            let edit = writer.insert(1, "-").unwrap();
            hub.receive_change(&edit).unwrap();
        }

        let late = replica(10);
        let change = hub.changes_since(&late.claim()).unwrap();
        let admission = Admission::check(late.snapshot(), 10, Limits::default(), &change).unwrap();
        let mut placed = DotRuns::default();
        let mut slots = BTreeMap::new();
        for (span, _) in &admission.inserted {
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
}
