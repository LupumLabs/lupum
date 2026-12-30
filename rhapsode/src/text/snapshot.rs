use alloc::collections::BTreeMap;
use alloc::collections::btree_map;
use core::fmt;
use core::iter::Peekable;
use core::num::NonZeroU32;
use core::ops::Range;

use minerva::metis::{Anchor, Dot, DotSet, DotStore, Rhapsody};

use super::run::InsertionRun;
use super::sync::{ChangeRun, canonical_by_dot};
use super::{Change, DocumentId, TextError, TextLimits};
use crate::FrameError;
#[cfg(doc)]
use crate::Writer;
use crate::domain::{DotRuns, Run};

/// Complete, mergeable document state. Clone to retain it across later edits.
///
/// The woven dots are the causal context. Only visible dots carry a character.
/// Tombstones preserve order and keep old snapshots from resurrecting deletions.
#[derive(Clone, PartialEq, Eq)]
pub struct Snapshot {
    pub(crate) document: DocumentId,
    pub(crate) sequence: Rhapsody,
    pub(crate) characters: BTreeMap<Dot, char>,
    // Woven but invisible dots, kept as runs so claims need no document walk.
    pub(crate) removed: DotRuns,
    pub(crate) last_rank: u64,
}

impl Snapshot {
    pub(crate) fn empty(document: DocumentId) -> Self {
        Self {
            document,
            sequence: Rhapsody::new(),
            characters: BTreeMap::new(),
            removed: DotRuns::default(),
            last_rank: 0,
        }
    }

    /// Every edit since the empty text.
    pub(crate) fn history(&self) -> Change {
        let nothing = Self::empty(self.document).claim();
        self.changes_since(&nothing)
            .expect("both are of one document")
    }

    /// Rebuilds a text from the edits of its [`Self::history`].
    ///
    /// Takes exactly what an empty replica would receive as a change: every
    /// station counts from one, every anchor is present, and the rank law of
    /// the `run` module holds in full.
    pub(crate) fn from_history(
        document: DocumentId,
        inserted: &[ChangeRun],
        text: &str,
        removed: &DotRuns,
    ) -> Result<Self, FrameError> {
        let by_dot = canonical_by_dot(inserted, removed).ok_or(FrameError::InvalidFormat)?;
        // A change removes only what it does not insert, which is absent here.
        if let Some(run) = removed.runs().next() {
            return Err(TextError::Unplaced { dot: run.first() }.into());
        }
        // Later runs of a station follow on its first.
        let stations = by_dot.chunk_by(|a, b| a.span.first.station() == b.span.first.station());
        for first in stations.map(|runs| runs[0].span.first) {
            if first.counter() != 1 {
                let station = first.station();
                return Err(TextError::HistoryGap { station }.into());
            }
        }
        let tick_at = |anchor| {
            let dot = Dot::try_from(anchor).ok()?;
            let after = by_dot.partition_point(|run| run.span.first <= dot);
            let span = by_dot[after.checked_sub(1)?].span;
            span.least_tick(dot).filter(|_| dot <= span.last())
        };
        let mut last_rank = 0;
        for ChangeRun { span, .. } in inserted {
            let dot = span.first;
            let anchored = match span.anchor.dot() {
                None => span.first_tick == 1,
                Some(anchor) => {
                    tick_at(anchor).ok_or(TextError::Unplaced { dot })? < span.first_tick
                }
            };
            if !anchored || span.first_tick > last_rank + 1 {
                return Err(TextError::InvalidRank { dot }.into());
            }
            last_rank = last_rank.max(span.last_tick());
        }

        // Runs at the origin take their places when woven. All others wait
        // apart for one rebuild, which is cheaper than placing each.
        let mut whole = Self::empty(document);
        let mut apart = Rhapsody::new();
        // From the last tick down, siblings arrive in their stored order.
        for ChangeRun { span, .. } in inserted.iter().rev() {
            let woven = match span.anchor {
                Anchor::Origin => span.weave(&mut whole.sequence),
                _ => span.weave_singly(&mut apart),
            };
            assert!(woven, "canonical runs share no dot");
        }
        if apart.skeleton_len() > 0 {
            whole.join(&apart);
        }
        let elements = by_dot.iter().flat_map(|run| run.elements(text));
        whole.characters = elements
            .filter_map(|(dot, _, glyph)| Some((dot, glyph?)))
            .collect();
        whole.last_rank = last_rank;
        let gone = by_dot.iter().filter(|run| run.text.is_none());
        let gone: DotRuns = gone.map(|run| run.span.dots()).collect();
        if !gone.is_empty() {
            whole.remove(&gone);
        }
        Ok(whole)
    }

    /// The last counter held from a station, or zero.
    pub(crate) fn end_of(&self, station: u32) -> u64 {
        self.sequence.woven().high_water_of(station)
    }

    /// Joins another sequence of this document by ordering both afresh.
    pub(crate) fn join(&mut self, incoming: &Rhapsody) {
        let sequence = &self.sequence;
        self.sequence = sequence.causal_merge(sequence.woven(), incoming, incoming.woven());
    }

    /// Hides retained elements and drops their characters.
    pub(crate) fn remove(&mut self, removed: &DotRuns) {
        let mut seen = DotSet::new();
        for dot in removed.runs().flat_map(Run::dots) {
            let _ = seen.insert(dot);
            self.characters.remove(&dot);
        }
        // Joining an empty sequence that has seen these dots hides them.
        let held = self.sequence.woven().clone();
        self.sequence
            .causal_merge_from(&held, &Rhapsody::new(), &seen);
        self.removed.extend(removed);
    }

    /// Document and generation under which the state may be merged.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.document
    }

    /// Builds a clean, zero-tombstone snapshot of this snapshot's visible text
    /// under a fresh `next_document` and shared `seed_station`.
    ///
    /// # Cutover preconditions
    ///
    /// - Before calling `compact_into`, the host must freeze writes on the old
    ///   generation and run a drain/acknowledgement barrier (`claim()` /
    ///   `changes_since()`) so this cutover snapshot covers every participating
    ///   writer's acknowledged frontier. Late old-generation frames are refused
    ///   with [`TextError::DocumentMismatch`] in the new generation; any
    ///   unreachable writers must be explicitly fenced or reconciled by the host.
    /// - Every peer joining `next_document` must restore from the same compacted
    ///   base (either distributed once by a coordinator or derived from an
    ///   identical cutover snapshot under a reserved non-writing `seed_station`)
    ///   before resuming edits under distinct local [`Writer`] stations. Building
    ///   independently under different peer stations creates distinct dot histories
    ///   that duplicate text on merge.
    /// - Persisted [`Anchor`](super::Anchor) values from the old generation are
    ///   rejected by [`Self::resolve_anchor`] on `next_document` and must be
    ///   invalidated or re-anchored by the host at cutover.
    ///
    /// # Errors
    ///
    /// Refuses `next_document == self.document()` with [`TextError::SameDocument`]
    /// and refuses visible text longer than `limits.max_retained()` with
    /// [`TextError::LimitExceeded`].
    pub fn compact_into(
        &self,
        next_document: DocumentId,
        seed_station: u32,
        limits: TextLimits,
    ) -> Result<Self, TextError> {
        if next_document == self.document {
            return Err(TextError::SameDocument {
                document: next_document,
            });
        }
        let visible = self.sequence.order_len();
        limits.check(visible)?;
        let Some(len) = NonZeroU32::new(visible as u32) else {
            return Ok(Self::empty(next_document));
        };
        let first = Dot::from_parts(seed_station, 1).expect("one-based counter");
        let span = InsertionRun {
            first,
            anchor: Anchor::Origin,
            len,
            first_tick: 1,
        };
        let mut sequence = Rhapsody::new();
        assert!(
            span.weave(&mut sequence),
            "fresh sequence admits single run"
        );
        let characters = (0u32..)
            .map(|offset| span.dot_at(offset))
            .zip(self.visible_chars())
            .collect();
        Ok(Self {
            document: next_document,
            sequence,
            characters,
            removed: DotRuns::default(),
            last_rank: span.last_tick(),
        })
    }

    /// The order of all elements, tombstones included.
    /// Outside the semver promise, for testing and proofs.
    #[doc(hidden)]
    #[must_use]
    pub const fn sequence(&self) -> &Rhapsody {
        &self.sequence
    }

    /// The visible characters by dot.
    ///
    /// Outside the semver promise, for testing and proofs.
    #[doc(hidden)]
    #[must_use]
    pub const fn characters(&self) -> &BTreeMap<Dot, char> {
        &self.characters
    }

    /// Lazily iterates visible Unicode scalars in document order with O(1)
    /// auxiliary space and cursor reuse across contiguous runs.
    pub(crate) fn visible_chars(&self) -> VisibleChars<'_> {
        self.visible_chars_in(0..self.sequence.order_len())
    }

    /// Lazily iterates visible Unicode scalars in `range` (`range` must be in bounds).
    pub(crate) fn visible_chars_in(&self, range: Range<usize>) -> VisibleChars<'_> {
        VisibleChars {
            snapshot: self,
            range,
            cursor: None,
        }
    }
}

impl AsRef<Snapshot> for Snapshot {
    fn as_ref(&self) -> &Snapshot {
        self
    }
}

pub(crate) struct VisibleChars<'a> {
    snapshot: &'a Snapshot,
    range: Range<usize>,
    cursor: Option<Peekable<btree_map::Range<'a, Dot, char>>>,
}

impl Iterator for VisibleChars<'_> {
    type Item = char;

    fn next(&mut self) -> Option<char> {
        let offset = self.range.next()?;
        let dot = self
            .snapshot
            .sequence
            .order_at(offset)
            .expect("visible offset is in bounds");
        if let Some(cursor) = self.cursor.as_mut()
            && let Some(&(&key, &ch)) = cursor.peek()
            && key == dot
        {
            cursor.next();
            return Some(ch);
        }
        let mut cursor = self.snapshot.characters.range(dot..).peekable();
        let (&key, &ch) = cursor.next().expect("visible dot has a character");
        debug_assert_eq!(key, dot);
        self.cursor = Some(cursor);
        Some(ch)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
}

impl ExactSizeIterator for VisibleChars<'_> {}

impl fmt::Debug for Snapshot {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Snapshot")
            .field("document", &self.document)
            .field("visible", &self.characters.len())
            .field("retained", &self.sequence().skeleton_len())
            .finish()
    }
}
