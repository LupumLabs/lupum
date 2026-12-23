use alloc::collections::BTreeMap;
use alloc::vec;
use core::fmt;

use minerva::metis::{Dot, DotSet, DotStore, Rhapsody, SnapshotDecodeError};

use crate::dots::DotRuns;
use crate::run::tick_of;
use crate::{DocumentId, Error, Limits};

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
    pub(crate) caret: Caret,
}

/// The last local insertion: the element it follows, if any, and its first dot.
///
/// Nothing stands between the two, not even a tombstone, until a peer's history
/// arrives. The next insertion there can skip a walk over all the earlier ones.
#[derive(Clone, Copy, Default)]
pub(crate) struct Caret(Option<(Option<Dot>, Dot)>);

impl Caret {
    pub(crate) const fn new(after: Option<Dot>, first: Dot) -> Self {
        Self(Some((after, first)))
    }

    /// The element right after this one, tombstones included, if known.
    pub(crate) fn first_after(self, after: Option<Dot>) -> Option<Dot> {
        self.0
            .filter(|(held, _)| *held == after)
            .map(|(_, first)| first)
    }
}

// The sequence already implies it, so it tells no two snapshots apart.
impl PartialEq for Caret {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Caret {}

impl Snapshot {
    pub(crate) fn empty(document: DocumentId) -> Self {
        Self {
            document,
            sequence: Rhapsody::new(),
            characters: BTreeMap::new(),
            removed: DotRuns::default(),
            last_rank: 0,
            caret: Caret::default(),
        }
    }

    /// Decodes Minerva sequence bytes under the retained-locus limit, then
    /// checks the resulting snapshot against its visible character bindings.
    ///
    /// Callers bound transport bytes and decoded character counts at framing.
    /// Outside the semver promise, for testing and proofs.
    ///
    /// # Errors
    ///
    /// Refuses invalid sequence bytes, over-budget frames, or parts that fail
    /// [`Self::try_from_parts`].
    #[doc(hidden)]
    pub fn try_from_sequence_bytes(
        document: DocumentId,
        sequence_bytes: &[u8],
        characters: BTreeMap<Dot, char>,
        limits: Limits,
    ) -> Result<Self, Error> {
        limits.check(characters.len())?;
        check_sequence_budget(sequence_bytes, limits)?;
        let sequence =
            Rhapsody::from_snapshot_bytes(sequence_bytes).map_err(Error::SequenceDecode)?;
        Self::try_from_parts(document, sequence, characters, limits)
    }

    /// Checks decoded parts before they can be merged or used to resume a writer.
    ///
    /// The caller supplies complete, authentic history for this document. Apply
    /// framing limits before building the parts. To decode a sequence under
    /// the locus cap, use [`Self::try_from_sequence_bytes`]. Outside the semver
    /// promise, for testing and proofs.
    ///
    /// # Errors
    ///
    /// Refuses over-limit state, gaps in station counters, unplaced loci, ranks
    /// that writers of the retained history could not have assigned, and a map
    /// that differs from the visible dots.
    #[doc(hidden)]
    pub fn try_from_parts(
        document: DocumentId,
        sequence: Rhapsody,
        characters: BTreeMap<Dot, char>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let retained = sequence.skeleton_len();
        limits.check(retained)?;
        limits.check(characters.len())?;
        let context = sequence.woven();
        if let Some(row) = context
            .stations()
            .find(|row| row.floor() != row.high_water())
        {
            return Err(Error::HistoryGap {
                station: row.station(),
            });
        }

        // Check the rank law in full. See the `run` module.
        let tick_at = |dot| {
            let locus = sequence.locus(dot)?;
            tick_of(dot, locus.rank).filter(|&tick| tick <= retained as u64)
        };
        let mut occupied = vec![false; retained];
        let mut last_rank = 0;
        let mut previous = None;
        let mut removed = DotRuns::default();
        for dot in context.dots() {
            if !sequence.is_reachable(dot) {
                return Err(Error::Unplaced { dot });
            }
            let tick = tick_at(dot).ok_or(Error::InvalidRank { dot })?;
            let anchor = sequence.locus(dot).and_then(|locus| locus.anchor.dot());
            let anchored = match anchor {
                None => tick == 1,
                Some(anchor) => Dot::try_from(anchor)
                    .ok()
                    .and_then(tick_at)
                    .is_some_and(|floor| floor < tick),
            };
            let rises =
                previous.is_none_or(|(station, floor)| station != dot.station() || floor < tick);
            if !(anchored && rises) {
                return Err(Error::InvalidRank { dot });
            }
            previous = Some((dot.station(), tick));
            occupied[tick as usize - 1] = true;
            last_rank = last_rank.max(tick);
            if !sequence.is_visible(dot) {
                removed.insert(dot.into());
            }
        }
        if let Some(gap) = occupied.iter().position(|&held| !held)
            && let Some(dot) = context
                .dots()
                .find(|&dot| tick_at(dot).is_some_and(|tick| tick > gap as u64))
        {
            return Err(Error::InvalidRank { dot });
        }
        for dot in sequence.dots() {
            if !characters.contains_key(&dot) {
                return Err(Error::MissingCharacter { dot });
            }
        }
        for &dot in characters.keys() {
            if !sequence.is_visible(dot) {
                return Err(Error::UnexpectedCharacter { dot });
            }
        }

        Ok(Self {
            document,
            sequence,
            characters,
            removed,
            last_rank,
            caret: Caret::default(),
        })
    }

    /// The last counter held from a station, or zero.
    pub(crate) fn end_of(&self, station: u32) -> u64 {
        self.sequence.woven().high_water_of(station)
    }

    /// Joins another sequence of this document by ordering both afresh.
    pub(crate) fn join(&mut self, incoming: &Rhapsody) {
        let sequence = &self.sequence;
        self.sequence = sequence.causal_merge(sequence.woven(), incoming, incoming.woven());
        self.caret = Caret::default();
    }

    /// Hides retained elements and drops their characters.
    pub(crate) fn remove(&mut self, removed: &DotRuns) {
        let mut seen = DotSet::new();
        for dot in removed.dots() {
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

    /// Sequence and tombstones for encoding with Minerva's snapshot codec.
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
}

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

// Minerva 0.3.14 validates v1 but has no caller-supplied expansion budget.
// Charge the fixed-width table before Minerva materializes any rank columns.
fn check_sequence_budget(bytes: &[u8], limits: Limits) -> Result<(), Error> {
    const HEADER: usize = 9;
    const RUN: usize = 46;
    let (header, body) = bytes.split_first_chunk::<HEADER>().ok_or({
        Error::SequenceDecode(SnapshotDecodeError::UnexpectedLength {
            expected: HEADER,
            found: bytes.len(),
        })
    })?;
    if header[0] != 1 {
        return Err(Error::SequenceDecode(SnapshotDecodeError::UnknownVersion(
            header[0],
        )));
    }
    let runs = u32::from_be_bytes(header[1..5].try_into().expect("fixed run count"));
    let free = u32::from_be_bytes(header[5..9].try_into().expect("fixed free count"));
    // Every canonical run contains at least two loci.
    limits.check(2 * u64::from(runs) + u64::from(free))?;
    let (rows, _) = body.as_chunks::<RUN>();
    let Some(table) = rows.get(..runs as usize) else {
        // An incomplete table cannot reach expansion. Preserve Minerva's
        // first malformed-row or truncation error.
        return Ok(());
    };
    let mut total = u64::from(free);
    for row in table {
        // The run length follows the station and base counter.
        total += u64::from(u32::from_be_bytes(
            row[12..16].try_into().expect("fixed length"),
        ));
        limits.check(total)?;
    }
    Ok(())
}
