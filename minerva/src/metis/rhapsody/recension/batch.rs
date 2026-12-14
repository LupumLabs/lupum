use super::super::super::metathesis::{Metatheses, Metathesis};
use super::super::super::{Composer, DotSet, Dotted};
use super::super::ancestry::{AncestryQueryError, AncestryRelation, CoordinateError};
use super::super::placement::Dot;
use super::super::{Anchor, Locus, Rhapsody};
#[cfg(feature = "timing")]
use super::ProfiledMovement;
use super::{Recension, Verdict};
use crate::metis::dot::RawDot;

mod error;
mod observer;
mod placement;

pub use error::MovementBatchError;
#[cfg(feature = "timing")]
use observer::MovementTimer;
use observer::{MovementObserver, UnobservedMovement};
use placement::BatchPlacement;

type MovementReceipt = (Dot, Dotted<Metatheses>);

/// A scoped batch of strictly forward movement testimony.
///
/// The batch couples the movement [`Composer`] to the maintained reading so
/// record and decision state cannot advance independently. Each successful
/// [`move_to`](Self::move_to) updates a topology-only reading and its exact
/// ancestry coordinate immediately;
/// subsequent placement reads therefore see exactly the state the preceding
/// testimony chose. The positional thread is materialized once from the final
/// effective identity plane before [`Recension::with_movement_batch`] returns;
/// `Drop` repeats the same idempotent finalizer only during unwinding. A live batch
/// exposes only the placement reads that the topology can answer exactly; full
/// order and offset reads become available again only after the batch borrow
/// ends.
///
/// This is not a general collation transaction. Delayed, externally
/// retracting, pending, or out-of-rank testimony belongs on
/// [`Recension::collate`], whose undo-redo replay is total for those shapes. A
/// strictly forward cycle-former is admissible record state and remains a
/// surfaced replay refusal here.
pub struct MovementBatch<'a> {
    recension: &'a mut Recension,
    text: &'a Rhapsody,
    moves: &'a mut Composer<Metatheses>,
    placement: BatchPlacement,
    changed: bool,
}

impl MovementBatch<'_> {
    fn finish(&mut self) {
        if self.changed {
            let (performed, plays, anchored) = self.placement.take_materialized(self.text);
            self.recension.performed = performed;
            self.recension.plays = plays;
            self.recension.anchored = anchored;
            self.recension.refused = self
                .recension
                .plays
                .iter()
                .filter_map(|play| match play.verdict {
                    Verdict::Refused => Some(play.key.1),
                    Verdict::Applied { .. } => None,
                })
                .collect();
            self.recension.folded = self
                .moves
                .state()
                .store()
                .iter()
                .map(|(dot, testimony)| (dot, *testimony))
                .collect();
            self.changed = false;
        }
        if let Some(ancestry) = self.placement.take_ancestry() {
            self.recension.ancestry = Ok(ancestry);
        }
    }

    /// The effective locus after every move accepted by this batch.
    #[must_use]
    pub fn locus(&self, dot: Dot) -> Option<Locus> {
        self.placement.locus(dot)
    }

    /// Effective children in stored sibling order after every accepted move.
    pub fn children_of(&self, anchor: Anchor) -> impl Iterator<Item = Dot> + '_ {
        self.placement.children_of(anchor)
    }

    /// The visual-insert anchor in the batch's current effective topology.
    #[must_use]
    pub fn anchor_for_visual_insert(&self, after: Option<RawDot>) -> Anchor {
        self.placement.anchor_for_visual_insert(after)
    }

    /// Returns the current batch reading's inclusive ancestry relation.
    ///
    /// # Errors
    ///
    /// Returns a typed error for unknown operands or bounded structural
    /// exhaustion. Successful movements always leave the batch ready for the
    /// next query.
    pub fn relation(
        &mut self,
        descendant: Dot,
        ancestor: Dot,
    ) -> Result<AncestryRelation, AncestryQueryError> {
        self.placement.relation(descendant, ancestor)
    }

    /// Records and applies one strictly forward placed-to-placed move.
    ///
    /// A typed validation error is inert: the movement record and batch reading
    /// remain unchanged. Success supersedes every testimony this composer
    /// currently holds for `target`, returns the minted dot and causal delta,
    /// and makes the resulting replay verdict visible to the next placement
    /// read. A cycle-forming testimony is still a successful record write; its
    /// refusal is the replay's deterministic decision, just as in ordinary
    /// collation.
    ///
    /// # Errors
    ///
    /// Refuses before mutation unless the target and destination are placed
    /// in the batch reading and `to.rank` strictly extends every testimony
    /// already folded into it.
    pub fn move_to(
        &mut self,
        target: RawDot,
        to: Locus,
    ) -> Result<(Dot, Dotted<Metatheses>), MovementBatchError> {
        self.move_to_observed(target, to, UnobservedMovement)
            .map(|(receipt, ())| receipt)
    }

    /// Records one forward move while superseding exactly selected testimony.
    ///
    /// Unlike [`Self::move_to`], this door does not impose tidy whole-target
    /// supersession. It is for a caller replaying an owned movement receipt:
    /// unselected testimony remains in the record and participates in the
    /// fixed replay order. Every selected witness must be retained and name
    /// `target`; either mismatch refuses before topology or record mutation.
    ///
    /// # Errors
    ///
    /// Returns the validation errors of [`Self::move_to`], plus a typed
    /// refusal when `superseded` names absent testimony or another target.
    pub fn move_to_superseding(
        &mut self,
        target: RawDot,
        to: Locus,
        superseded: DotSet,
    ) -> Result<(Dot, Dotted<Metatheses>), MovementBatchError> {
        self.move_to_selected_observed(target, to, superseded, UnobservedMovement)
            .map(|(receipt, ())| receipt)
    }

    /// Records, applies, and attributes one strictly forward move.
    ///
    /// This first-party measurement surface is enabled by the `timing`
    /// feature. It shares the implementation used by [`Self::move_to`]; normal
    /// builds contain no clock reads.
    ///
    /// # Errors
    ///
    /// Returns the same inert validation errors as [`Self::move_to`].
    #[cfg(feature = "timing")]
    pub fn move_to_profiled(
        &mut self,
        target: RawDot,
        to: Locus,
    ) -> Result<ProfiledMovement, MovementBatchError> {
        self.move_to_observed(target, to, MovementTimer::default())
            .map(|((witness, delta), profile)| ProfiledMovement {
                witness,
                delta,
                profile,
            })
    }

    fn move_to_observed<O: MovementObserver>(
        &mut self,
        target: RawDot,
        to: Locus,
        observer: O,
    ) -> Result<(MovementReceipt, O::Output), MovementBatchError> {
        // The batch exclusively owns the composer through the later write.
        let superseded = self.moves.state().store().moves_of(target);
        self.move_to_selected_observed(target, to, superseded, observer)
    }

    fn move_to_selected_observed<O: MovementObserver>(
        &mut self,
        target: RawDot,
        to: Locus,
        superseded: DotSet,
        mut observer: O,
    ) -> Result<(MovementReceipt, O::Output), MovementBatchError> {
        let testimony = Metathesis { target, to };
        for selected in superseded.dots() {
            let Some(held) = self.moves.state().store().get(selected) else {
                return Err(MovementBatchError::UnknownSuperseded { witness: selected });
            };
            if held.target != target {
                return Err(MovementBatchError::SupersededTargetMismatch {
                    witness: selected,
                    target,
                    actual: held.target,
                });
            }
        }
        let witness = self.moves.state().next_dot(self.moves.station());
        if self.moves.state().context().contains(witness) {
            return Err(MovementBatchError::StationExhausted {
                station: witness.station(),
            });
        }
        let movement = self.placement.validate(witness, testimony, superseded)?;
        let phase_started = observer.mark();
        self.placement.apply(&movement, &mut observer)?;
        observer.topology_placed(phase_started);
        let phase_started = observer.mark();
        let receipt = self.moves.compose(|assigned| {
            (
                Metatheses::singleton(assigned, testimony),
                movement.superseded,
            )
        });
        observer.record_composed(phase_started);
        debug_assert_eq!(receipt.0, witness, "the composer minted the previewed dot");
        self.changed = true;
        Ok((receipt, observer.finish()))
    }
}

impl Drop for MovementBatch<'_> {
    fn drop(&mut self) {
        self.finish();
    }
}

impl Recension {
    /// Runs a scoped batch of strictly forward placed-to-placed moves.
    ///
    /// The method first collates any state already present in `moves`, then
    /// retains ownership of the batch while `use_batch` receives only a mutable
    /// borrow. After the callback returns, the method explicitly materializes
    /// the positional thread before releasing either record or recension back
    /// to the caller. Safe destructor suppression therefore cannot separate the
    /// two. [`MovementBatch`]'s `Drop` is only the panic/unwind backstop.
    ///
    /// # Errors
    ///
    /// Refuses when any woven identity is unplaced in either the canonical text
    /// or current effective reading, or when the exact coordinate is
    /// structurally unavailable. A tentative suffix that cannot return its
    /// privately parked history to a fully placed state is rolled back and
    /// returned as [`MovementBatchError::UnplacedResult`].
    pub fn with_movement_batch<'a, R>(
        &'a mut self,
        text: &'a Rhapsody,
        moves: &'a mut Composer<Metatheses>,
        use_batch: impl FnOnce(&mut MovementBatch<'a>) -> R,
    ) -> Result<R, MovementBatchError> {
        self.collate(text, moves.state().store());
        if !text.unplaced.is_empty() || !self.performed.unplaced.is_empty() {
            return Err(MovementBatchError::UnplacedReading);
        }
        let ancestry = match core::mem::replace(
            &mut self.ancestry,
            Err(CoordinateError::InvariantViolation),
        ) {
            Ok(ancestry) => ancestry,
            Err(error) => {
                self.ancestry = Err(error);
                return Err(MovementBatchError::AncestryUnavailable(error));
            }
        };
        let placement = BatchPlacement::from_recension(self, ancestry);
        let mut batch = MovementBatch {
            recension: self,
            text,
            moves,
            placement,
            changed: false,
        };
        let result = use_batch(&mut batch);
        batch.finish();
        Ok(result)
    }
}

#[cfg(test)]
mod tests;
