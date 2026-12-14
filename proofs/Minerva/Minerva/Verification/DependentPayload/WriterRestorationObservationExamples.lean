import Minerva.Verification.DependentPayload.WriterRestorationObservation
import Minerva.Verification.DependentPayload.WriterRestorationEventsExamples

/-! Actual generated success and refusal controls for ordered truth. -/

namespace Minerva.Verification.DependentPayload.WriterRestorationObservationExamples

open Aeneas Aeneas.Std Result CategoryTheory
open Minerva.Process.Scoped
open Minerva.Verification.Issy BorrowLoans
open MinervaOrder.FutureEvidence
open Minerva.Experiments.FutureEvidence
open WriterRestorationEvents WriterRestorationObservation

variable {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
  {before : U32}

/-- Cut two observes neither event; cut three observes child release alone;
cut four observes both. The cut-two value still carries future truth. -/
theorem current_controls (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) :
    let released := fun cut : Cut =>
      (ProfileOrderedTruth.release.f.app cut (atCut accepted cleanup names cut)).arrows (𝟙 cut)
    let cleaned := fun cut : Cut =>
      (ProfileOrderedTruth.cleanup.f.app cut (atCut accepted cleanup names cut)).arrows (𝟙 cut)
    ¬ released 2 ∧ ¬ cleaned 2 ∧ released 3 ∧ ¬ cleaned 3 ∧ released 4 ∧ cleaned 4 ∧
      atCut accepted cleanup names 2 ≠ Algebra.bottom (ProfileOrderedTruth.algebra Cut) 2 := by
  dsimp only
  rw [release_current_iff, cleanup_current_iff, release_current_iff,
    cleanup_current_iff, release_current_iff, cleanup_current_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    atCut_ne_bottom accepted cleanup names 2⟩

/-- The truth maps come from a three-element greatest-cut carrier, which cannot
be a free finite-powerset carrier on any set of generators. -/
theorem greatest_cut_card :
    Nat.card ((ProfileOrderedTruth.algebra Cut).A.obj (4 : Cut)) = 3 := by
  exact ProfileOrderedTruth.terminal_card (LateWorld.ofOrderTop Cut).terminal

theorem nonfree_control :
    ¬ ∃ B : Cut ⥤ Type, Nonempty (ProfileOrderedTruth.algebra Cut ≅ monad.free.obj B) :=
  observation_algebra_not_free

/-- Reuse the actual generated success, retaining all return equations and scalar
one with allowance two. Parent cleanup is separately certified reference execution. -/
theorem actual_success (names : Handoff.Names) (n : Nat) (i s c b : U32)
    (frame : Context U32) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ accepted : Accepted .One 5#usize 0#usize 8#usize 91#u32,
      ∃ cleanup : accepted.ReferenceCleanup,
        cleanup = accepted.referenceCleanup n i s c b frame allowed ∧
        dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
          ok (.Ok accepted.receipt.owner, accepted.receipt.back, accepted.receipt.after) ∧
        dependent_writer.Produced.write accepted.receipt.owner =
          ok (.Written accepted.written, accepted.writeBack) ∧
        dependent_writer.Written.release accepted.written =
          ok (.Released accepted.receipt.owner.packet, accepted.releaseBack) ∧
        accepted.receipt.after = 2#usize ∧ accepted.written.writer.resource = 1#u32 ∧
        accepted.witness names = (names.owner, accepted.receipt.owner.packet, 1#u32) ∧
        (accepted.receipt.bind names).packetAt names.owner = some accepted.receipt.owner.packet ∧
        accepted.receipt.back (.Ok (accepted.writeBack
          (.Written (accepted.releaseBack (.Released accepted.receipt.owner.packet))))) = 1#u32 ∧
        ¬ (ProfileOrderedTruth.release.f.app 2 (atCut accepted cleanup names 2)).arrows (𝟙 2) ∧
        (ProfileOrderedTruth.release.f.app 3 (atCut accepted cleanup names 3)).arrows (𝟙 3) ∧
        ¬ (ProfileOrderedTruth.cleanup.f.app 3 (atCut accepted cleanup names 3)).arrows (𝟙 3) ∧
        (ProfileOrderedTruth.cleanup.f.app 4 (atCut accepted cleanup names 4)).arrows (𝟙 4) ∧
        atCut accepted cleanup names 2 ≠ Algebra.bottom (ProfileOrderedTruth.algebra Cut) 2 := by
  obtain ⟨accepted, _, produced, written, released, allowance, scalar, restored, _, _⟩ :=
    WriterRestorationEventsExamples.actual_success names
  let cleanup := accepted.referenceCleanup n i s c b frame allowed
  obtain ⟨early, _, child, parentLater, _, parent, nonbottom⟩ :=
    current_controls accepted cleanup names
  refine ⟨accepted, cleanup, rfl, produced, written, released, allowance, scalar, ?_,
    (accepted.receipt.bind names).packetAt_bound, restored, early, child, parentLater,
    parent, nonbottom⟩
  change (names.owner, accepted.receipt.owner.packet, accepted.written.writer.resource) = _
  rw [scalar]

/-- The real work-refusal outcome keeps its callback and allowance and admits no
accepted truth observation at any value of the observation carrier. -/
theorem actual_refusal (names : Handoff.Names) (value : Accepted.Witness)
    (q : (ProfileOrderedTruth.algebra Cut).A.obj (0 : Cut)) :
    dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 =
      ok (.Err (.Collection .Work), fun _ => 91#u32, 4#usize) ∧
    ¬ ∃ accepted : Accepted .Two 5#usize 4#usize 4#usize 91#u32,
      ∃ cleanup : accepted.ReferenceCleanup, observation accepted cleanup names = q := by
  obtain ⟨returned, _⟩ := WriterRestorationEventsExamples.actual_refusal names 3 value
  exact ⟨returned, refusal_no_observation returned names q⟩

end Minerva.Verification.DependentPayload.WriterRestorationObservationExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.current_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.current_controls

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.greatest_cut_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.greatest_cut_card

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.nonfree_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.nonfree_control

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.actual_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.actual_success

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.actual_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservationExamples.actual_refusal
