import Minerva.Experiments.FutureEvidence.ProfileOrderedTruth
import Minerva.Verification.DependentPayload.WriterRestorationEvents

/-!
# Ordered truth from actual generated restoration returns

Both evidence profiles are based at the initial cut. Their supports give an
ordered release/cleanup observation, while the accepted receipt and reference
cleanup retain the packet, logical owner, scalar, callbacks and return equations.
The truth pair supplies no runtime authority. Parent cleanup remains reference-only.
-/

namespace Minerva.Verification.DependentPayload.WriterRestorationObservation

open Aeneas Aeneas.Std Result CategoryTheory
open dependent_writer (Produced Written Packet WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input)
open Minerva.Process.Scoped
open Minerva.Verification.Issy BorrowLoans
open MinervaOrder.FutureEvidence
open Minerva.Experiments.FutureEvidence
open WriterRestorationEvents

variable {input : Input} {capacity index remaining : Usize} {before : U32}

/-- Cleanup timing is inherited from the checked nested principal composition. -/
theorem mem_cleanupEvidence (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) {cut : Cut}
    (f : (0 : Cut) ⟶ cut) (value : Accepted.Witness) :
    value ∈ (accepted.cleanupEvidence cleanup names).app f ↔
      4 ≤ cut.val ∧ value = accepted.witness names := by
  rw [accepted.cleanup_eq_nested cleanup names, Behavior.principal_join]
  have principal := Behavior.mem_principal (B := Accepted.values)
    (Accepted.releaseArrow ≫ Accepted.cleanupArrow) (accepted.witness names) f value
  constructor
  · intro member
    obtain ⟨k, _, same⟩ := principal.mp member
    exact ⟨leOfHom k, same.symm⟩
  · rintro ⟨later, rfl⟩
    exact principal.mpr ⟨homOfLE later, Subsingleton.elim _ _, rfl⟩

theorem cleanup_support_le_release
    (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) :
    (ProfilePartialElements.support (accepted.cleanupEvidence cleanup names)).Le
      (ProfilePartialElements.support (accepted.evidence names)) := by
  intro cut f
  rw [ProfilePartialElements.support_arrows, ProfilePartialElements.support_arrows]
  rintro ⟨value, member⟩
  obtain ⟨later, rfl⟩ := (mem_cleanupEvidence accepted cleanup names f value).mp member
  exact ⟨accepted.witness names, (accepted.mem_evidence names f _).mpr ⟨by omega, rfl⟩⟩

/-- The actual accepted return and independent cleanup certificate determine truth. -/
noncomputable def observation (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) :
    (ProfileOrderedTruth.algebra Cut).A.obj (0 : Cut) :=
  ProfileOrderedTruth.pair (ProfilePartialElements.support (accepted.evidence names))
    (ProfilePartialElements.support (accepted.cleanupEvidence cleanup names))
    (cleanup_support_le_release accepted cleanup names)

theorem release_arrows (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) {cut : Cut}
    (f : (0 : Cut) ⟶ cut) :
    (ProfileOrderedTruth.release.f.app (0 : Cut) (observation accepted cleanup names)).arrows f ↔
      3 ≤ cut.val := by
  rw [observation, ProfileOrderedTruth.release_pair, ProfilePartialElements.support_arrows]
  constructor
  · rintro ⟨value, member⟩
    exact ((accepted.mem_evidence names f value).mp member).1
  · intro later
    exact ⟨accepted.witness names, (accepted.mem_evidence names f _).mpr ⟨later, rfl⟩⟩

theorem cleanup_arrows (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) {cut : Cut}
    (f : (0 : Cut) ⟶ cut) :
    (ProfileOrderedTruth.cleanup.f.app (0 : Cut) (observation accepted cleanup names)).arrows f ↔
      4 ≤ cut.val := by
  rw [observation, ProfileOrderedTruth.cleanup_pair, ProfilePartialElements.support_arrows]
  constructor
  · rintro ⟨value, member⟩
    exact ((mem_cleanupEvidence accepted cleanup names f value).mp member).1
  · intro later
    exact ⟨accepted.witness names, (mem_cleanupEvidence accepted cleanup names f _).mpr
      ⟨later, rfl⟩⟩

/-- Restriction changes the observation world, without reconstructing any receipt. -/
noncomputable def atCut (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) (cut : Cut) :
    (ProfileOrderedTruth.algebra Cut).A.obj cut :=
  (ProfileOrderedTruth.algebra Cut).A.map
    (homOfLE (show (0 : Cut) ≤ cut from Nat.zero_le cut.val))
    (observation accepted cleanup names)

theorem release_current_iff (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) (cut : Cut) :
    (ProfileOrderedTruth.release.f.app cut (atCut accepted cleanup names cut)).arrows (𝟙 cut) ↔
      3 ≤ cut.val := by
  rw [atCut, ProfileOrderedTruth.release_restrict]
  exact release_arrows accepted cleanup names _

theorem cleanup_current_iff (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) (cut : Cut) :
    (ProfileOrderedTruth.cleanup.f.app cut (atCut accepted cleanup names cut)).arrows (𝟙 cut) ↔
      4 ≤ cut.val := by
  rw [atCut, ProfileOrderedTruth.cleanup_restrict]
  exact cleanup_arrows accepted cleanup names _

/-- A false current observation can retain a later release, so it is not bottom. -/
theorem observation_ne_bottom (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) :
    observation accepted cleanup names ≠ Algebra.bottom (ProfileOrderedTruth.algebra Cut) 0 := by
  intro same
  have later := (release_arrows accepted cleanup names Accepted.releaseArrow).mpr (by decide)
  rw [same, ProfileOrderedTruth.release_bottom] at later
  exact later

theorem atCut_ne_bottom (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) (cut : Cut) :
    atCut accepted cleanup names cut ≠ Algebra.bottom (ProfileOrderedTruth.algebra Cut) cut := by
  intro same
  let future : cut ⟶ (4 : Cut) := homOfLE (Nat.le_of_lt_succ cut.isLt)
  have later : (ProfileOrderedTruth.release.f.app cut
      (atCut accepted cleanup names cut)).arrows future := by
    rw [atCut, ProfileOrderedTruth.release_restrict]
    exact (release_arrows accepted cleanup names _).mpr (by decide)
  rw [same, ProfileOrderedTruth.release_bottom] at later
  exact later

/-- The chosen observation algebra is genuinely nonfree on the existing five cuts. -/
theorem observation_algebra_not_free :
    ¬ ∃ B : Cut ⥤ Type, Nonempty (ProfileOrderedTruth.algebra Cut ≅ monad.free.obj B) :=
  ProfileOrderedTruth.not_free_at_top

/-- Each source witness retains its whole packet and binding beside the truth pair. -/
theorem witness_retained (accepted : Accepted input capacity index remaining before)
    (names : Handoff.Names) :
    (accepted.receipt.bind names).packetAt (accepted.witness names).1 =
        some (accepted.witness names).2.1 ∧
      (accepted.witness names).2.2 =
        WriterModel.numeral (accepted.witness names).2.1.completion :=
  ⟨(accepted.receipt.bind names).packetAt_bound, accepted.latest⟩

/-- Actual generated returns derive the accepted value; frame admission separately
derives the reference cleanup. No truth observation replaces either obligation. -/
theorem from_receipt (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (names : Handoff.Names) (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ accepted : Accepted input capacity index remaining before,
      ∃ cleanup : accepted.ReferenceCleanup,
        accepted.receipt = receipt ∧
        cleanup = accepted.referenceCleanup n i s c b frame allowed ∧
        dependent_writer.produce input capacity index remaining before =
          ok (.Ok accepted.receipt.owner, accepted.receipt.back, accepted.receipt.after) ∧
        Produced.write accepted.receipt.owner = ok (.Written accepted.written, accepted.writeBack) ∧
        Written.release accepted.written =
          ok (.Released accepted.receipt.owner.packet, accepted.releaseBack) ∧
        accepted.receipt.back (.Ok (accepted.writeBack
          (.Written (accepted.releaseBack (.Released accepted.receipt.owner.packet))))) =
            WriterModel.numeral accepted.receipt.owner.packet.completion ∧
        observation accepted cleanup names ≠ Algebra.bottom (ProfileOrderedTruth.algebra Cut) 0 := by
  obtain ⟨accepted, same⟩ := accepted_from_receipt receipt
  let cleanup := accepted.referenceCleanup n i s c b frame allowed
  exact ⟨accepted, cleanup, same, rfl, accepted.receipt.returned, accepted.write_returned,
    accepted.release_returned, accepted.restored, observation_ne_bottom accepted cleanup names⟩

/-- An exact refusal admits no accepted observation, at any chosen truth value. -/
theorem refusal_no_observation {after : Usize} {error : dependent_payload.continuation.Error}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (.Err error, back, after)) (names : Handoff.Names)
    (q : (ProfileOrderedTruth.algebra Cut).A.obj (0 : Cut)) :
    ¬ ∃ accepted : Accepted input capacity index remaining before,
      ∃ cleanup : accepted.ReferenceCleanup, observation accepted cleanup names = q := by
  rintro ⟨accepted, _, _⟩
  exact refusal_no_returned returned names 3 (accepted.witness names)
    ⟨accepted, (accepted.mem_evidence names _ _).mpr ⟨by decide, rfl⟩⟩

theorem outer_no_observation
    (outer : dependent_writer.produce input capacity index remaining before = div ∨
      ∃ error, dependent_writer.produce input capacity index remaining before = fail error)
    (names : Handoff.Names) (q : (ProfileOrderedTruth.algebra Cut).A.obj (0 : Cut)) :
    ¬ ∃ accepted : Accepted input capacity index remaining before,
      ∃ cleanup : accepted.ReferenceCleanup, observation accepted cleanup names = q := by
  rintro ⟨accepted, _, _⟩
  exact outer_no_returned outer names 3 (accepted.witness names)
    ⟨accepted, (accepted.mem_evidence names _ _).mpr ⟨by decide, rfl⟩⟩

end Minerva.Verification.DependentPayload.WriterRestorationObservation

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.mem_cleanupEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.mem_cleanupEvidence

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_support_le_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_support_le_release

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.observation

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.release_arrows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.release_arrows

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_arrows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_arrows

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.atCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.atCut

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.release_current_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.release_current_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_current_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.cleanup_current_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.observation_ne_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.observation_ne_bottom

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.atCut_ne_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.atCut_ne_bottom

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.observation_algebra_not_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.observation_algebra_not_free

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.witness_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.witness_retained

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.from_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.refusal_no_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.refusal_no_observation

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationObservation.outer_no_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationObservation.outer_no_observation
