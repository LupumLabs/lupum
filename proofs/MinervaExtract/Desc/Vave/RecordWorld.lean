import Desc.Vave.RecordAggregate
import Vav.RecordWorld

/-! The actual retained record supplies a motive over the rebuilt world-level aggregate. -/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open MinervaExtract.ResultModel

namespace Desc.Vave.Continuation

variable {C D : Type} [Category.{0} C] [Category.{0} D] (J : D ⥤ C)

theorem Checked.recordValue_world {source : owned.continuation.Captured}
    (checked : Checked source) (world : D) (endpoint : vave.Endpoint) :
    (Vav.RecordSigma.worldComparison J ((Functor.const C).obj vave.Endpoint)).app world
      (checked.recordValue (J.obj world) endpoint) = checked.recordValue world endpoint := by
  exact Vav.RecordSigma.worldComparison_labeled J _ _ _ _ _ _ _

theorem RetainedMotive.rebuiltWorld
    (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {source : owned.continuation.Captured} {checked : Checked source}
    {E : Algebra C}
    {r : E ⟶ (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra}
    (world : D) {state : vave.continuation.State}
    (retained : RetainedMotive checked r (J.obj world) state) :
    RetainedMotive checked (Vav.RecordSigma.worldProjection J _ lifts exact r) world state := by
  cases state with
  | NotStarted | Refused | Faulted => exact retained
  | Continued endpoint tail =>
    obtain ⟨value, projects, api, record, _⟩ := retained
    refine ⟨value, ?_, api, record, checked.recordValue_observation world endpoint⟩
    change (Vav.RecordSigma.aggregateWorldIso J _ lifts exact).hom.f.app world
      (r.f.app (J.obj world) value) = _
    rw [projects, Vav.RecordSigma.aggregateWorldIso_pure, checked.recordValue_world J]
    rfl

/-- Rebuilding the semantic index preserves all actual-run and retained-record guarantees. -/
theorem run_rebuilt_world_motive
    (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame)
    {E : Algebra C}
    {r : E ⟶ (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra}
    (h : (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).BranchLift r)
    (world : D) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedMotive checked r (J.obj world) state ∧
      RetainedMotive checked (Vav.RecordSigma.worldProjection J _ lifts exact r) world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained⟩ :=
    run_motive checked bit ready h (J.obj world)
  exact ⟨state, after, call, derivation, authority, trace, outcome, retained,
    retained.rebuiltWorld J lifts exact world⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Checked.recordValue_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.recordValue_world

/-- info: 'Desc.Vave.Continuation.RetainedMotive.rebuiltWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.RetainedMotive.rebuiltWorld

/-- info: 'Desc.Vave.Continuation.run_rebuilt_world_motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_rebuilt_world_motive
