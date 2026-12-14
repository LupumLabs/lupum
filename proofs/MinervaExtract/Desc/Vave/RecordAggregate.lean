import Desc.Vave.RecordSigma
import Vav.RecordAggregate

/-!
# Full motives at the retained-record lowering boundary

Only continued executions retain a record. Its semantic generator preserves the
label, endpoint witness, and ordered dependent entries across every tail outcome.
The section certificate is semantic; execution and authority use the existing
extracted continuation judgments.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open MinervaExtract.ResultModel

namespace Desc.Vave.Continuation

variable {C : Type} [Category.{0} C]

noncomputable def endpointWitness (world : C) (endpoint : vave.Endpoint) :
    (Assignment.support ((Functor.const C).obj vave.Endpoint)).obj
      ⟨world, Behavior.pure endpoint⟩ :=
  ⟨endpoint, by
    change endpoint ∈ (Behavior.pure (B := (Functor.const C).obj vave.Endpoint) endpoint).app (𝟙 world)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self endpoint⟩

noncomputable def Checked.recordValue {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint))).obj world :=
  let code := checked.record.realized.checked.code.recordCode checked.record.entry
  code.labeled snapshotReadout checked.values
    (Vav.Indexed.eval checked.record.realized.checked.code.condition
      (cursorReadout endpoint, checked.values))
    (Behavior.pure endpoint) (endpointWitness world endpoint)

theorem Checked.recordValue_observation {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    Vav.RecordSigma.observe (checked.binding endpoint).record =
      Vav.RecordSigma.observeValue (checked.recordValue world endpoint) :=
  Record.binding_sigma checked.record world (Behavior.pure endpoint)
    (endpointWitness world endpoint) checked.values _ checked.agree (checked.binding endpoint)

/-- A retained value lies over the generator observed through the extracted record API. -/
def RetainedMotive {source : owned.continuation.Captured} (checked : Checked source)
    {E : Algebra C} (r : E ⟶ (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra)
    (world : C) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    ∃ value : E.A.obj world,
      r.f.app world value = Behavior.pure (checked.recordValue world endpoint) ∧
      vave.continuation.Execution.retained ⟨source, state⟩ = ok (some ⟨source, endpoint⟩) ∧
      vave.continuation.Retained.record ⟨source, endpoint⟩ = ok (checked.binding endpoint).record ∧
      Vav.RecordSigma.observe (checked.binding endpoint).record =
        Vav.RecordSigma.observeValue (checked.recordValue world endpoint)
  | _ => vave.continuation.Execution.retained ⟨source, state⟩ = ok none

theorem retained_motive {source : owned.continuation.Captured} (checked : Checked source)
    {E : Algebra C}
    {r : E ⟶ (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra}
    (h : (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).BranchLift r)
    (world : C) (state : vave.continuation.State) : RetainedMotive checked r world state := by
  cases state with
  | NotStarted | Refused | Faulted => rfl
  | Continued endpoint tail =>
    let lifted :=  (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).liftSection h
    exact ⟨lifted.val.f.app world (Behavior.pure (checked.recordValue world endpoint)),
      lifted.projection_apply world _, (retained_interprets checked endpoint tail).1,
      (retained_interprets checked endpoint tail).2.1,
      checked.recordValue_observation world endpoint⟩

theorem Derivation.source_eq {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.continuation.Execution}
    (derivation : Derivation checked bit before origin frame execution after) :
    execution.source = source := by
  cases derivation <;> rfl

/-- The motive certificate accompanies the actual run, trace, and outcome-specific authority. -/
theorem run_motive {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame)
    {E : Algebra C}
    {r : E ⟶ (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra}
    (h : (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).BranchLift r)
    (world : C) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedMotive checked r world state := by
  obtain ⟨⟨actual, state⟩, after, call, derivation⟩ := run_spec checked bit ready
  have same := derivation.source_eq
  change actual = source at same
  subst actual
  exact ⟨state, after, call, derivation, derivation.authority ready.owns,
    derivation.trace, outcome_eq _, retained_motive checked h world state⟩

/-- The restricted motive lies over the same ambient generator used by the retained API. -/
def WorldMotiveValue {D : Type} [Category.{0} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {source : owned.continuation.Captured} (checked : Checked source)
    (K : Algebra (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra.A.Elements)
    (world : D) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    ∃ value : (ResolvedIndex.coupling
        (WorldLift.restrictObj J exact (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra)
        (WorldLift.restrictObj
          (WorldLift.elements J (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra.A)
          (WorldLift.elements_exact J lifts
            (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra.A) K)).A.obj world,
      value.1 = Behavior.pure (checked.recordValue (J.obj world) endpoint)
  | _ => True

theorem RetainedMotive.world {D : Type} [Category.{0} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {source : owned.continuation.Captured} {checked : Checked source}
    (K : Algebra (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra.A.Elements)
    (world : D) {state : vave.continuation.State}
    (retained : RetainedMotive checked (ResolvedIndex.projection _ K) (J.obj world) state) :
    WorldMotiveValue J lifts exact checked K world state := by
  cases state with
  | NotStarted | Refused | Faulted => trivial
  | Continued endpoint tail =>
    obtain ⟨value, projects, _⟩ := retained
    exact ⟨(ResolvedIndex.worldRestrictionIso J lifts exact _ K).hom.f.app world value, projects⟩

theorem run_world_motive {D : Type} [Category.{0} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame)
    (K : Algebra (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).algebra.A.Elements)
    (h : (Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).BranchLift
      (ResolvedIndex.projection _ K)) (world : D) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedMotive checked (ResolvedIndex.projection _ K) (J.obj world) state ∧
      WorldMotiveValue J lifts exact checked K world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained⟩ :=
    run_motive checked bit ready h (J.obj world)
  exact ⟨state, after, call, derivation, authority, trace, outcome, retained,
    retained.world J lifts exact K world⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.endpointWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.endpointWitness

/-- info: 'Desc.Vave.Continuation.Checked.recordValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.recordValue

/-- info: 'Desc.Vave.Continuation.Checked.recordValue_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.recordValue_observation

/-- info: 'Desc.Vave.Continuation.RetainedMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.RetainedMotive

/-- info: 'Desc.Vave.Continuation.retained_motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_motive

/-- info: 'Desc.Vave.Continuation.Derivation.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Derivation.source_eq

/-- info: 'Desc.Vave.Continuation.run_motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_motive

/-- info: 'Desc.Vave.Continuation.WorldMotiveValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.WorldMotiveValue

/-- info: 'Desc.Vave.Continuation.RetainedMotive.world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.RetainedMotive.world

/-- info: 'Desc.Vave.Continuation.run_world_motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_world_motive
