import Minerva.Integration.PetriCleanupCustody
import Minerva.Verification.PetriCleanup
import Minerva.Verification.PetriApplication

/-!
# Cleanup projection through actual generated returns

Preparation changes scratch; successful application publishes that candidate.
Restoration uses the continuation returned by the actual preparation call.
Provider equations concern generated values, not native effects or authority.
In particular, functional refusal supplies no native no-commit certificate.
-/

namespace Minerva.Verification.PetriCleanupCustody

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet Minerva.Integration.PetriCleanup
open Minerva.Integration.PetriCleanupCustody
open Minerva.Verification.PetriCleanup

def snapshot {R : Type*} {X : Type} {width : ℕ} (layout : Fin width ≃ Place R)
    (source : execution.PetriExecution X) (custody : Custody) : State R :=
  ⟨read layout (alloc.vec.Vec.deref source.state.marking), custody⟩

variable {R : Type*} {X : Type} [DecidableEq R]
  {source : execution.PetriExecution X} {index : Std.Usize} {row : PetriTransition}
  {candidate : Slice Std.U64} {prepared : execution.PetriFiring X}
  {back : core.result.Result (execution.PetriFiring X) execution.PetriSelectionError →
    execution.PetriExecution X}

private theorem preparation_result
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back)) :
    prepared = { state := (PetriPreparation.withScratch source candidate).state, action := index } ∧
      back = PetriPreparation.restore source candidate := by
  have equation := actual.symm.trans
    (PetriPreparation.prepare_ready source index row candidate selected ready)
  obtain ⟨value, continuation⟩ := Prod.mk.inj (Result.ok.inj equation)
  exact ⟨core.result.Result.Ok.inj value, continuation⟩

theorem preparation_retains
    (layout : Fin source.state.marking.val.length ≃ Place R)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back)) :
    back (.Ok prepared) = PetriPreparation.withScratch source candidate ∧
      Step (snapshot layout source .invocation) .retain
        (snapshot layout (back (.Ok prepared)) .residual) := by
  obtain ⟨rfl, rfl⟩ := preparation_result selected ready actual
  exact ⟨rfl, .retain _⟩

theorem refusal_restores {E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (update : F) (error : E) (returned : execution.PetriFiring X)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back))
    (refused : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Err error))
    (applied : execution.PetriFiring.apply provider prepared update = ok (.Err error, returned)) :
    back (.Ok returned) = PetriPreparation.withScratch source candidate := by
  obtain ⟨rfl, rfl⟩ := preparation_result selected ready actual
  have equation := applied.symm.trans (PetriApplication.apply_refused provider _ update error refused)
  have same := (Prod.mk.inj (Result.ok.inj equation)).2
  subst returned
  rfl

theorem application_projects {E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (update : F) (next retired : X) (returned : execution.PetriFiring X)
    (layout : Fin source.state.marking.val.length ≃ Place R)
    (action : Action R) (custody : Custody)
    (rows : RowsAgree (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      (alloc.vec.Vec.deref source.state.candidate) layout action)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back))
    (accepted : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Ok next))
    (applied : execution.PetriFiring.apply provider prepared update = ok (.Ok retired, returned)) :
    Step (snapshot layout source custody) (.protocol action)
        (snapshot layout (back (.Ok returned)) custody) ∧
      (back (.Ok returned)).net = source.net ∧
      (back (.Ok returned)).state.«local» = next ∧
      (back (.Ok returned)).state.candidate = source.state.marking ∧
      retired = source.state.«local» ∧
      (back (.Ok returned)).state.remaining.val + 1 = source.state.remaining.val := by
  obtain ⟨rfl, rfl⟩ := preparation_result selected ready actual
  obtain ⟨_, budget, enabled, marking⟩ := prepare_realizes rows ready
  obtain ⟨remaining, charged, committed⟩ :=
    PetriApplication.apply_success provider
      { state := (PetriPreparation.withScratch source candidate).state, action := index }
      update next accepted budget
  obtain ⟨previous, same⟩ := Prod.mk.inj (Result.ok.inj (applied.symm.trans committed))
  have retiredEq := core.result.Result.Ok.inj previous
  subst returned
  refine ⟨?_, rfl, rfl, rfl, retiredEq, charged⟩
  change Step ⟨read layout (alloc.vec.Vec.deref source.state.marking), custody⟩
    (.protocol action) ⟨read layout candidate, custody⟩
  erw [marking]
  exact .protocol _ _ _ enabled

theorem retained_phase_refused
    (layout : Fin source.state.marking.val.length ≃ Place R) (action : Action R)
    (rows : RowsAgree (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      (alloc.vec.Vec.deref source.state.candidate) layout action)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (conserved : Conserved (read layout (alloc.vec.Vec.deref source.state.marking)))
    (retained : 1 ≤ read layout (alloc.vec.Vec.deref source.state.marking) .retained)
    (active : net.pre .cleaning action = 1) :
    execution.PetriExecution.prepare source index = ok (.Err .Disabled, fun _ => source) := by
  apply disabled_restores_source source index row layout action selected rows
  intro enabled
  exact retained_blocks_active (s := snapshot layout source .invocation)
    conserved retained active (.protocol _ _ _ enabled)

end Minerva.Verification.PetriCleanupCustody

/-- info: 'Minerva.Verification.PetriCleanupCustody.preparation_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupCustody.preparation_retains

/-- info: 'Minerva.Verification.PetriCleanupCustody.refusal_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupCustody.refusal_restores

/-- info: 'Minerva.Verification.PetriCleanupCustody.application_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupCustody.application_projects

/-- info: 'Minerva.Verification.PetriCleanupCustody.retained_phase_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupCustody.retained_phase_refused
