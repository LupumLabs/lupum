import Minerva.Verification.PetriPreparation
import Minerva.Verification.PetriApplication

/-!
# Publication through the generated borrowing continuation

Successful application returns the retired local value and the updated firing.
Restoration must receive that returned firing. Ordinary provider refusal retains
the prepared scratch without committing marking, local state or budget. These
equations assume the extracted provider call; they do not roll back its external
effects or establish translation adequacy.
-/

namespace Minerva.Verification.PetriPublication

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri
open PetriPreparation

variable {X E F : Type}

def committed (state : execution.ExecutionState X) (next : X) (remaining : Std.U64) :
    execution.ExecutionState X :=
  { marking := state.candidate, candidate := state.marking, «local» := next, remaining }

theorem commit_firing (state : execution.ExecutionState X) (next : X)
    (budget : state.remaining ≠ 0#u64) :
    ∃ remaining, remaining.val + 1 = state.remaining.val ∧
      execution.ExecutionState.commit_firing state next =
        ok (state.«local», committed state next remaining) := by
  have positive : 1 ≤ state.remaining.val := by scalar_tac
  obtain ⟨remaining, decremented, amount⟩ := spec_imp_exists
    (U64.sub_spec (x := state.remaining) (y := 1#u64) (by simpa using positive))
  refine ⟨remaining, by scalar_tac, ?_⟩
  simp [execution.ExecutionState.commit_firing, core.mem.replace, core.mem.swap,
    decremented, committed]

variable (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
    (core.result.Result X E)) (update : F)

theorem preserve_success (copy : core.marker.Copy X) (firing : execution.PetriFiring X)
    (budget : firing.state.remaining ≠ 0#u64) :
    ∃ remaining, remaining.val + 1 = firing.state.remaining.val ∧
      execution.PetriFiring.preserve copy firing =
        ok (firing.state.«local»,
          { firing with state := committed firing.state firing.state.«local» remaining }) := by
  obtain ⟨remaining, amount, applied⟩ := commit_firing firing.state firing.state.«local» budget
  exact ⟨remaining, amount, by simp [execution.PetriFiring.preserve, applied]⟩

theorem prepare_apply_success (source : execution.PetriExecution X) (action : Std.Usize)
    (row : PetriTransition) (scratch : Slice Std.U64) (next : X)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (prepared : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), scratch))
    (budget : source.state.remaining ≠ 0#u64)
    (provided : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», action) = ok (.Ok next)) :
    ∃ ready back returned remaining,
      execution.PetriExecution.prepare source action = ok (.Ok ready, back) ∧
      execution.PetriFiring.apply provider ready update = ok (.Ok source.state.«local», returned) ∧
      back (.Ok returned) =
        { source with state := committed (withScratch source scratch).state next remaining } ∧
      remaining.val + 1 = source.state.remaining.val := by
  let ready : execution.PetriFiring X := { state := (withScratch source scratch).state, action }
  obtain ⟨remaining, amount, applied⟩ :=
    PetriApplication.apply_success provider ready update next provided budget
  exact ⟨ready, restore source scratch, _, remaining,
    prepare_ready source action row scratch selected prepared,
    by simpa only [ready, withScratch, committed] using applied, rfl, amount⟩

theorem prepare_apply_refused (source : execution.PetriExecution X) (action : Std.Usize)
    (row : PetriTransition) (scratch : Slice Std.U64) (error : E)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (prepared : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), scratch))
    (provided : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», action) = ok (.Err error)) :
    ∃ ready back,
      execution.PetriExecution.prepare source action = ok (.Ok ready, back) ∧
      execution.PetriFiring.apply provider ready update = ok (.Err error, ready) ∧
      back (.Ok ready) = withScratch source scratch := by
  let ready : execution.PetriFiring X := { state := (withScratch source scratch).state, action }
  exact ⟨ready, restore source scratch,
    prepare_ready source action row scratch selected prepared,
    PetriApplication.apply_refused provider ready update error provided, rfl⟩

end Minerva.Verification.PetriPublication

/-- info: 'Minerva.Verification.PetriPublication.commit_firing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPublication.commit_firing

/-- info: 'Minerva.Verification.PetriPublication.preserve_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPublication.preserve_success

/-- info: 'Minerva.Verification.PetriPublication.prepare_apply_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPublication.prepare_apply_success

/-- info: 'Minerva.Verification.PetriPublication.prepare_apply_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPublication.prepare_apply_refused
