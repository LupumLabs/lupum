import Kripke.Funs

/-!
# The returned Petri preparation continuation

These equations use the generated Rust types, including the backward function
that restores the borrowed execution. The firing equation is an explicit premise:
this module does not repeat the arithmetic kernel proof or establish translation
adequacy. The checked-lowering probe also compiles this unchanged file against a
fresh, isolated extraction of the production `PetriExecution::prepare` root.
-/

namespace Minerva.Verification.PetriPreparation

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri

theorem transition_inside (net : PetriNet) (action : Std.Usize)
    (inside : action.val < net.transitions.val.length) :
    PetriNet.transition net action = ok (.Ok net.transitions.val[action.val]) := by
  obtain ⟨_, indexed, rfl⟩ := spec_imp_exists
    (Slice.index_usize_spec net.transitions action inside)
  have allowed : ¬action >= Slice.len net.transitions := by simpa using inside
  simp [PetriNet.transition, allowed, indexed]

theorem transition_outside (net : PetriNet) (action : Std.Usize)
    (outside : net.transitions.val.length ≤ action.val) :
    PetriNet.transition net action = ok (.Err .Action) := by
  have refused : action >= Slice.len net.transitions := by simpa using outside
  simp [PetriNet.transition, refused]

theorem prepare_outside {X : Type} (source : execution.PetriExecution X)
    (action : Std.Usize) (outside : source.net.transitions.val.length ≤ action.val) :
    execution.PetriExecution.prepare source action =
      ok (.Err .Action, fun _ => source) := by
  simp [execution.PetriExecution.prepare, transition_outside source.net action outside]

/-- The exact returned scratch vector; all other execution fields are retained. -/
def withScratch {X : Type} (source : execution.PetriExecution X)
    (scratch : Slice Std.U64) : execution.PetriExecution X :=
  { source with state := { source.state with candidate := ⟨scratch.val, scratch.property⟩ } }

theorem prepare_refused {X : Type} (source : execution.PetriExecution X)
    (action : Std.Usize) (row : PetriTransition) (scratch : Slice Std.U64)
    (error : execution.PetriSelectionError)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (prepared : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Err error, scratch)) :
    execution.PetriExecution.prepare source action =
      ok (.Err error, fun _ => withScratch source scratch) := by
  unfold execution.PetriExecution.prepare
  simp only [selected, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  erw [prepared]
  rfl

/-- The callback uses the returned firing's state when that firing is resumed. -/
def restore {X : Type} (source : execution.PetriExecution X) (scratch : Slice Std.U64)
    (returned : core.result.Result (execution.PetriFiring X) execution.PetriSelectionError) :
    execution.PetriExecution X :=
  { source with state := match returned with
    | .Ok (.mk state _) => state
    | .Err _ => (withScratch source scratch).state }

theorem prepare_ready {X : Type} (source : execution.PetriExecution X)
    (action : Std.Usize) (row : PetriTransition) (scratch : Slice Std.U64)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (prepared : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), scratch)) :
    execution.PetriExecution.prepare source action =
      ok (.Ok { state := (withScratch source scratch).state, action },
        restore source scratch) := by
  unfold execution.PetriExecution.prepare
  simp only [selected, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  erw [prepared]
  simp only [bind_tc_ok, uncurry_apply_pair]
  congr 1
  apply Prod.ext
  · rfl
  · funext returned
    cases returned with
    | Ok value => cases value; rfl
    | Err error => rfl

theorem restore_returned {X : Type} (source : execution.PetriExecution X)
    (scratch : Slice Std.U64) (returned : execution.PetriFiring X) :
    restore source scratch (.Ok returned) = { source with state := returned.state } := rfl

theorem restore_unchanged {X : Type} (source : execution.PetriExecution X)
    (scratch : Slice Std.U64) (action : Std.Usize) :
    restore source scratch (.Ok { state := (withScratch source scratch).state, action }) =
      withScratch source scratch := rfl

end Minerva.Verification.PetriPreparation

/-- info: 'Minerva.Verification.PetriPreparation.transition_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.transition_inside

/-- info: 'Minerva.Verification.PetriPreparation.transition_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.transition_outside

/-- info: 'Minerva.Verification.PetriPreparation.prepare_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.prepare_outside

/-- info: 'Minerva.Verification.PetriPreparation.prepare_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.prepare_refused

/-- info: 'Minerva.Verification.PetriPreparation.prepare_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.prepare_ready

/-- info: 'Minerva.Verification.PetriPreparation.restore_returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.restore_returned

/-- info: 'Minerva.Verification.PetriPreparation.restore_unchanged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparation.restore_unchanged
