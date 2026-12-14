import Kripke.Funs
import Minerva.Process.Lexical.Basic

/-! Exact equations for the production scope-parent predicate. The finite-table
adapter assumes each supplied entry passed that predicate; it does not certify
the enclosing Rust validation loop or name uniqueness checks. -/

namespace Minerva.Verification.PetriParentAdmission
open Aeneas Aeneas.Std Result
open minerva.metis.petri.expression

theorem parent_total (scope : Usize) (parent : Option Usize) :
    ∃ result, valid_parent scope parent = ok result := by
  cases parent <;> exact ⟨_, rfl⟩

theorem accepted_iff (scope : Usize) (parent : Option Usize) :
    valid_parent scope parent = ok true ↔
      match parent with
      | none => scope.val = 0
      | some ancestor => ancestor.val < scope.val := by
  cases parent <;> simp [valid_parent]
  scalar_tac

/-- The source refactor preserves the old root/nonroot branch predicate. -/
theorem original_predicate (scope : Usize) (parent : Option Usize) :
    valid_parent scope parent = ok (if scope.val = 0 then parent.isNone
      else parent.any (fun ancestor => decide (ancestor.val < scope.val))) := by
  cases parent <;> by_cases root : scope.val = 0 <;> simp [valid_parent, root]
  scalar_tac

theorem parent_precedes (scope ancestor : Usize)
    (accepted : valid_parent scope (some ancestor) = ok true) :
    ancestor.val < scope.val := (accepted_iff scope (some ancestor)).mp accepted

theorem parent_in_range (scope ancestor size : Usize)
    (accepted : valid_parent scope (some ancestor) = ok true)
    (inside : scope.val < size.val) : ancestor.val < size.val :=
  Nat.lt_trans (parent_precedes scope ancestor accepted) inside

theorem root_parentless (parent : Option Usize)
    (accepted : valid_parent 0#usize parent = ok true) : parent = none := by
  cases parent with
  | none => rfl
  | some ancestor =>
    have impossible := parent_precedes 0#usize ancestor accepted
    simp at impossible

/-- Convert admitted finite parent coordinates to the lexical forest. Encoding
must preserve coordinates; acceptance is supplied for each actual source call. -/
def checkedForest {size : ℕ} (parents : Fin size → Option (Fin size))
    (encode : Fin size → Usize) (coordinates : ∀ scope, (encode scope).val = scope.val)
    (accepted : ∀ scope, valid_parent (encode scope) ((parents scope).map encode) = ok true) :
    Process.Lexical.Forest size where
  parent := parents
  decreases := by
    intro scope ancestor edge
    have call := accepted scope
    rw [edge, Option.map_some] at call
    have before := parent_precedes (encode scope) (encode ancestor) call
    simpa only [coordinates] using before

end Minerva.Verification.PetriParentAdmission

/-- info: 'Minerva.Verification.PetriParentAdmission.parent_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.parent_total
/-- info: 'Minerva.Verification.PetriParentAdmission.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.accepted_iff
/-- info: 'Minerva.Verification.PetriParentAdmission.original_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.original_predicate
/-- info: 'Minerva.Verification.PetriParentAdmission.parent_precedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.parent_precedes
/-- info: 'Minerva.Verification.PetriParentAdmission.parent_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.parent_in_range
/-- info: 'Minerva.Verification.PetriParentAdmission.root_parentless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.root_parentless
/-- info: 'Minerva.Verification.PetriParentAdmission.checkedForest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriParentAdmission.checkedForest
