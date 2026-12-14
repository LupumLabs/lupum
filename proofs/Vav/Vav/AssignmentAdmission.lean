import Vav.Funs
import Vav.Checker.Traversal
import ResultModel.Dependent

/-! Extracted constructors retain input fields; realization supplies source provenance. -/

namespace Vav.AssignmentAdmission

open Aeneas Aeneas.Std Result Aeneas.Std.WP vav_core
open MinervaExtract.ResultModel

theorem lower_term_iff (expression : core.Expression) (scope : Usize)
    (lowered : term.Term) :
    lower_term expression scope = ok lowered ↔
      core.lower expression = ok lowered.body ∧ lowered.arity = scope := by
  unfold lower_term term.Term.lower
  cases core.lower expression <;> simp
  case ok body => cases lowered; simp [and_comm, eq_comm]

theorem check_encoding_eq (lowered : term.Term) (arity : Usize) (bytes : Slice U8) :
    check_encoding lowered arity bytes =
      Dependent.chain (check.validate lowered.body lowered.arity arity bytes)
        (fun _ => ok (.Ok ⟨lowered, bytes⟩)) := by
  unfold check_encoding term.Term.check_bytes encoding.check_bytes
  cases result : check.validate lowered.body lowered.arity arity bytes with
  | ok inner => cases inner <;> rfl
  | fail | div => rfl

theorem check_encoding_erases (lowered : term.Term) (arity : Usize) (bytes : Slice U8) :
    Dependent.chain (check_encoding lowered arity bytes) (fun _ => ok (.Ok ())) =
      check.validate lowered.body lowered.arity arity bytes := by
  rw [check_encoding_eq, Dependent.chain_assoc]
  cases check.validate lowered.body lowered.arity arity bytes with
  | ok inner => cases inner <;> rfl
  | fail | div => rfl

theorem check_encoding_iff (lowered : term.Term) (arity : Usize) (bytes : Slice U8)
    (condition : encoding.CheckedBytes) :
    check_encoding lowered arity bytes = ok (.Ok condition) ↔
      check.validate lowered.body lowered.arity arity bytes = ok (.Ok ()) ∧
        condition = ⟨lowered, bytes⟩ := by
  rw [check_encoding_eq]
  cases result : check.validate lowered.body lowered.arity arity bytes with
  | ok inner => cases inner <;> simp [Dependent.chain, eq_comm]
  | fail | div => simp [Dependent.chain]

theorem check_encoding_total (lowered : term.Term) (arity : Usize) (bytes : Slice U8) :
    ∃ result, check_encoding lowered arity bytes = ok result := by
  obtain ⟨result, returned⟩ := Checker.validate_total lowered.body lowered.arity arity bytes
  rw [check_encoding_eq, returned]
  cases result <;> exact ⟨_, rfl⟩

theorem admit_return (condition : encoding.CheckedBytes) (lengths : assignment.Lengths)
    (scope : 1 ≤ condition.term.arity.val ∧ condition.term.arity.val ≤ 8) :
    ∃ declaration, admit_assignment condition lengths = ok (.Ok declaration) ∧
      declaration.condition = condition ∧ declaration.lengths = lengths ∧
      declaration.«parameters».val + 1 = condition.term.arity.val ∧
      declaration.«parameters».val < 8 := by
  have nonzero : condition.term.arity ≠ 0#usize := by scalar_tac
  obtain ⟨parameters, subtracted, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := condition.term.arity) (y := 1#usize) (by scalar_tac))
  refine ⟨⟨condition, parameters, lengths⟩, ?_, rfl, rfl, ?_, ?_⟩
  · simp [admit_assignment, assignment.Declaration.new, encoding.CheckedBytes.impl.term,
      term.Term.impl.arity, nonzero, subtracted, scope.2]
  · scalar_tac
  · scalar_tac

theorem admit_refusal_iff (condition : encoding.CheckedBytes) (lengths : assignment.Lengths) :
    admit_assignment condition lengths = ok (.Err assignment.Error.WitnessArity) ↔
      condition.term.arity.val = 0 ∨ 8 < condition.term.arity.val := by
  by_cases scope : 1 ≤ condition.term.arity.val ∧ condition.term.arity.val ≤ 8
  · obtain ⟨declaration, returned, _⟩ := admit_return condition lengths scope
    rw [returned]
    simp only [Result.ok.injEq, reduceCtorEq, false_iff]
    omega
  · have outside : condition.term.arity = 0#usize ∨ condition.term.arity > 8#usize := by
      scalar_tac
    rcases outside with zero | large <;>
      simp_all [admit_assignment, assignment.Declaration.new, encoding.CheckedBytes.impl.term,
        term.Term.impl.arity]

theorem admit_total (condition : encoding.CheckedBytes) (lengths : assignment.Lengths) :
    ∃ result, admit_assignment condition lengths = ok result := by
  by_cases scope : 1 ≤ condition.term.arity.val ∧ condition.term.arity.val ≤ 8
  · obtain ⟨declaration, returned, _⟩ := admit_return condition lengths scope
    exact ⟨_, returned⟩
  · exact ⟨_, (admit_refusal_iff condition lengths).mpr (by omega)⟩

theorem admit_sound (condition : encoding.CheckedBytes) (lengths : assignment.Lengths)
    (declaration : assignment.Declaration)
    (accepted : admit_assignment condition lengths = ok (.Ok declaration)) :
    declaration.condition = condition ∧ declaration.lengths = lengths ∧
      declaration.«parameters».val + 1 = condition.term.arity.val ∧
      declaration.«parameters».val < 8 := by
  have scope : 1 ≤ condition.term.arity.val ∧ condition.term.arity.val ≤ 8 := by
    by_contra outside
    have refused := (admit_refusal_iff condition lengths).mpr (by omega :
      condition.term.arity.val = 0 ∨ 8 < condition.term.arity.val)
    rw [accepted] at refused
    cases refused
  obtain ⟨actual, returned, facts⟩ := admit_return condition lengths scope
  rw [accepted] at returned
  cases returned
  exact facts

theorem admit_iff (condition : encoding.CheckedBytes) (lengths : assignment.Lengths)
    (declaration : assignment.Declaration) :
    admit_assignment condition lengths = ok (.Ok declaration) ↔
      declaration.condition = condition ∧ declaration.lengths = lengths ∧
        declaration.«parameters».val + 1 = condition.term.arity.val ∧
        declaration.«parameters».val < 8 := by
  constructor
  · exact admit_sound condition lengths declaration
  · intro facts
    obtain ⟨actual, returned, retained, lengthsRetained, count, _⟩ :=
      admit_return condition lengths (by omega)
    have sameCount : actual.«parameters» = declaration.«parameters» :=
      UScalar.eq_of_val_eq (by omega)
    have same : actual = declaration := by
      cases actual
      cases declaration
      simp_all
    simpa only [same] using returned

theorem accessors (declaration : assignment.Declaration) :
    condition_assignment declaration = ok declaration.condition ∧
      bytes_encoding declaration.condition = ok declaration.condition.bytes ∧
      parameters_assignment declaration = ok declaration.«parameters» ∧
      lengths_assignment declaration = ok declaration.lengths := ⟨rfl, rfl, rfl, rfl⟩

end Vav.AssignmentAdmission

/-- info: 'Vav.AssignmentAdmission.lower_term_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.lower_term_iff

/-- info: 'Vav.AssignmentAdmission.check_encoding_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.check_encoding_eq

/-- info: 'Vav.AssignmentAdmission.check_encoding_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.check_encoding_erases

/-- info: 'Vav.AssignmentAdmission.check_encoding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.check_encoding_iff

/-- info: 'Vav.AssignmentAdmission.check_encoding_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.check_encoding_total

/-- info: 'Vav.AssignmentAdmission.admit_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.admit_return

/-- info: 'Vav.AssignmentAdmission.admit_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.admit_refusal_iff

/-- info: 'Vav.AssignmentAdmission.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.admit_total

/-- info: 'Vav.AssignmentAdmission.admit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.admit_sound

/-- info: 'Vav.AssignmentAdmission.admit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.admit_iff

/-- info: 'Vav.AssignmentAdmission.accessors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.AssignmentAdmission.accessors
