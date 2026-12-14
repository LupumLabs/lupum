import Minerva.Verification.PetriAdmission
import Mathlib.Tactic.FinCases

/-! One prerequisite with concrete generated rows and nonzero scratch contents. -/

namespace Minerva.Verification.PetriAdmission.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriAdmission

private def row (a b c d e : Std.U64) : Slice Std.U64 :=
  ⟨[a, b, c, d, e], by simp; scalar_tac⟩

private def layout : Fin 5 ≃ Place Unit where
  toFun p := match p.val with
    | 0 => .pending ()
    | 1 => .ready ()
    | 2 => .undecided
    | 3 => .released
    | _ => .cancelled
  invFun
    | .pending _ => 0
    | .ready _ => 1
    | .undecided => 2
    | .released => 3
    | .cancelled => 4
  left_inv := by intro p; fin_cases p <;> rfl
  right_inv := by
    intro p
    cases p with
    | pending r | ready r => cases r; rfl
    | undecided | released | cancelled => rfl

private def pre := row 0#u64 1#u64 1#u64 0#u64 0#u64
private def post := row 0#u64 0#u64 0#u64 1#u64 0#u64
private def scratch := row 99#u64 99#u64 99#u64 99#u64 99#u64
private def ready := row 0#u64 1#u64 1#u64 0#u64 0#u64
private def cancelled := row 0#u64 1#u64 0#u64 0#u64 1#u64
private def pending := row 1#u64 0#u64 1#u64 0#u64 0#u64

private theorem rows (a b c d e : Std.U64) :
    RowsAgree (row a b c d e) pre post scratch layout .release := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> intro p <;> change Fin 5 at p <;> fin_cases p <;> rfl

private theorem ready_conserved : Conserved (read layout ready) :=
  ⟨rfl, fun r => by cases r; rfl⟩

theorem generated_release_candidate :
    ∃ candidate, firing.prepare ready pre post 1#u64 scratch = ok (.Ok (), candidate) ∧
      Conserved (read layout candidate) ∧ read layout candidate .released = 1 := by
  have enabled : Enabled net (read layout ready) .release :=
    (release_enabled_iff _).mpr ⟨by decide, fun r => by cases r; decide⟩
  have sourceRows : RowsAgree ready pre post scratch layout .release := rows _ _ _ _ _
  obtain ⟨candidate, returned, conserved⟩ :=
    prepare_exists (remaining := 1#u64) sourceRows ready_conserved enabled (by decide)
  obtain ⟨_, _, admitted, equation⟩ := prepare_realizes sourceRows returned
  refine ⟨candidate, returned, conserved, ?_⟩
  exact (congrFun equation .released).trans rfl

theorem generated_cancelled_release_refused :
    firing.prepare cancelled pre post 0#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply decided_prepare_disabled (rows _ _ _ _ _)
  · exact ⟨rfl, fun r => by cases r; rfl⟩
  · decide
  · exact Or.inl rfl

theorem generated_missing_acknowledgement_refused :
    firing.prepare pending pre post 1#u64 scratch = ok (.Err .Disabled, scratch) := by
  have sourceRows : RowsAgree pending pre post scratch layout .release := rows _ _ _ _ _
  apply prepare_disabled sourceRows
  intro enabled
  have missing := enabled (.ready ())
  exact Nat.not_succ_le_zero 0 missing

theorem generated_budget_refusal_preserves_scratch :
    firing.prepare ready pre post 0#u64 scratch = ok (.Err .Budget, scratch) := by
  apply prepare_budget (rows _ _ _ _ _)
  exact (release_enabled_iff _).mpr ⟨by decide, fun r => by cases r; decide⟩

end Minerva.Verification.PetriAdmission.Examples

/-- info: 'Minerva.Verification.PetriAdmission.Examples.generated_release_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.Examples.generated_release_candidate

/-- info: 'Minerva.Verification.PetriAdmission.Examples.generated_cancelled_release_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.Examples.generated_cancelled_release_refused

/-- info: 'Minerva.Verification.PetriAdmission.Examples.generated_missing_acknowledgement_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.Examples.generated_missing_acknowledgement_refused

/-- info: 'Minerva.Verification.PetriAdmission.Examples.generated_budget_refusal_preserves_scratch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.Examples.generated_budget_refusal_preserves_scratch
