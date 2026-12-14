import DependentPayload.Evaluation

namespace DependentPayload

open Aeneas Aeneas.Std dependent_payload

private theorem next_bound {A B : Type} {out : Outcome A} {budget : ℕ} {k : A → ℕ → Outcome B}
    (first : out.2 ≤ budget) (tail : ∀ value remaining, (k value remaining).2 ≤ remaining) :
    (next out k).2 ≤ budget := by
  rcases out with ⟨result, remaining⟩
  cases result with
  | Err _ => exact first
  | Ok value => exact (tail value remaining).trans first

private theorem charge_bound (budget : ℕ) : (chargeModel budget).2 ≤ budget := by
  unfold chargeModel
  split <;> simp

theorem clause_bound (world : List Bool) (atoms : List Usize) (budget : ℕ) (enabled : Bool) :
    (clauseModel world atoms budget enabled).2 ≤ budget := by
  induction atoms generalizing budget enabled with
  | nil => exact Nat.le_refl _
  | cons atom rest ih =>
    simp only [clauseModel]
    split
    · exact Nat.le_refl _
    · split
      · exact (ih _ _).trans (Nat.sub_le _ _)
      · exact Nat.sub_le _ _

theorem region_bound (world : List Bool) (clauses : List Clause) (budget : ℕ) (enabled : Bool) :
    (regionModel world clauses budget enabled).2 ≤ budget := by
  induction clauses generalizing budget enabled with
  | nil => exact Nat.le_refl _
  | cons clause rest ih =>
    simp only [regionModel]
    split
    · exact Nat.le_refl _
    · exact next_bound ((clause_bound _ _ _ _).trans (Nat.sub_le _ _)) (fun _ _ => ih _ _)

theorem pack_bound (world : Slice Bool) (index : Index) (payload : Payload) (budget : ℕ) :
    (packModel world index payload budget).2 ≤ budget := by
  unfold packModel
  apply next_bound (charge_bound _); intro _ _
  apply next_bound (region_bound _ _ _ _); intro _ _
  apply next_bound (region_bound _ _ _ _); intro _ _
  apply next_bound (region_bound _ _ _ _); intro _ _
  apply next_bound (charge_bound _); intro _ _
  unfold finish
  split <;> exact Nat.le_refl _

theorem returned_bound {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {out : core.result.Result Record PackError × Usize}
    (returned : dependent_payload.pack world index payload budget = Result.ok out) : out.2.val ≤ budget.val := by
  have model := (pack_outcome_iff _ _ _ _ _).mp returned
  have bound := pack_bound world index payload budget.val
  rw [← model] at bound
  exact bound

end DependentPayload

/-- info: 'DependentPayload.clause_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.clause_bound

/-- info: 'DependentPayload.region_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.region_bound

/-- info: 'DependentPayload.pack_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.pack_bound

/-- info: 'DependentPayload.returned_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returned_bound
