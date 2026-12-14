import DependentPayload.Continuation

/-! Formation follows the actual successful prefix, including refused continuations. -/

namespace DependentPayload.Continuation

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State

def Checked (input : Input) (index : Usize) (result : Completion) : Prop :=
  Collection.Checked input result.collected ∧
  result.collected.values.val[index.val]? = some result.selected ∧
  decode result.advanced = successor (Collection.decode result.selected)

def OutcomeChecked (input : Input) (index : Usize) :
    core.result.Result Completion dependent_payload.continuation.Error → Prop
  | .Ok result => Checked input index result
  | .Err (.Collection _) => True
  | .Err (.Selection collected actual) =>
    Collection.Checked input collected ∧ actual = index ∧ collected.values.val[index.val]? = none
  | .Err (.Tail collected p) =>
    Collection.Checked input collected ∧ collected.values.val[index.val]? = some p

theorem returned_checked {input : Input} {capacity index remaining after : Usize}
    {result : core.result.Result Completion dependent_payload.continuation.Error}
    (returned : run input capacity index remaining = ok (result, after)) :
    OutcomeChecked input index result := by
  rw [run_exact] at returned
  cases first : Collection.model input capacity remaining with
  | mk collected middle =>
    simp only [model, first] at returned
    cases collected with
    | Err e => cases returned; trivial
    | Ok collected =>
      have formed : Collection.Checked input collected :=
        Collection.formed ((Collection.collect_exact input capacity remaining).trans (congrArg ok first))
      cases selected : collected.values.val[index.val]? with
      | none =>
        simp only [selected] at returned
        cases returned
        exact ⟨formed, rfl, selected⟩
      | some p =>
        simp only [selected] at returned
        by_cases zero : middle.val = 0
        · simp only [advanceModel, zero, ↓reduceIte] at returned
          cases returned
          exact ⟨formed, selected⟩
        · simp only [advanceModel, zero, ↓reduceIte] at returned
          cases returned
          exact ⟨formed, selected, next_dependent p⟩

theorem formed {input : Input} {capacity index remaining after : Usize} {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after)) :
    Checked input index result := returned_checked returned

/-- The dependent value is reconstructed from the actual generated completion. -/
def Checked.value {input : Input} {index : Usize} {result : Completion}
    (checked : Checked input index result) : Fin ((Collection.decode result.selected).1.val + 2) := by
  have same : (decode result.advanced).1 = (Collection.decode result.selected).1 :=
    congrArg Sigma.fst checked.2.2
  exact same ▸ (decode result.advanced).2

theorem success_work {input : Input} {capacity index remaining after : Usize} {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after)) :
    (Collection.required input).val < remaining.val ∧
      after.val = remaining.val - (Collection.required input).val - 1 := by
  rw [run_exact] at returned
  cases first : Collection.model input capacity remaining with
  | mk collected middle =>
    simp only [model, first] at returned
    cases collected with
    | Err _ => cases returned
    | Ok collected =>
      have success := (Collection.collect_success input capacity remaining middle collected).mp
        ((Collection.collect_exact input capacity remaining).trans (congrArg ok first))
      cases selected : collected.values.val[index.val]? with
      | none => simp [selected] at returned
      | some p =>
        simp only [selected] at returned
        by_cases zero : middle.val = 0
        · simp [advanceModel, zero, ↓reduceIte] at returned
        · simp only [advanceModel, zero, ↓reduceIte] at returned
          cases returned
          obtain ⟨_, enough, _, cost⟩ := success
          constructor
          · omega
          · change middle.val - 1 = remaining.val - (Collection.required input).val - 1
            omega

/-- Sufficient resources and an in-range index guarantee a checked completion. -/
theorem complete (input : Input) (capacity index remaining : Usize)
    (space : (Collection.required input).val ≤ capacity.val)
    (work : (Collection.required input).val < remaining.val)
    (slot : index.val < (Collection.rows input).length) :
    ∃ result after, run input capacity index remaining = ok (.Ok result, after) ∧
      Checked input index result ∧
      after.val = remaining.val - (Collection.required input).val - 1 := by
  obtain ⟨collected, middle, first, checked, _, cost⟩ :=
    Collection.complete input capacity remaining space (Nat.le_of_lt work)
  have inBounds : index.val < collected.values.val.length := by
    rw [checked.2]
    exact slot
  let p := collected.values.val[index.val]'inBounds
  have selected : collected.values.val[index.val]? = some p := List.getElem?_eq_getElem inBounds
  have nonzero : middle.val ≠ 0 := by omega
  have firstModel : Collection.model input capacity remaining = (.Ok collected, middle) :=
    Result.ok.inj ((Collection.collect_exact input capacity remaining).symm.trans first)
  let after : Usize := ⟨middle.val - 1, by have := middle.hmax; omega⟩
  refine ⟨⟨collected, p, next p⟩, after, ?_, ⟨checked, selected, next_dependent p⟩, ?_⟩
  · rw [run_exact]
    simp [model, firstModel, selected, advanceModel, nonzero, after]
  · change middle.val - 1 = remaining.val - (Collection.required input).val - 1
    omega

end DependentPayload.Continuation

/-- info: 'DependentPayload.Continuation.Checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Checked

/-- info: 'DependentPayload.Continuation.OutcomeChecked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.OutcomeChecked

/-- info: 'DependentPayload.Continuation.returned_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.returned_checked

/-- info: 'DependentPayload.Continuation.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.formed

/-- info: 'DependentPayload.Continuation.Checked.value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Checked.value

/-- info: 'DependentPayload.Continuation.success_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.success_work

/-- info: 'DependentPayload.Continuation.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.complete
