import DependentPayload.Native

namespace DependentPayload.Examples

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

private def world (present : Bool) : Slice Bool := ⟨[present], by scalar_tac⟩
private def empty : Region := ⟨⟨[], by simp⟩⟩
private def top : Region := ⟨⟨[⟨⟨[], by simp⟩⟩], by scalar_tac⟩⟩
private def named : Region := ⟨⟨[⟨⟨[0#usize], by scalar_tac⟩⟩], by scalar_tac⟩⟩
private def index : Index := ⟨named, top⟩
private def payload : Payload := ⟨top, ⟨[true, false, true], by scalar_tac⟩⟩

theorem root_return : dependent_payload.pack (world false) index payload 9#usize =
    ok (.Ok ⟨world false, index, payload, .UpperInput⟩, 3#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [observe, packModel, chargeModel, regionModel, clauseModel, next,
    finish, chooseSeal, world, index, payload, named, top]

theorem future_return : dependent_payload.pack (world true) index payload 6#usize =
    ok (.Ok ⟨world true, index, payload, .Lower⟩, 0#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [observe, packModel, chargeModel, regionModel, clauseModel, next,
    finish, chooseSeal, world, index, payload, named, top]

theorem insufficient_budget : dependent_payload.pack (world false) index payload 5#usize =
    ok (.Err .WorkBudget, 0#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [observe, packModel, chargeModel, regionModel, clauseModel, next,
    world, index, payload, named, top]

theorem semantic_refusal : dependent_payload.pack (world false) index
    { payload with input := empty } 12#usize = ok (.Err .NotAdmitted, 7#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [observe, packModel, chargeModel, regionModel, clauseModel, next,
    finish, chooseSeal, world, index, payload, named, top, empty]

private def hidden : Index :=
  ⟨top, ⟨⟨[⟨⟨[0#usize, 3#usize], by scalar_tac⟩⟩], by scalar_tac⟩⟩⟩

theorem hidden_name_refusal : dependent_payload.pack (world false) hidden
    ⟨empty, ⟨[], by simp⟩⟩ 10#usize = ok (.Err (.Name 3#usize), 5#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [observe, packModel, chargeModel, regionModel, clauseModel, next,
    world, hidden, top]

private def layout : Layout Nat 1 0 ∅ where
  names := ⟨Sum.elim Fin.val Fin.elim0, by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.eq_of_val_eq h)
      | inr b => exact Fin.elim0 b
    | inr a => exact Fin.elim0 a⟩
  outside _ := by simp

theorem root_native_payload :
    (returnedRecord root_return layout (𝟙 ∅) (by
      intro i; fin_cases i; rfl)).decode.bits = [true, false, true] := rfl

theorem future_native_payload :
    (returnedRecord future_return layout (homOfLE (Finset.empty_subset {0})) (by
      intro i; fin_cases i; rfl)).decode.bits = [true, false, true] := rfl

end DependentPayload.Examples

/-- info: 'DependentPayload.Examples.root_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.root_return

/-- info: 'DependentPayload.Examples.future_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.future_return

/-- info: 'DependentPayload.Examples.insufficient_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.insufficient_budget

/-- info: 'DependentPayload.Examples.semantic_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.semantic_refusal

/-- info: 'DependentPayload.Examples.hidden_name_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.hidden_name_refusal

/-- info: 'DependentPayload.Examples.root_native_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.root_native_payload

/-- info: 'DependentPayload.Examples.future_native_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Examples.future_native_payload
