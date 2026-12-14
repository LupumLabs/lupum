import DependentPayload.ContinuationFormation

/-! Actual selected fibres, chronological refusals, and committed work. -/

namespace DependentPayload.Continuation.Examples

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State

theorem zero_fibre : run .Zero 1#usize 0#usize 2#usize =
    ok (.Ok ⟨⟨.Zero, Collection.vector .Zero⟩, .Zero, .Zero true⟩, 0#usize) := by
  rw [run_exact]
  rfl

theorem last_fibre : run .Two 5#usize 4#usize 8#usize =
    ok (.Ok ⟨⟨.Two, Collection.vector .Two⟩, .Two .Two, .Two .Three⟩, 2#usize) := by
  rw [run_exact]
  rfl

theorem actual_dependent_value :
    (formed last_fibre).value = (⟨3, by decide⟩ : Fin 4) := by
  rfl

theorem tail_refusal_keeps_selection : run .Two 5#usize 4#usize 5#usize =
    ok (.Err (.Tail ⟨.Two, Collection.vector .Two⟩ (.Two .Two)), 0#usize) := by
  rw [run_exact]
  rfl

theorem selection_refusal_keeps_collection : run .One 5#usize 5#usize 7#usize =
    ok (.Err (.Selection ⟨.One, Collection.vector .One⟩ 5#usize), 2#usize) := by
  rw [run_exact]
  rfl

theorem capacity_precedes_selection : run .One 0#usize 5#usize 0#usize =
    ok (.Err (.Collection .Capacity), 0#usize) := by
  rw [run_exact]
  rfl

theorem collection_work_precedes_selection : run .One 5#usize 5#usize 4#usize =
    ok (.Err (.Collection .Work), 4#usize) := by
  rw [run_exact]
  rfl

def middle (a : Nat) (s : Nat) : Computation (Fin (a + 1)) (Fin (a + 2)) Nat :=
  ok (.Ok ⟨a, Nat.lt_succ_self _⟩, s + 1)

def refused (p : Σ a : Nat, Fin (a + 1)) (s : Nat) :
    Computation (Fin (p.2.val + 1)) (Fin (p.2.val + 2)) Nat :=
  ok (.Err ⟨p.2.val + 1, by omega⟩, s + 2)

theorem dependent_refusal_associates :
    Chronological.map Chronological.associateValue Chronological.associateError
      (Chronological.keep
        (Chronological.keep (E := Unit) (ok (.Ok 2, 4)) middle) refused) =
      Chronological.keep (E := Unit) (ok (.Ok 2, 4))
        (fun a s => Chronological.keep (middle a s) (fun b => refused ⟨a, b⟩)) :=
  Chronological.keep_assoc _ _ _

theorem dependent_refusal_keeps_prefix :
    Chronological.keep (E := Unit) (ok (.Ok 2, 4))
        (fun a s => Chronological.keep (middle a s) (fun b => refused ⟨a, b⟩)) =
      ok (.Err (.inr ⟨2, .inr ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩⟩), 7) := rfl

theorem producer_refusal_skips_tail :
    Chronological.keep (A := Nat) (B := fun n => Fin (n + 1))
      (F := fun n => Fin (n + 2)) (ok (.Err (), 4)) (fun _ _ => div) =
      ok (.Err (.inl ()), 4) := rfl

theorem outer_failure_has_no_returned_prefix :
    Chronological.keep (E := Unit) (ok (.Ok 2, 4))
      (fun a _ => (fail .undef : Computation (Fin (a + 1)) (Fin (a + 2)) Nat)) =
      fail .undef := rfl

theorem modeled_divergence_has_no_returned_prefix :
    Chronological.keep (E := Unit) (ok (.Ok 2, 4))
      (fun a _ => (div : Computation (Fin (a + 1)) (Fin (a + 2)) Nat)) = div := rfl

end DependentPayload.Continuation.Examples

/-- info: 'DependentPayload.Continuation.Examples.zero_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.zero_fibre

/-- info: 'DependentPayload.Continuation.Examples.last_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.last_fibre

/-- info: 'DependentPayload.Continuation.Examples.actual_dependent_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.actual_dependent_value

/-- info: 'DependentPayload.Continuation.Examples.tail_refusal_keeps_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.tail_refusal_keeps_selection

/-- info: 'DependentPayload.Continuation.Examples.selection_refusal_keeps_collection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.selection_refusal_keeps_collection

/-- info: 'DependentPayload.Continuation.Examples.capacity_precedes_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.capacity_precedes_selection

/-- info: 'DependentPayload.Continuation.Examples.collection_work_precedes_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.collection_work_precedes_selection

/-- info: 'DependentPayload.Continuation.Examples.middle' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.middle

/-- info: 'DependentPayload.Continuation.Examples.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.refused

/-- info: 'DependentPayload.Continuation.Examples.dependent_refusal_associates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.dependent_refusal_associates

/-- info: 'DependentPayload.Continuation.Examples.dependent_refusal_keeps_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.dependent_refusal_keeps_prefix

/-- info: 'DependentPayload.Continuation.Examples.producer_refusal_skips_tail' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.producer_refusal_skips_tail

/-- info: 'DependentPayload.Continuation.Examples.outer_failure_has_no_returned_prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.outer_failure_has_no_returned_prefix

/-- info: 'DependentPayload.Continuation.Examples.modeled_divergence_has_no_returned_prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Examples.modeled_divergence_has_no_returned_prefix
