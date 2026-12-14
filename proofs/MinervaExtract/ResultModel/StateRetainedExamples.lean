import ResultModel.StateRetained

/-! A witness-dependent payload and committed refusal state distinguish retained sequencing. -/

namespace MinervaExtract.ResultModel.State.RetainedExamples

open Aeneas Aeneas.Std Result

def tail (refuse : Bool) (witness before : Nat) : Computation (Fin (witness + 1)) Unit Nat :=
  ok ((if refuse then .Err () else .Ok ⟨witness, Nat.lt_succ_self _⟩), before + witness + 1)

theorem dependent_return (witness before : Nat) :
    retain (E := Unit) (ok (.Ok witness, before)) (tail false) =
      ok (.Ok ⟨witness, .Ok ⟨witness, Nat.lt_succ_self _⟩⟩, before + witness + 1) := rfl

theorem refused_tail_retains_witness (witness before : Nat) :
    retain (E := Unit) (ok (.Ok witness, before)) (tail true) =
      ok (.Ok ⟨witness, .Err ()⟩, before + witness + 1) := rfl

theorem refusal_erasure_preserves_writes (witness before : Nat) :
    forget (retain (E := Unit) (ok (.Ok witness, before)) (tail true)) =
      ok (.Err (), before + witness + 1) := rfl

theorem refusal_does_not_restore_input_state (witness before : Nat) :
    forget (retain (E := Unit) (ok (.Ok witness, before)) (tail true)) ≠
      ok (.Err (), before) := by
  rw [refusal_erasure_preserves_writes]
  intro same
  have := congrArg Prod.snd (Result.ok.inj same)
  omega

theorem producer_refusal_skips_diverging_tail (before : Nat) :
    retain (A := Nat) (B := fun n => Fin (n + 1)) (F := Unit)
      (ok (.Err (), before)) (fun _ _ => div) = ok (.Err (), before) := rfl

theorem reindex_changes_the_payload_family (refuse : Bool) (before : Nat) :
    retain (E := Unit) (B := fun b => Fin ((if b then 2 else 0) + 1))
        (ok (.Ok true, before)) (fun b => tail refuse (if b then 2 else 0)) =
      ok (.Ok ⟨true, if refuse then .Err () else .Ok ⟨2, by decide⟩⟩, before + 2 + 1) := by
  cases refuse <;> rfl

end MinervaExtract.ResultModel.State.RetainedExamples

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.tail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.tail

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.dependent_return' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.dependent_return

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.refused_tail_retains_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.refused_tail_retains_witness

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.refusal_erasure_preserves_writes' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.refusal_erasure_preserves_writes

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.refusal_does_not_restore_input_state' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.refusal_does_not_restore_input_state

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.producer_refusal_skips_diverging_tail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.producer_refusal_skips_diverging_tail

/-- info: 'MinervaExtract.ResultModel.State.RetainedExamples.reindex_changes_the_payload_family' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.RetainedExamples.reindex_changes_the_payload_family
