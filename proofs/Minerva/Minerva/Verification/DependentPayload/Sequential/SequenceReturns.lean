import DependentPayload.Sequential.Execution

/-! Actual sequence returns retain the first call's history and allowance at the second call. -/

namespace Minerva.Verification.DependentPayload.Sequential.SequenceReturns

open Aeneas Aeneas.Std Result dependent_sequential
open MinervaExtract.ResultModel.State

/-- Success identifies both actual calls, including the intermediate history and allowance. -/
theorem sequence_success_iff (p q : Source) (h : History) (head : Bool)
    (captures : Slice Bool) (before : Usize) (out : History) (after : Usize) :
    execute (.Sequence p q) h head captures before = ok (.Ok out, after) ↔
      ∃ middle afterFirst,
        execute p h head captures before = ok (.Ok middle, afterFirst) ∧
          execute q middle head captures afterFirst = ok (.Ok out, after) := by
  rw [_root_.DependentPayload.Sequential.execute_sequence]
  exact chain_success _ _ _ _

/-- Normal refusal belongs to the first call or to the second call at its actual input. -/
theorem sequence_refusal_iff (p q : Source) (h : History) (head : Bool)
    (captures : Slice Bool) (before : Usize) (error : ExecutionError) (after : Usize) :
    execute (.Sequence p q) h head captures before = ok (.Err error, after) ↔
      execute p h head captures before = ok (.Err error, after) ∨
        ∃ middle afterFirst,
          execute p h head captures before = ok (.Ok middle, afterFirst) ∧
            execute q middle head captures afterFirst = ok (.Err error, after) := by
  rw [_root_.DependentPayload.Sequential.execute_sequence]
  cases execute p h head captures before with
  | fail _ => simp [chain_fail]
  | div => simp [chain_div]
  | ok pair =>
    rcases pair with ⟨result, afterFirst⟩
    cases result with
    | Err _ => simp [chain_refusal]
    | Ok middle => simp [chain_return]

/-- Outer failure carries no returned state; a later failure still identifies its actual first return. -/
theorem sequence_failed_iff (p q : Source) (h : History) (head : Bool)
    (captures : Slice Bool) (before : Usize) (error : Aeneas.Std.Error) :
    execute (.Sequence p q) h head captures before = fail error ↔
      execute p h head captures before = fail error ∨
        ∃ middle afterFirst,
          execute p h head captures before = ok (.Ok middle, afterFirst) ∧
            execute q middle head captures afterFirst = fail error := by
  rw [_root_.DependentPayload.Sequential.execute_sequence]
  cases execute p h head captures before with
  | fail _ => simp [chain_fail]
  | div => simp [chain_div]
  | ok pair =>
    rcases pair with ⟨result, afterFirst⟩
    cases result with
    | Err _ => simp [chain_refusal]
    | Ok middle => simp [chain_return]

/-- Model nonreturn belongs to either call and produces no returned final history or allowance. -/
theorem sequence_diverged_iff (p q : Source) (h : History) (head : Bool)
    (captures : Slice Bool) (before : Usize) :
    execute (.Sequence p q) h head captures before = div ↔
      execute p h head captures before = div ∨
        ∃ middle afterFirst,
          execute p h head captures before = ok (.Ok middle, afterFirst) ∧
            execute q middle head captures afterFirst = div := by
  rw [_root_.DependentPayload.Sequential.execute_sequence]
  cases execute p h head captures before with
  | fail _ => simp [chain_fail]
  | div => simp [chain_div]
  | ok pair =>
    rcases pair with ⟨result, afterFirst⟩
    cases result with
    | Err _ => simp [chain_refusal]
    | Ok middle => simp [chain_return]

/-- The actual guard return chooses one source without changing the supplied history or allowance. -/
theorem branch_execution (guard : dispatcher.core.Term) (p q : Source) (h : History)
    (head : Bool) (captures : Slice Bool) (before : Usize) (decision : Bool)
    (evaluated : dispatcher.core.evaluate guard head captures = ok decision) :
    execute (.Branch guard p q) h head captures before =
      if decision then execute p h head captures before else execute q h head captures before := by
  rw [execute, evaluated]
  rfl

/-- info: 'Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_success_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_refusal_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_failed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_failed_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_diverged_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.SequenceReturns.sequence_diverged_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.SequenceReturns.branch_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.SequenceReturns.branch_execution

end Minerva.Verification.DependentPayload.Sequential.SequenceReturns
