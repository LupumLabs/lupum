import ExactHistory.CompleteSequencing
import ExactHistory.SequencingExamples

namespace ExactHistory.CompleteSequencing.Examples

open Aeneas Aeneas.Std Result exact_history physical replay completion
open MinervaExtract.ResultModel.Dependent

private abbrev tables := Physical.Examples.tables
private abbrev word := Replay.Examples.forward

theorem exact_budget : raw tables word 14#usize =
    ok (.Ok (⟨tables⟩, ⟨⟨word⟩⟩, 0#usize)) := by
  rw [raw, Sequencing.Examples.exact_budget]
  rfl

theorem one_less_refused :
    ¬∃ out, checkWithExecution tables word 13#usize = ok (.Ok out) := by
  rw [checkWithExecution_accepts_iff]
  have cost : Physical.work tables + Replay.work tables word.val = 14 := by decide
  rw [cost]
  change ¬(_ ∧ _ ∧ 14 ≤ 13 ∧ _)
  omega

def emptyWord : Slice Std.Usize := ⟨[], by simp⟩

theorem incomplete_refused (budget : Std.Usize) :
    ¬∃ out, checkWithExecution tables emptyWord budget = ok (.Ok out) := by
  rw [checkWithExecution_accepts_iff]
  change ¬(_ ∧ _ ∧ _ ∧ 0 = 2)
  simp

theorem execution_at_exact_budget :
    ∃ out : ExecutionOutput tables word 14#usize,
      checkWithExecution tables word 14#usize = ok (.Ok out) ∧
      out.1.val = (⟨tables⟩, ⟨⟨word⟩⟩, 0#usize) ∧ out.2.run.word.length = 2 := by
  have ready := (raw_accepts_iff tables word 14#usize).mp ⟨_, exact_budget⟩
  obtain ⟨out, h⟩ := (checkWithExecution_accepts_iff tables word 14#usize).mpr ready
  have erased := checkWithExecution_raw tables word 14#usize
  rw [h, exact_budget] at erased
  have same := core.result.Result.Ok.inj (Result.ok.inj erased)
  have encoded := congrArg List.length out.2.encoded
  simp only [Replay.encode, List.length_map] at encoded
  have length : out.2.run.word.length = word.val.length :=
    encoded.trans (congrArg (fun w : Slice Std.Usize => w.val.length) out.1.property.1.2.2.1)
  exact ⟨out, h, same, length⟩

theorem generated_completion_requires_replay_evidence :
    CompletedReplay.check ⟨tables⟩ ⟨Replay.Examples.repeated⟩ =
        ok (.Ok ⟨⟨Replay.Examples.repeated⟩⟩) ∧
      ¬Replay.Legal tables Replay.Examples.repeated.val := by
  constructor
  · rw [Completion.check]
    rfl
  · intro legal
    have step := legal 1 (by decide)
    exact step.2.1 (by simp [Replay.Examples.repeated])

-- The same tables do not make two accepted returns interchangeable.
example (_out : {out // Accepted tables word 14#usize out})
    (_other : {out // Accepted tables Replay.Examples.backward 14#usize out})
    (_evidence : ExecutionEvidence _out) : True := by
  fail_if_success
    have wrong : ExecutionEvidence _other := _evidence
  fail_if_success
    have wrong : {out // Accepted tables word 13#usize out} := _out
  trivial

end ExactHistory.CompleteSequencing.Examples

/-- info: 'ExactHistory.CompleteSequencing.Examples.exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.Examples.exact_budget

/-- info: 'ExactHistory.CompleteSequencing.Examples.one_less_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.Examples.one_less_refused

/-- info: 'ExactHistory.CompleteSequencing.Examples.incomplete_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.Examples.incomplete_refused

/-- info: 'ExactHistory.CompleteSequencing.Examples.execution_at_exact_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.Examples.execution_at_exact_budget

/-- info: 'ExactHistory.CompleteSequencing.Examples.generated_completion_requires_replay_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.Examples.generated_completion_requires_replay_evidence
