import ExactHistory.Sequencing
import ExactHistory.ReplayExamples
import ResultModel.DependentExamples

namespace ExactHistory.Sequencing.Examples

open Aeneas Aeneas.Std Result exact_history physical

private abbrev tables := Physical.Examples.tables
private abbrev word := Replay.Examples.forward

private theorem ready : Physical.Valid tables ∧ Replay.Legal tables word.val ∧
    Physical.work tables + Replay.work tables word.val = 14 := by
  have accepted := (Replay.check_iff (⟨tables⟩ : physical.Configuration)
    Physical.Examples.valid word 7#usize).mp ⟨_, _, Replay.Examples.both_orders.1⟩
  exact ⟨Physical.Examples.valid, accepted.1, by decide⟩

theorem exact_budget : raw tables word 14#usize =
    ok (.Ok (⟨tables⟩, ⟨word⟩, 0#usize)) := by
  obtain ⟨out, h⟩ := (raw_accepts_iff tables word 14#usize).mpr
    ⟨ready.1, ready.2.1, by rw [ready.2.2]; rfl⟩
  obtain ⟨same, _, same_word, _, cost⟩ := raw_sound tables word 14#usize out h
  have conf : out.1 = ⟨tables⟩ := congrArg physical.Configuration.mk same
  have checked : out.2.1 = ⟨word⟩ := congrArg replay.CheckedReplay.mk same_word
  rw [same, ready.2.2] at cost
  change 14 + out.2.2.val = 14 at cost
  have rest : out.2.2 = 0#usize := UScalar.eq_of_val_eq (by change out.2.2.val = 0; omega)
  simpa only [show out = (⟨tables⟩, ⟨word⟩, 0#usize) from Prod.ext conf (Prod.ext checked rest)] using h

theorem one_less_refused : ¬∃ out, check tables word 13#usize = ok (.Ok out) := by
  rw [check_accepts_iff]
  simp only [ready.2.2]
  change ¬(_ ∧ _ ∧ 14 ≤ 13)
  omega

theorem invalid_tables_refused (budget : Std.Usize) :
    ¬∃ out, check Physical.Examples.competing word budget = ok (.Ok out) := by
  rw [check_accepts_iff]
  exact fun h => Physical.Examples.competing_selections_refused h.1

theorem repeated_word_refused (budget : Std.Usize) :
    ¬∃ out, check tables Replay.Examples.repeated budget = ok (.Ok out) := by
  rw [check_accepts_iff]
  rintro ⟨_, legal, _⟩
  have step := legal 1 (by decide)
  exact step.2.1 (by simp [Replay.Examples.repeated])

/-- A generated record alone does not carry its Rust constructor invariant. -/
theorem raw_configuration_without_validity :
    ∃ configuration : physical.Configuration, ¬Physical.Valid configuration.tables :=
  ⟨⟨Physical.Examples.competing⟩, Physical.Examples.competing_selections_refused⟩

theorem execution_at_exact_budget :
    ∃ out : ExecutionOutput tables word 14#usize,
      checkWithExecution tables word 14#usize = ok (.Ok out) ∧
      out.fst.val = (⟨tables⟩, ⟨word⟩, 0#usize) ∧ out.snd.events.length = 2 := by
  obtain ⟨out, h⟩ := (checkWithExecution_accepts_iff tables word 14#usize).mpr
    ⟨ready.1, ready.2.1, by rw [ready.2.2]; rfl⟩
  have erased := checkWithExecution_raw tables word 14#usize
  rw [h, exact_budget] at erased
  have same := core.result.Result.Ok.inj (Result.ok.inj erased)
  have encoded := congrArg List.length out.snd.encoded
  simp only [Replay.encode, List.length_map] at encoded
  have length : out.snd.events.length = word.val.length :=
    encoded.trans (congrArg (fun w : Slice Std.Usize => w.val.length) out.fst.property.2.2.1)
  exact ⟨out, h, same, length⟩

theorem execution_one_less_refused :
    ¬∃ out, checkWithExecution tables word 13#usize = ok (.Ok out) := by
  rw [checkWithExecution_accepts_iff]
  simp only [ready.2.2]
  change ¬(_ ∧ _ ∧ 14 ≤ 13)
  omega

-- A certificate for the accepted tables cannot be applied to different tables.
example (_out : {out // Accepted tables word 14#usize out}) : True := by
  fail_if_success
    have wrong : Physical.Valid Physical.Examples.competing := _out.property.2.1
  trivial

-- Actual evidence cannot be reused at a different accepted return or budget.
example (_out : {out // Accepted tables word 14#usize out})
    (_other : {out // Accepted tables Replay.Examples.backward 14#usize out})
    (_evidence : ExecutionEvidence _out) : True := by
  fail_if_success
    have wrong : ExecutionEvidence _other := _evidence
  fail_if_success
    have wrong : {out // Accepted tables word 13#usize out} := _out
  trivial

end ExactHistory.Sequencing.Examples

/-- info: 'ExactHistory.Sequencing.Examples.exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.exact_budget

/-- info: 'ExactHistory.Sequencing.Examples.one_less_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.one_less_refused

/-- info: 'ExactHistory.Sequencing.Examples.invalid_tables_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.invalid_tables_refused

/-- info: 'ExactHistory.Sequencing.Examples.repeated_word_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.repeated_word_refused

/-- info: 'ExactHistory.Sequencing.Examples.raw_configuration_without_validity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.raw_configuration_without_validity

/-- info: 'ExactHistory.Sequencing.Examples.execution_at_exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.execution_at_exact_budget

/-- info: 'ExactHistory.Sequencing.Examples.execution_one_less_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.Examples.execution_one_less_refused
