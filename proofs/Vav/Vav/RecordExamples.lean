import Vav.RecordBinding
import Vav.RecordConstruction
import Vav.Checker.Canonical

/-! Actual constructors and binding preserve labels even when both lengths are equal. -/

namespace Vav.RecordExamples

open Aeneas Aeneas.Std Result vav_core Indexed Observation

private def lowered : term.Term := ⟨1#usize, .Parameter 0#usize⟩

private def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes lowered.body, by change 13 ≤ Usize.max; scalar_tac⟩

private def condition : encoding.Quotation :=
  ⟨⟨1#usize, .Parameter 0#usize⟩, lowered, bytes⟩

private def lengths : assignment.Lengths := ⟨3#usize, 3#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨lowered, alloc.vec.Vec.deref bytes⟩, 0#usize, lengths⟩

private def packet : assignment.Quotation := ⟨condition, 0#usize, lengths⟩

private theorem quoted : quote_encoding lowered bytes = ok (.Ok condition) :=
  (Quotation.construct_iff lowered bytes condition).mpr
    ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩

private theorem admitted : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem realized : AssignmentRealization.Realizes condition.source.body ⟨1, by decide⟩ declaration :=
  Quotation.realizes lowered bytes condition ⟨1, by decide⟩ rfl (by simp [lowered, targetScoped])
    quoted _ rfl lengths declaration admitted

private def labelled : Entry 1 := .branch (.value (.param 0)) .last .first

theorem constructed_entry :
    ∃ leaf first last body,
      value_record condition.source = ok (.Ok leaf) ∧
      first_record 1#usize = ok (.Ok first) ∧
      last_record 1#usize = ok (.Ok last) ∧
      branch_record leaf last first = ok (.Ok body) ∧ RecordSource.Checked body labelled := by
  obtain ⟨leaf, leafRun, leafChecked⟩ := RecordConstruction.value (arity := 1) condition.source lowered (.param 0)
    (by simp [condition, lowered, program.Program.lower, term.Term.lower, core.lower])
    (by simp [condition, sourceScoped]) rfl rfl (.parameter 0#usize (by decide))
    (by decide) (by decide) (by decide)
  obtain ⟨first, firstRun, firstChecked⟩ := RecordConstruction.first 1#usize (by decide)
  obtain ⟨last, lastRun, lastChecked⟩ := RecordConstruction.last 1#usize (by decide)
  obtain ⟨body, bodyRun, bodyChecked⟩ := RecordConstruction.branch leaf last first _ _ _
    leafChecked lastChecked firstChecked (by decide) (by decide)
  exact ⟨leaf, first, last, body, leafRun, firstRun, lastRun, bodyRun, bodyChecked⟩

private def captures : Slice Bool := ⟨[], by scalar_tac⟩

private theorem captures_agree : Evaluation.Captures (arity := 0) () captures :=
  ⟨rfl, fun slot => Fin.elim0 slot⟩

theorem constructed_record (witness : Nat) (observed : Bool) :
    ∃ body program result,
      quote_encoding lowered bytes = ok (.Ok condition) ∧
      quote_assignment condition lengths = ok (.Ok packet) ∧
      RecordSource.Checked body labelled ∧
      admit_record packet body = ok (.Ok program) ∧
      bind_record program witness observed captures = ok (.Ok result) ∧
      result.witness = witness ∧ result.length.val = 3 ∧
      ∀ index : Usize, get_record result index =
        if index.val < 3 then ok (some (if observed then index.val + 1 == 3 else index.val == 0))
        else ok none := by
  obtain ⟨_, _, _, body, _, _, _, _, checked⟩ := constructed_entry
  have owner := (RecordBinding.quotation_return condition lengths declaration admitted).1
  let program : record.Program := ⟨packet, body⟩
  have source : admit_record packet body = ok (.Ok program) :=
    (RecordBinding.admit_iff packet body program).mpr
      ⟨UScalar.eq_of_val_eq checked.context, rfl⟩
  have code := SubstitutionExecution.realized_code realized (.param 0) (.parameter 0#usize (by decide))
  have bound := RecordBinding.bind_return program declaration rfl realized witness observed () captures captures_agree
  rw [code] at bound
  simp only [Indexed.eval, lookup, declaration, lengths, ite_self] at bound
  let result : record.Record Nat := ⟨witness, body, captures, observed, 3#usize⟩
  have returned : bind_record program witness observed captures = ok (.Ok result) := bound
  refine ⟨body, program, result, quoted, owner, checked, source, returned, rfl, rfl, ?_⟩
  intro index
  by_cases inside : index.val < 3
  · rw [if_pos inside]
    have entry := RecordSource.get (arity := 0) result checked () captures_agree index inside
    simpa only [get_record, result, labelled, Entry.eval, Indexed.eval, lookup, Fin.cases_zero,
      show (3#usize).val = 3 by scalar_tac] using entry
  · rw [if_neg inside]
    exact RecordSource.get_outside result index (Nat.le_of_not_lt inside)

end Vav.RecordExamples

/-- info: 'Vav.RecordExamples.constructed_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordExamples.constructed_entry

/-- info: 'Vav.RecordExamples.constructed_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordExamples.constructed_record
