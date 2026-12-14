import Vav.RecordAdmission
import Vav.RecordSubstitution

/-! A closed two-entry continuation preserves the complete record substitution square. -/

namespace Vav.RecordContinuation

open Aeneas Aeneas.Std Result vav_core Indexed Observation

structure Cases where
  empty : Bool
  nonempty : Indexed.Term 2

def Cases.eval (cases : Cases) (record : Σ length : Nat, Fin length → Bool) : Bool :=
  if empty : record.1 = 0 then cases.empty
  else Indexed.eval cases.nonempty
    (record.2 ⟨0, by omega⟩, (record.2 ⟨record.1 - 1, by omega⟩, ()))

theorem Cases.eval_reindex {source target : Nat} (cases : Cases) (code : RecordCode source)
    (σ : Substitution source target) (values : Env target) (readout : Bool) :
    cases.eval ((code.reindex σ).eval values readout) =
      cases.eval (code.eval (σ.inputs values) readout) := by
  rw [RecordCode.eval_reindex]

structure Realizes (owner : record.continuation.Continuation) (cases : Cases) : Prop where
  empty : owner.empty = cases.empty
  arity : owner.nonempty.term.arity.val = 2
  encoding : Indexed.Encodes owner.nonempty.term.body cases.nonempty
  quotation : quote_encoding owner.nonempty.term owner.nonempty.bytes = ok (.Ok owner.nonempty)

theorem admit_iff (empty : Bool) (body : encoding.Quotation)
    (owner : record.continuation.Continuation) :
    admit_record_continuation empty body = ok (.Ok owner) ↔
      body.term.arity = 2#usize ∧ owner = ⟨empty, body⟩ := by
  simp only [admit_record_continuation, record.continuation.Continuation.new,
    encoding.Quotation.checked_bytes, encoding.CheckedBytes.impl.term,
    term.Term.impl.arity, bind_tc_ok, bne_iff_ne]
  by_cases arity : body.term.arity = 2#usize
  · simp [arity, eq_comm]
  · simp [arity]

theorem construct (empty : Bool) (body : encoding.Quotation) (code : Indexed.Term 2)
    (arity : body.term.arity.val = 2) (encoded : Indexed.Encodes body.term.body code)
    (quoted : quote_encoding body.term body.bytes = ok (.Ok body)) :
    ∃ owner, admit_record_continuation empty body = ok (.Ok owner) ∧
      Realizes owner ⟨empty, code⟩ := by
  exact ⟨⟨empty, body⟩, (admit_iff _ _ _).mpr ⟨UScalar.eq_of_val_eq arity, rfl⟩,
    ⟨rfl, arity, encoded, quoted⟩⟩

theorem apply {arity : Nat} {W : Type} (owner : record.continuation.Continuation)
    (cases : Cases) (realized : Realizes owner cases) (result : record.Record W)
    (entry : Entry (arity + 1)) (checked : RecordSource.Checked result.body entry)
    (values : Env arity) (agree : Evaluation.Captures values result.captures) :
    apply_record_continuation owner result =
      ok (cases.eval ⟨result.length.val, entry.eval (result.label, values)⟩) := by
  by_cases empty : result.length = 0#usize
  · have zero : result.length.val = 0 := congrArg UScalar.val empty
    simp only [apply_record_continuation, record.continuation.Continuation.apply,
      if_pos empty, Cases.eval, dif_pos zero, realized.empty]
  · have positive : 0 < result.length.val := by scalar_tac
    obtain ⟨last, subtracted, lastValue⟩ := WP.spec_imp_exists
      (Usize.sub_spec (x := result.length) (y := 1#usize) (by scalar_tac))
    have lastIndex : last.val = result.length.val - 1 := by scalar_tac
    have lastBound : last.val < result.length.val := by omega
    have firstRun := RecordSource.evaluate checked.encoding values result.captures agree
      result.label ⟨0#usize, result.length⟩ positive
    have lastRun := RecordSource.evaluate checked.encoding values result.captures agree
      result.label ⟨last, result.length⟩ lastBound
    let first := entry.eval (result.label, values) ⟨0, positive⟩
    let final := entry.eval (result.label, values) ⟨last.val, lastBound⟩
    have localCaptures : Evaluation.Captures (arity := 1) (final, ())
        (Array.to_slice (Array.make 1#usize [final])) := by
      refine ⟨rfl, ?_⟩
      intro slot
      fin_cases slot
      rfl
    have selected := Evaluation.evaluate realized.encoding (final, ()) _ localCaptures first
    have zeroValue : (0#usize).val = 0 := by scalar_tac
    simp only [apply_record_continuation, record.continuation.Continuation.apply,
      if_neg empty, firstRun, subtracted, lastRun, encoding.Quotation.checked_bytes,
      encoding.CheckedBytes.impl.term, term.Term.evaluate, lift, bind_tc_ok]
    simpa only [Cases.eval, dif_neg (by omega : result.length.val ≠ 0), first, final, lastIndex,
      zeroValue]
      using selected

theorem bind_apply {W : Type} (owner : record.continuation.Continuation)
    (cases : Cases) (selector : Realizes owner cases) (program : record.Program)
    (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (entry : Entry (declaration.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (witness : W) (readout : Bool) (values : Env declaration.«parameters».val)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures)
    (result : record.Record W)
    (returned : bind_record program witness readout captures = ok (.Ok result)) :
    apply_record_continuation owner result =
      ok (cases.eval ((realized.checked.code.recordCode entry).eval values readout)) := by
  have bound := RecordBinding.bind_return program declaration view realized witness readout
    values captures agree
  rw [returned] at bound
  have resultEq := core.result.Result.Ok.inj (Result.ok.inj bound)
  subst result
  rw [SupportedAssignment.Code.recordCode_eval]
  cases label : Indexed.eval realized.checked.code.condition (readout, values) <;> dsimp only
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true]
    exact apply owner cases selector _ entry checked values agree

/-- Selection and every retained record component use the same capture precomposition. -/
theorem substitute_interprets_of_returned (owner : record.continuation.Continuation)
    (cases : Cases) (selector : Realizes owner cases)
    (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Entry (original.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (parameters : Usize)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : SubstitutionExecution.Replacements σ replacements)
    (output : record.Program)
    (substituted : substitute_record program parameters replacements = ok (.Ok output)) :
      ∀ (W : Type) (witness : W) (readout : Bool) (values : Env parameters.val)
        (captures : Slice Bool), Evaluation.Captures values captures →
        ∃ result, bind_record output witness readout captures = ok (.Ok result) ∧
          let expected := (realized.checked.code.recordCode entry).eval (σ.inputs values) readout
          apply_record_continuation owner result = ok (cases.eval expected) ∧
          result.label = Indexed.eval realized.checked.code.condition (readout, σ.inputs values) ∧
          result.witness = witness ∧ result.length.val = expected.1 ∧
            ∀ index : Usize, get_record result index =
              if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  obtain ⟨outputScope, declaration, outputView, outputRealized,
    outputParameters, _, bodyChecked, conditionRun⟩ := RecordAdmission.substitute_checked program original
      view realized.checked.code.condition (SubstitutionExecution.checked_code_encodes realized.checked)
      entry checked.encoding parameters σ replacements entries output substituted
  subst parameters
  have sameCode := SubstitutionExecution.assignment_recordCode original declaration
    realized.checked.code.condition (SubstitutionExecution.checked_code_encodes realized.checked)
    entry σ replacements entries output.assignment conditionRun outputView outputRealized
  have originalCode := SubstitutionExecution.realized_code realized realized.checked.code.condition
    (SubstitutionExecution.checked_code_encodes realized.checked)
  rw [← originalCode] at sameCode
  have conditionCode := SubstitutionExecution.assignment_code original declaration
    realized.checked.code.condition (SubstitutionExecution.checked_code_encodes realized.checked)
    σ replacements entries output.assignment conditionRun outputView outputRealized
  rw [← originalCode] at conditionCode
  intro W witness readout values captures agree
  obtain ⟨result, returned⟩ : ∃ result,
      bind_record output witness readout captures = ok (.Ok result) :=
    ⟨_, RecordBinding.bind_return output declaration outputView outputRealized witness readout
      values captures agree⟩
  have selected := bind_apply owner cases selector output declaration outputView outputRealized
    (entry.reindex σ.lift) bodyChecked witness readout values captures agree result returned
  have interpreted := RecordBinding.bind_get output declaration outputView outputRealized
    (entry.reindex σ.lift) bodyChecked witness readout values captures agree result returned
  have bound := RecordBinding.bind_return output declaration outputView outputRealized
    witness readout values captures agree
  rw [returned] at bound
  have label := congrArg record.Record.label (core.result.Result.Ok.inj (Result.ok.inj bound))
  have sameLabel : result.label =
      Indexed.eval realized.checked.code.condition (readout, σ.inputs values) := by
    simpa only [conditionCode, SupportedAssignment.Code.reindex, eval_substitute, inputs_lift]
      using label
  have evaluation := congrArg (fun code : RecordCode declaration.«parameters».val =>
    code.eval values readout) sameCode
  rw [RecordCode.eval_reindex] at evaluation
  have preserved := congrArg (fun expected : Σ length, Fin length → Bool =>
    apply_record_continuation owner result = ok (cases.eval expected) ∧
    result.label = Indexed.eval realized.checked.code.condition (readout, σ.inputs values) ∧
    result.witness = witness ∧ result.length.val = expected.1 ∧
      ∀ index : Usize, get_record result index =
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none)
    evaluation
  exact ⟨result, returned, preserved.mp ⟨selected, sameLabel, interpreted⟩⟩

/-- Selection and every retained record component use the same capture precomposition. -/
theorem substitute_interprets (owner : record.continuation.Continuation)
    (cases : Cases) (selector : Realizes owner cases)
    (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Entry (original.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : SubstitutionPreflight.WithinBudget
      (realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : RecordSubstitution.WithinBudget (entry.reindex σ.lift)) :
    ∃ output, substitute_record program parameters replacements = ok (.Ok output) ∧
      ∀ (W : Type) (witness : W) (readout : Bool) (values : Env parameters.val)
        (captures : Slice Bool), Evaluation.Captures values captures →
        ∃ result, bind_record output witness readout captures = ok (.Ok result) ∧
          let expected := (realized.checked.code.recordCode entry).eval (σ.inputs values) readout
          apply_record_continuation owner result = ok (cases.eval expected) ∧
          result.label = Indexed.eval realized.checked.code.condition (readout, σ.inputs values) ∧
          result.witness = witness ∧ result.length.val = expected.1 ∧
            ∀ index : Usize, get_record result index =
              if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  obtain ⟨output, _, _, substituted, _⟩ := RecordSubstitution.construct program original
    view realized entry checked parameters targetBound σ replacements entries budgets
    conditionBudget bodyBudget
  exact ⟨output, substituted, substitute_interprets_of_returned owner cases selector program original
    view realized entry checked parameters σ replacements entries output substituted⟩

end Vav.RecordContinuation

/-- info: 'Vav.RecordContinuation.Cases' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.RecordContinuation.Cases

/-- info: 'Vav.RecordContinuation.Cases.eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.Cases.eval

/-- info: 'Vav.RecordContinuation.Cases.eval_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.Cases.eval_reindex

/-- info: 'Vav.RecordContinuation.Realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.Realizes

/-- info: 'Vav.RecordContinuation.admit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.admit_iff

/-- info: 'Vav.RecordContinuation.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.construct

/-- info: 'Vav.RecordContinuation.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.apply

/-- info: 'Vav.RecordContinuation.bind_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.bind_apply

/-- info: 'Vav.RecordContinuation.substitute_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.substitute_interprets

/-- info: 'Vav.RecordContinuation.substitute_interprets_of_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.substitute_interprets_of_returned
