import Vav.AssignmentRealization
import Vav.SubstitutionConstruction
import MinervaOrder.FutureEvidenceFreeTransport
import Mathlib.Tactic.IntervalCases

/-! Checked bytes, witness-preserving substitution, and complete future records. -/

namespace Vav.SupportedAssignmentExamples

open Aeneas Aeneas.Std Result vav_core Vav.Checker
open Vav.Indexed Vav.SupportedAssignment
open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence
open FunctorToTypesSlice RestrictedEvidence

attribute [local simp] Indexed.Term.canonicalBytes indexBytes

-- `(param fzero)` is the checked witness condition.
private def bytes : Slice U8 :=
  ⟨(Indexed.Term.param 0 : Indexed.Term 1).canonicalBytes,
    by change 13 ≤ Usize.max; scalar_tac⟩

private theorem emptyRun (accept : U8 → Prop) (i : Nat) (bound : i ≤ bytes.length)
    (stopped : ∀ h : i < bytes.length, ¬ accept (bytes.val[i]'h)) :
    MaximalRun accept bytes.val i i :=
  ⟨⟨Nat.le_refl _, bound, by intro j lower upper; omega⟩, stopped⟩

private theorem spelling : ParameterSpells bytes.val 0 0 13 := by
  refine ⟨1, 6, 12, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, emptyRun _ 0 (by decide)
      (by intro h; norm_num [bytes, IsWhitespace, IsLowercase]), Or.inr (Or.inl rfl), ?_⟩
    exact ⟨by decide, by decide, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  · refine ⟨1, emptyRun _ 1 (by decide)
      (by intro h; norm_num [bytes, IsWhitespace, IsLowercase]),
      Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    refine ⟨by decide, by decide, rfl, Or.inr ?_⟩
    refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
    · intro i lo hi
      interval_cases i <;> norm_num [bytes, IsWhitespace, IsLowercase]
    · intro h; norm_num [bytes, IsWhitespace, IsLowercase]
  · refine ⟨6, 12, rfl, ?_, rfl⟩
    refine ⟨7, ?_, Or.inl (by decide), ?_⟩
    · refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
      · intro i lo hi
        have : i = 6 := by omega
        subst i
        exact Or.inl rfl
      · intro h; norm_num [bytes, IsWhitespace, IsLowercase]
    · refine ⟨by decide, by decide, rfl, Or.inr ?_⟩
      refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
      · intro i lo hi
        interval_cases i <;> norm_num [bytes, IsWhitespace, IsLowercase]
      · intro h; norm_num [bytes, IsWhitespace, IsLowercase]
  · refine ⟨12, emptyRun _ 12 (by decide)
      (by intro h; norm_num [bytes, IsWhitespace, IsLowercase]),
      Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    exact ⟨by decide, by decide, rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩

private theorem accepted :
    check.validate (.Parameter 0#usize) 1#usize 1#usize bytes = ok (.Ok ()) := by
  apply (validate_parameter_iff _ _ _ _).mpr
  refine ⟨by decide, rfl, 13, spelling, ?_⟩
  exact emptyRun _ 13 (by decide)
    (by intro h; exact False.elim ((by decide : ¬ 13 < bytes.length) h))

theorem quoted_witness_checked :
    (CheckedLowering.ofQuotedTarget ⟨1, by decide⟩ (.Parameter 0#usize) 1#usize bytes
      (by simp [targetScoped]) accepted).indexed = (.param 0 : Indexed.Term 1) := rfl

theorem quoted_witness_wrong_arity :
    check.validate (.Parameter 0#usize) 1#usize 2#usize bytes =
      ok (.Err { kind := .Arity, offset := 0#usize }) :=
  arity_refused _ _ _ _ (by decide) (by decide)

private def condition : encoding.CheckedBytes := ⟨⟨1#usize, .Parameter 0#usize⟩, bytes⟩

private def declaration : assignment.Declaration := ⟨condition, 0#usize, ⟨0#usize, 2#usize⟩⟩

private def ownedBytes : alloc.vec.Vec U8 := ⟨bytes.val, by scalar_tac⟩

private def quotation : encoding.Quotation :=
  ⟨⟨1#usize, .Parameter 0#usize⟩, condition.term, ownedBytes⟩

theorem quotation_return :
    quote_encoding condition.term ownedBytes = ok (.Ok quotation) :=
  (Quotation.construct_iff _ _ _).mpr ⟨accepted, rfl⟩

theorem quotation_view : bytes_quotation quotation = ok condition := rfl

theorem quotation_lower : lower_source quotation.source = ok condition.term :=
  Quotation.source_lower _ _ _ quotation_return

theorem byte_view_return : check_encoding condition.term 1#usize bytes = ok (.Ok condition) :=
  (AssignmentAdmission.check_encoding_iff _ _ _ _).mpr ⟨accepted, rfl⟩

theorem assignment_return :
    admit_assignment condition declaration.lengths = ok (.Ok declaration) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

-- Raw generated records also exercise scopes unavailable through Rust admission.
theorem missing_witness_refused :
    admit_assignment { condition with term.arity := 0#usize } declaration.lengths =
      ok (.Err assignment.Error.WitnessArity) :=
  (AssignmentAdmission.admit_refusal_iff _ _).mpr (Or.inl rfl)

theorem excessive_scope_refused :
    admit_assignment { condition with term.arity := 9#usize } declaration.lengths =
      ok (.Err assignment.Error.WitnessArity) :=
  (AssignmentAdmission.admit_refusal_iff _ _).mpr (Or.inr (by decide))

theorem forged_count_unrealizable (expression : core.Expression) (scope : Fin 9) :
    ¬ AssignmentRealization.Realizes expression scope
      { declaration with «parameters» := 1#usize } := by
  intro realized
  have count := (AssignmentAdmission.admit_sound _ _ _ realized.admitted).2.2.1
  change 1 + 1 = 1 at count
  omega

private def realized : AssignmentRealization.Realizes
    (.Parameter 0#usize) ⟨1, by decide⟩ declaration :=
  Quotation.realizes _ _ _ _ rfl (by simp [targetScoped, condition])
    quotation_return condition quotation_view declaration.lengths declaration assignment_return

private def checked : Checked 0 (.Parameter 0#usize) ⟨1, by decide⟩
    (.Parameter 0#usize) 1#usize bytes := realized.checked

theorem checked_return :
    lower 0 (.Parameter 0#usize) ⟨1, by decide⟩ 1#usize bytes (by simp [sourceScoped]) rfl 0 2 =
      ok (.Ok ⟨.Parameter 0#usize, checked⟩) :=
  lower_return _ _ _ _ _ _ _ _ _ _ (by simp [core.lower]) accepted

theorem checked_condition : checked.code.condition = .param 0 := rfl

theorem checked_lengths (witness : Bool) :
    checked.code.eval () witness = if witness then 2 else 0 := rfl

private def readout : FreeTransport.chainValues ⟶
    (Functor.const (Fin 2)).obj (ULift Bool) where
  app _ := ↾fun a => ULift.up a
  naturality _ _ _ := rfl

private def future := FreeTransport.late.restrict (FreeTransport.toLast 0)

private def lateWitness : (Assignment.support FreeTransport.chainValues).obj ⟨1, future⟩ :=
  ⟨true, by change true ∈ ({true} : Finset Bool); exact Finset.mem_singleton_self true⟩

private def lateRecord := checked.code.filled readout () FreeTransport.chainValues
  Assignment.TwoWorlds.entry future lateWitness

theorem late_source_length :
    Assignment.lookup (checked.code.interpret readout () future) lateWitness = 2 := by
  rw [checked.lookup_source_inputs readout () future lateWitness]
  rfl

theorem late_record_witness : lateRecord.1.val = true := rfl

theorem late_record_entries (i : Fin 2) : lateRecord.2 i = true := rfl

theorem no_current_witness :
    ¬ Nonempty ((Assignment.support FreeTransport.chainValues).obj ⟨0, FreeTransport.late⟩) := by
  rintro ⟨⟨w, member⟩⟩
  exact Finset.notMem_empty w (FreeTransport.late_current ▸ member)

theorem late_record_in_extension :
    lateRecord ∈ ((Assignment.extend FreeTransport.chainValues
      (Assignment.fillBody FreeTransport.chainValues Assignment.TwoWorlds.entry)).app
        (checked.code.context readout () FreeTransport.late) PUnit.unit).app
          (checked.code.contextMap readout () FreeTransport.late (FreeTransport.toLast 0)) :=
  (checked.code.mem_extension_iff readout () FreeTransport.chainValues
    Assignment.TwoWorlds.entry FreeTransport.late (FreeTransport.toLast 0) lateRecord).mpr
      ⟨lateWitness, rfl⟩

private def zeroWitness : (Assignment.support FreeTransport.chainValues).obj
    ⟨0, FreeTransport.constant {false}⟩ :=
  ⟨false, Finset.mem_singleton_self false⟩

private def zeroRecord := checked.code.filled readout () FreeTransport.chainValues
  Assignment.TwoWorlds.entry (FreeTransport.constant {false}) zeroWitness

theorem zero_length :
    Assignment.lookup (checked.code.interpret readout () (FreeTransport.constant {false}))
      zeroWitness = 0 := rfl

theorem zero_record_witness : zeroRecord.1.val = false := rfl

theorem zero_record_empty : zeroRecord.2 = (Fin.elim0 : Fin 0 → Bool) := by
  funext i
  exact Fin.elim0 i

theorem zero_record_in_extension :
    zeroRecord ∈ ((Assignment.extend FreeTransport.chainValues
      (Assignment.fillBody FreeTransport.chainValues Assignment.TwoWorlds.entry)).app
        (checked.code.context readout () (FreeTransport.constant {false})) PUnit.unit).app
          (𝟙 (checked.code.context readout () (FreeTransport.constant {false}))) :=
  (Assignment.mem_fill_extend_iff FreeTransport.chainValues Assignment.TwoWorlds.entry
    (𝟙 _) zeroRecord).mpr ⟨zeroWitness, rfl⟩

theorem zero_record_world :
    (Assignment.record FreeTransport.chainValues).map
      (checked.code.contextMap readout () (FreeTransport.constant {false})
        (FreeTransport.toLast 0)) zeroRecord =
      checked.code.filled readout () FreeTransport.chainValues Assignment.TwoWorlds.entry
        (FreeTransport.constant (c := 1) {false}) ⟨false, Finset.mem_singleton_self false⟩ :=
  checked.code.filled_world readout () FreeTransport.chainValues Assignment.TwoWorlds.entry
    (FreeTransport.constant {false}) (FreeTransport.toLast 0) zeroWitness

private def choice : Code 2 :=
  ⟨.branch (.param 0) (.param 1) (.param 2), 0, 2⟩

private def diagonal : Substitution 2 1 := fun _ => .param 0

theorem diagonal_condition :
    (choice.reindex diagonal).condition = .branch (.param 0) (.param 1) (.param 1) := rfl

theorem diagonal_length (witness value : Bool) :
    (choice.reindex diagonal).eval (value, ()) witness = if value then 2 else 0 := by
  cases witness <;> cases value <;> rfl

theorem diagonal_record (witness value : Bool) :
    HEq ((choice.reindex diagonal).filled readout (value, ()) FreeTransport.chainValues
      Assignment.TwoWorlds.entry Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness witness))
      (choice.filled readout (value, (value, ())) FreeTransport.chainValues
        Assignment.TwoWorlds.entry Assignment.TwoWorlds.both
          (Assignment.TwoWorlds.witness witness)) := by
  have same := choice.filled_reindex diagonal readout (value, ()) FreeTransport.chainValues
    Assignment.TwoWorlds.entry Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness witness)
  exact (cast_heq _ _).symm.trans (heq_of_eq same)

private def constants : Substitution 2 0 := Fin.cases (.lit true) (fun _ => .lit false)

theorem constant_condition :
    (choice.reindex constants).condition = .branch (.param 0) (.lit true) (.lit false) := rfl

theorem constant_length (witness : Bool) :
    (choice.reindex constants).eval () witness = if witness then 2 else 0 := by
  cases witness <;> rfl

theorem constant_record (witness : Bool) :
    HEq ((choice.reindex constants).filled readout () FreeTransport.chainValues
      Assignment.TwoWorlds.entry Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness witness))
      (choice.filled readout (true, (false, ())) FreeTransport.chainValues
        Assignment.TwoWorlds.entry Assignment.TwoWorlds.both
          (Assignment.TwoWorlds.witness witness)) := by
  have same := choice.filled_reindex constants readout () FreeTransport.chainValues
    Assignment.TwoWorlds.entry Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness witness)
  exact (cast_heq _ _).symm.trans (heq_of_eq same)

private def emptyBytes : Slice U8 := ⟨[], by scalar_tac⟩

theorem arity_refusal :
    lower 0 (.Literal true) ⟨0, by decide⟩ 1#usize emptyBytes trivial rfl 0 2 =
      ok (.Err { kind := .Arity, offset := 0#usize }) := by
  unfold lower
  rw [CheckedLowering.lower_refusal (.Literal true) ⟨0, by decide⟩ (.Literal true)
    1#usize emptyBytes trivial (by simp [core.lower]) _
    (Checker.arity_refused _ _ _ _ (by simp [emptyBytes]) (by decide))]
  rfl

private def noReplacements : Slice term.Term := ⟨[], by scalar_tac⟩

private def substitutedQuotation : assignment.Quotation := ⟨quotation, 0#usize, declaration.lengths⟩

theorem substitution_witness_return :
    substitute_assignment declaration 0#usize noReplacements = ok (.Ok substitutedQuotation) := by
  let σ : Indexed.Substitution 0 0 := Fin.elim0
  have replacements : SubstitutionExecution.Replacements σ noReplacements :=
    ⟨rfl, fun slot => Fin.elim0 slot⟩
  obtain ⟨⟨quotedSource, ⟨arity, body⟩, outputBytes⟩, returned, arityValue, encoded,
    canonical, source, _⟩ := SubstitutionConstruction.substitute condition.term (.param 0)
      (.parameter 0#usize (by decide)) rfl (by decide) 0#usize (by decide) σ
      noReplacements replacements (fun slot => Fin.elim0 slot)
      (by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144; decide)
  have parameterShape {actual : core.Term} {slot : Fin 1}
      (encoding : Encodes actual (.param slot)) :
      ∃ index, actual = .Parameter index ∧ index.val = slot.val := by
    cases encoding with
    | parameter index bound => exact ⟨index, rfl, rfl⟩
  obtain ⟨index, bodyEq, indexValue⟩ := parameterShape encoded
  change body = .Parameter index at bodyEq
  have indexZero : index = 0#usize := by scalar_tac
  have arityOne : arity = 1#usize := by scalar_tac
  subst arity
  subst body
  subst index
  have sameBytes : outputBytes = ownedBytes := Subtype.ext canonical
  subst outputBytes
  change quotedSource = ⟨1#usize, .Parameter 0#usize⟩ at source
  subst quotedSource
  have substituted : substitution.substitute condition.term 0#usize noReplacements =
      ok (.Ok quotation) := returned
  simp only [substitute_assignment, assignment.Declaration.substitute, declaration,
    encoding.CheckedBytes.impl.term, bind_tc_ok, substituted,
    core.result.Result.Insts.CoreOpsTry.branch, substitutedQuotation]

theorem substitution_witness_view :
    declaration_quoted_assignment substitutedQuotation = ok declaration := rfl

theorem substitution_witness_realization :
    ∃ scope, AssignmentRealization.Realizes quotation.source.body scope declaration := by
  let σ : Indexed.Substitution 0 0 := Fin.elim0
  have replacements : SubstitutionExecution.Replacements σ noReplacements :=
    ⟨rfl, fun slot => Fin.elim0 slot⟩
  have original : AssignmentRealization.Realizes quotation.source.body ⟨1, by decide⟩ declaration :=
    Quotation.realizes condition.term ownedBytes quotation ⟨1, by decide⟩ rfl
      (by simp [condition, targetScoped]) quotation_return condition quotation_view _ _ assignment_return
  have code := SubstitutionExecution.realized_code original (.param 0) (.parameter 0#usize (by decide))
  obtain ⟨packet, scope, output, returned, _, view, realized, _⟩ :=
    SubstitutionConstruction.realized_assignment declaration original 0#usize (by decide) σ
      noReplacements replacements (fun slot => Fin.elim0 slot)
      (by rw [code]; change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144; decide)
  rw [substitution_witness_return] at returned
  cases returned
  rw [substitution_witness_view] at view
  cases view
  exact ⟨scope, realized⟩

theorem substitution_scope_refused :
    substitute_assignment declaration 8#usize noReplacements =
      ok (.Err substitution.Error.ParameterArity) := by
  simp [substitute_assignment, assignment.Declaration.substitute, substitution.substitute,
    substitution.check_context, encoding.CheckedBytes.impl.term,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Vav.SupportedAssignmentExamples

/-- info: 'Vav.SupportedAssignmentExamples.quoted_witness_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.quoted_witness_checked

/-- info: 'Vav.SupportedAssignmentExamples.quoted_witness_wrong_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.quoted_witness_wrong_arity

/-- info: 'Vav.SupportedAssignmentExamples.checked_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.checked_return

/-- info: 'Vav.SupportedAssignmentExamples.checked_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.checked_condition

/-- info: 'Vav.SupportedAssignmentExamples.checked_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.checked_lengths

/-- info: 'Vav.SupportedAssignmentExamples.late_source_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.late_source_length

/-- info: 'Vav.SupportedAssignmentExamples.late_record_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.late_record_witness

/-- info: 'Vav.SupportedAssignmentExamples.late_record_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.late_record_entries

/-- info: 'Vav.SupportedAssignmentExamples.no_current_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.no_current_witness

/-- info: 'Vav.SupportedAssignmentExamples.late_record_in_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.late_record_in_extension

/-- info: 'Vav.SupportedAssignmentExamples.zero_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.zero_length

/-- info: 'Vav.SupportedAssignmentExamples.zero_record_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.zero_record_witness

/-- info: 'Vav.SupportedAssignmentExamples.zero_record_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.zero_record_empty

/-- info: 'Vav.SupportedAssignmentExamples.zero_record_in_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.zero_record_in_extension

/-- info: 'Vav.SupportedAssignmentExamples.diagonal_condition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.diagonal_condition

/-- info: 'Vav.SupportedAssignmentExamples.diagonal_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.diagonal_length

/-- info: 'Vav.SupportedAssignmentExamples.constant_condition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.constant_condition

/-- info: 'Vav.SupportedAssignmentExamples.constant_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.constant_length

/-- info: 'Vav.SupportedAssignmentExamples.arity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.arity_refusal

/-- info: 'Vav.SupportedAssignmentExamples.zero_record_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.zero_record_world

/-- info: 'Vav.SupportedAssignmentExamples.diagonal_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.diagonal_record

/-- info: 'Vav.SupportedAssignmentExamples.constant_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.constant_record

/-- info: 'Vav.SupportedAssignmentExamples.byte_view_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.byte_view_return

/-- info: 'Vav.SupportedAssignmentExamples.assignment_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.assignment_return

/-- info: 'Vav.SupportedAssignmentExamples.missing_witness_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.missing_witness_refused

/-- info: 'Vav.SupportedAssignmentExamples.excessive_scope_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.excessive_scope_refused

/-- info: 'Vav.SupportedAssignmentExamples.forged_count_unrealizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.forged_count_unrealizable

/-- info: 'Vav.SupportedAssignmentExamples.quotation_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.quotation_return

/-- info: 'Vav.SupportedAssignmentExamples.quotation_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.quotation_view

/-- info: 'Vav.SupportedAssignmentExamples.quotation_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.quotation_lower

/-- info: 'Vav.SupportedAssignmentExamples.substitution_witness_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.substitution_witness_return

/-- info: 'Vav.SupportedAssignmentExamples.substitution_witness_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.substitution_witness_view

/-- info: 'Vav.SupportedAssignmentExamples.substitution_witness_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.substitution_witness_realization

/-- info: 'Vav.SupportedAssignmentExamples.substitution_scope_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignmentExamples.substitution_scope_refused
