import Vav.ObservationSource
import Vav.SubstitutionConstruction
import MinervaOrder.FutureEvidenceFreeTransport

/-! Dependent entries distinguish labels from lengths and retain late and empty-vector witnesses. -/

namespace Vav.Observation.RecordExamples

open Indexed CategoryTheory MinervaOrder.FutureEvidence
open Aeneas Aeneas.Std Result vav_core

private def nested : RecordCode 2 :=
  ⟨.observe (.branch (.param 0) (.param 1) (.param 2))
    (.observe (.param 1) (.pure (.branch (.param 0) (.literal 3) (.literal 0)))),
    .branch (.value (.param 1))
      (.branch (.value (.param 2)) .last .first) (.value (.param 3))⟩

private def diagonal : Substitution 2 1 := fun _ => .param 0

theorem nested_diagonal_record (capture witness : Bool) :
    (nested.reindex diagonal).eval (capture, ()) witness =
      nested.eval (capture, (capture, ())) witness :=
  nested.eval_reindex diagonal (capture, ()) witness

theorem nested_diagonal_entries :
    (nested.reindex diagonal).eval (true, ()) true =
      ⟨3, fun index => index.val + 1 == 3⟩ := rfl

private def constants : Substitution 2 0 := Fin.cases (.lit true) (fun _ => .lit false)

theorem nested_constant_record (witness : Bool) :
    (nested.reindex constants).eval () witness = nested.eval (true, (false, ())) witness :=
  nested.eval_reindex constants () witness

private def readout : FreeTransport.chainValues ⟶ (Functor.const (Fin 2)).obj (ULift Bool) where
  app _ := ↾ULift.up
  naturality _ _ _ := rfl

private def future := FreeTransport.late.restrict (FreeTransport.toLast 0)

private def lateWitness : (Assignment.support FreeTransport.chainValues).obj ⟨1, future⟩ :=
  ⟨true, by change true ∈ ({true} : Finset Bool); exact Finset.mem_singleton_self true⟩

private def lateRecord := nested.record readout (true, (false, ())) future lateWitness

theorem late_record : FreeTransport.late.app (𝟙 0) = ∅ ∧
    lateRecord.1.val = true ∧ lateRecord.2 ⟨0, by decide⟩ = ⟨false⟩ ∧
    lateRecord.2 ⟨1, by decide⟩ = ⟨false⟩ ∧ lateRecord.2 ⟨2, by decide⟩ = ⟨true⟩ :=
  ⟨FreeTransport.late_current, rfl, rfl, rfl, rfl⟩

theorem world_record_entries :
    let code := nested.reindex diagonal
    let step := code.contextMap readout (true, ()) Assignment.TwoWorlds.both (FreeTransport.toLast 0)
    let result := (Assignment.record ((Functor.const (Fin 2)).obj (ULift Bool))).map step
      (code.record readout (true, ()) Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness true))
    result.1.val = true ∧ result.2 ⟨0, by decide⟩ = ⟨false⟩ ∧
      result.2 ⟨1, by decide⟩ = ⟨false⟩ ∧ result.2 ⟨2, by decide⟩ = ⟨true⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private def zero : RecordCode 0 := ⟨.pure (.literal 0), .first⟩

theorem zero_records_distinct :
    zero.record readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness false) ≠
      zero.record readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness true) := by
  intro same
  have witnesses := congrArg (fun record => record.1.val) same
  cases witnesses

private def equalLengths : SupportedAssignment.Code 2 := ⟨.param 1, 3, 3⟩

private def labelled : Entry 3 := .branch (.value (.param 0)) .last .first

theorem equal_lengths_distinct_entries :
    (equalLengths.recordCode labelled).eval (true, (false, ())) true ≠
      (equalLengths.recordCode labelled).eval (false, (false, ())) true := by
  intro same
  have entries := (Sigma.mk.inj same).2
  have first := congrFun (eq_of_heq entries) ⟨0, by decide⟩
  cases first

private def condition : encoding.CheckedBytes :=
  ⟨⟨3#usize, .Parameter 1#usize⟩,
    ⟨targetCanonicalBytes (.Parameter 1#usize), by change 20 ≤ Usize.max; scalar_tac⟩⟩

private def original : assignment.Declaration := ⟨condition, 2#usize, ⟨3#usize, 3#usize⟩⟩

private theorem original_realizes :
    AssignmentRealization.Realizes (.Parameter 1#usize) ⟨3, by decide⟩ original := by
  refine ⟨by simp [sourceScoped], ?_, ?_, ?_⟩
  · apply (AssignmentAdmission.lower_term_iff _ _ _).mpr
    exact ⟨by simp [core.lower, original, condition],
      by change 3#usize = Usize.ofNatCore 3 _; scalar_tac⟩
  · apply (AssignmentAdmission.check_encoding_iff _ _ _ _).mpr
    exact ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩
  · exact (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private def replacements : Slice term.Term :=
  ⟨[⟨1#usize, .Parameter 0#usize⟩, ⟨1#usize, .Parameter 0#usize⟩], by scalar_tac⟩

private theorem replacement_entries : SubstitutionExecution.Replacements diagonal replacements := by
  refine ⟨rfl, ?_⟩
  intro slot
  refine ⟨⟨1#usize, .Parameter 0#usize⟩, ?_, rfl, .parameter 0#usize (by decide)⟩
  fin_cases slot <;> rfl

/-- The real diagonal constructor returns a checked owner whose attached body keeps every entry. -/
theorem actual_diagonal_record :
    ∃ (packet : assignment.Quotation) (scope : Fin 9)
      (output : encoding.CheckedBytes) (lengths : assignment.Lengths),
      substitute_assignment original 1#usize replacements = ok (.Ok packet) ∧
      declaration_quoted_assignment packet = ok ⟨output, 1#usize, lengths⟩ ∧
      ∃ realized : AssignmentRealization.Realizes packet.condition.source.body scope ⟨output, 1#usize, lengths⟩,
        HEq ((realized.checked.code.recordCode (labelled.reindex diagonal.lift)).record
          readout (true, ()) future lateWitness)
          ((equalLengths.recordCode labelled).record readout (true, (true, ())) future lateWitness) := by
  have encoded : Encodes original.condition.term.body equalLengths.condition :=
    .parameter 1#usize (by decide)
  have code := SubstitutionExecution.realized_code original_realizes equalLengths.condition encoded
  obtain ⟨packet, scope, ⟨output, parameters, lengths⟩, returned, _, view, realized, retained, _, _⟩ :=
    SubstitutionConstruction.realized_assignment original original_realizes 1#usize (by decide)
      diagonal replacements replacement_entries
      (fun slot => by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144; decide)
      (by rw [code]; change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144; decide)
  change parameters = 1#usize at retained
  subst parameters
  refine ⟨packet, scope, output, lengths, returned, view, realized, ?_⟩
  exact SubstitutionExecution.assignment_record original ⟨output, 1#usize, lengths⟩ equalLengths.condition encoded
    labelled diagonal replacements replacement_entries packet returned view realized
    readout (true, ()) future lateWitness

end Vav.Observation.RecordExamples

/-- info: 'Vav.Observation.RecordExamples.nested_diagonal_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.nested_diagonal_record

/-- info: 'Vav.Observation.RecordExamples.nested_diagonal_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.nested_diagonal_entries

/-- info: 'Vav.Observation.RecordExamples.nested_constant_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.nested_constant_record

/-- info: 'Vav.Observation.RecordExamples.late_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.late_record

/-- info: 'Vav.Observation.RecordExamples.zero_records_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.zero_records_distinct

/-- info: 'Vav.Observation.RecordExamples.equal_lengths_distinct_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.equal_lengths_distinct_entries

/-- info: 'Vav.Observation.RecordExamples.actual_diagonal_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.actual_diagonal_record

/-- info: 'Vav.Observation.RecordExamples.world_record_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordExamples.world_record_entries
