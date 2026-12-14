import Minerva.Verification.LiveCutRecordReplay
import Vav.RecordSubstitution
import Vav.Checker.Canonical

/-! The retained receipt supplies the capture for an actual Vav record substitution and bind. -/

namespace Minerva.Verification.LiveCutRecordNative

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples (before project hiddenStep)
open Minerva.Verification.LiveCutRecordReplay
open Vav Indexed Observation

private def conditionTerm : term.Term := ⟨3#usize, .Parameter 0#usize⟩

private def conditionBytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes conditionTerm.body, by change 13 ≤ Usize.max; scalar_tac⟩

private def condition : encoding.Quotation :=
  ⟨⟨3#usize, .Parameter 0#usize⟩, conditionTerm, conditionBytes⟩

private def lengths : assignment.Lengths := ⟨0#usize, 1#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨conditionTerm, alloc.vec.Vec.deref conditionBytes⟩, 2#usize, lengths⟩

private def packet : assignment.Quotation := ⟨condition, 2#usize, lengths⟩

private theorem leaf (slot : Usize) (index : Fin 3) (same : slot.val = index.val) :
    ∃ body, value_record ⟨3#usize, .Parameter slot⟩ = ok (.Ok body) ∧
      RecordSource.Checked body (.value (.param index)) :=
  RecordConstruction.value _ ⟨3#usize, .Parameter slot⟩ (.param index)
    (by simp [program.Program.lower, term.Term.lower, core.lower])
    (by simp [sourceScoped, same]) rfl rfl
    (by simpa only [same] using
      (Indexed.Encodes.parameter (arity := 3) slot (by rw [same]; exact index.isLt)))
    (by decide) (by change 1 ≤ 193; decide) (by change 1 ≤ 32; decide)

private def replacements : Slice term.Term :=
  ⟨[⟨1#usize, .Parameter 0#usize⟩, ⟨1#usize, .Parameter 0#usize⟩], by scalar_tac⟩

private theorem replacement_entries : SubstitutionExecution.Replacements duplicateCapture replacements := by
  refine ⟨rfl, ?_⟩
  intro slot
  refine ⟨⟨1#usize, .Parameter 0#usize⟩, ?_, rfl, .parameter 0#usize (by decide)⟩
  fin_cases slot <;> rfl

private def snapshotCapture (bit : Bool) : Slice Bool := ⟨[bit], by scalar_tac⟩

private theorem captures_agree (bit : Bool) :
    Evaluation.Captures (arity := 1) (bit, ()) (snapshotCapture bit) :=
  ⟨rfl, fun slot => by fin_cases slot; rfl⟩

private def observedBit {Y : ConcreteWorld} (f : before ⟶ Y) (tag : Option Bool) : Bool :=
  (originReadout.app (project.obj Y) (cutWitness f tag).val).down

/-- The original sequence has empty captures. Its committed snapshot supplies
the one capture of the substituted record at every concrete future. The replay
certifies that the generated factory commits the same receipt when the required
reservations succeed. -/
theorem retained_receipt_native_record (limits : desc.prepared.Limits) :
    ∃ (replay : ReceiptReplay limits) (body : record.Body) (program output : record.Program),
      replay.start.prepared.source.captures.val = [] ∧
      (snapshotCapture replay.bit).val = replay.stage.snapshot.prefix.val ∧
      quote_encoding conditionTerm conditionBytes = ok (.Ok condition) ∧
      quote_assignment condition lengths = ok (.Ok packet) ∧
      admit_record packet body = ok (.Ok program) ∧
      RecordSource.Checked body receiptCode.body ∧
      SubstitutionExecution.Replacements duplicateCapture replacements ∧
      substitute_record program 1#usize replacements = ok (.Ok output) ∧
      RecordAt replay.stage replay.bit (𝟙 before) ∧
      RecordAt replay.stage replay.bit hiddenStep ∧
      ∀ {Y : ConcreteWorld} (f : before ⟶ Y) (tag : Option Bool),
        ∃ result,
          bind_record output (cutWitness f tag).val (observedBit f tag) (snapshotCapture replay.bit) =
            ok (.Ok result) ∧
          RecordSigma.observe result = RecordSigma.observeValue (concreteRecord receiptCode replay.bit f tag) ∧
          (tag = none → get_record result 0#usize = ok replay.stage.snapshot.prefix.val[0]?) := by
  obtain ⟨replay, beforeRecord, afterRecord, _⟩ := retained_receipt_record limits
  have quoted : quote_encoding conditionTerm conditionBytes = ok (.Ok condition) :=
    (Quotation.construct_iff _ _ _).mpr
      ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩
  have admitted : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
    (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by change 2 < 8; decide⟩
  obtain ⟨quotedAssignment, view⟩ := RecordBinding.quotation_return condition lengths declaration admitted
  have realized : AssignmentRealization.Realizes condition.source.body ⟨3, by decide⟩ declaration :=
    Quotation.realizes conditionTerm conditionBytes condition ⟨3, by decide⟩ rfl
      (by simp [conditionTerm, targetScoped]) quoted _ rfl lengths declaration admitted
  have encoded : Indexed.Encodes declaration.condition.term.body (.param (0 : Fin 3)) :=
    .parameter 0#usize (by decide)
  have code := SubstitutionExecution.realized_code realized (.param 0) encoded
  obtain ⟨first, _, firstChecked⟩ := leaf 1#usize 1 rfl
  obtain ⟨second, _, secondChecked⟩ := leaf 2#usize 2 rfl
  obtain ⟨body, _, checked⟩ := RecordConstruction.branch first second first _ _ _
    firstChecked secondChecked firstChecked (by decide) (by decide)
  let program : record.Program := ⟨packet, body⟩
  have admittedRecord : admit_record packet body = ok (.Ok program) :=
    (RecordBinding.admit_iff _ _ _).mpr ⟨UScalar.eq_of_val_eq checked.context, rfl⟩
  obtain ⟨output, outputScope, ⟨outputCondition, outputArity, outputLengths⟩, substituted, outputView,
    outputRealized, outputParameters, _, outputChecked, conditionRun⟩ := RecordSubstitution.construct
    program declaration view realized receiptCode.body checked
    1#usize (by decide) duplicateCapture replacements replacement_entries
    (fun _ => by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144; decide)
    (by rw [code]; change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144; decide)
    (by
      change 4 ≤ 193 ∧ 2 ≤ 32 ∧
        (1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144) ∧
        (1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144) ∧
        (1 ≤ 193 ∧ 1 ≤ 32 ∧ 20 ≤ 262144)
      decide)
  change outputArity = 1#usize at outputParameters
  subst outputArity
  let target : assignment.Declaration := ⟨outputCondition, 1#usize, outputLengths⟩
  have outputCode := SubstitutionExecution.assignment_code declaration target (.param 0) encoded
    duplicateCapture replacements replacement_entries output.assignment conditionRun outputView outputRealized
  refine ⟨replay, body, program, output, by rw [replay.startSource]; rfl, replay.snapshotPrefix.symm,
    quoted, quotedAssignment, admittedRecord, checked, replacement_entries, substituted,
    beforeRecord, afterRecord, ?_⟩
  intro Y f tag
  let readout := Functor.whiskerLeft project originReadout
  let bodyCode := Entry.reindex receiptCode.body duplicateCapture.lift
  obtain ⟨result, bound⟩ : ∃ result,
      bind_record output (cutWitness f tag).val (observedBit f tag) (snapshotCapture replay.bit) =
        ok (.Ok result) :=
    ⟨_, RecordBinding.bind_return output target outputView outputRealized (cutWitness f tag).val
      (observedBit f tag) (replay.bit, ()) _ (captures_agree replay.bit)⟩
  have observed := RecordSigma.bind_observation output target outputView outputRealized bodyCode outputChecked
    readout (replay.bit, ()) (cutProfile.val.restrict f) (cutWitness f tag)
    _ (captures_agree replay.bit) result bound
  change RecordSigma.observe result = RecordSigma.observeValue
    ((outputRealized.checked.code.recordCode bodyCode).labeled readout (replay.bit, ())
      (Indexed.eval outputRealized.checked.code.condition (observedBit f tag, (replay.bit, ())))
      (cutProfile.val.restrict f) (cutWitness f tag)) at observed
  rw [outputCode] at observed
  have observation : RecordSigma.observe result =
      RecordSigma.observeValue (concreteRecord receiptCode replay.bit f tag) := observed
  refine ⟨result, bound, observation, ?_⟩
  rintro rfl
  have sameRead := congrArg (fun value => value.get 0#usize) observation
  change get_record result 0#usize =
    (RecordSigma.read 0#usize).app Y (concreteRecord receiptCode replay.bit f none) at sameRead
  have retained : (RecordSigma.read 0#usize).app Y (concreteRecord receiptCode replay.bit f none) =
      ok (some replay.bit) := by
    cases replay.bit <;> rfl
  rw [sameRead, retained, replay.snapshotPrefix, List.getElem?_cons_zero]

end Minerva.Verification.LiveCutRecordNative

/-- info: 'Minerva.Verification.LiveCutRecordNative.retained_receipt_native_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordNative.retained_receipt_native_record
