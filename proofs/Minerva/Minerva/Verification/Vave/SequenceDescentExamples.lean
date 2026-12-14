import Minerva.Verification.Vave.SequenceDescent
import Vav.Checker.Canonical
import Desc.Prepared

/-! Source-bound finite-family controls. Values are supplied to the pure consumer;
no native dependent response or success on a stopped branch is manufactured. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence.Descent.Examples

open Vav Vav.Indexed

@[simp] private theorem one_sub_one : 1#usize - 1#usize = ok 0#usize := by
  obtain ⟨value, actual, distance⟩ := spec_imp_exists
    (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : value = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using actual

attribute [local simp] Array.to_slice lift Slice.index_usize alloc.vec.Vec.deref

private def quotation (arity : Usize) (body : core.Term)
    (bound : (targetCanonicalBytes body).length ≤ Usize.max) : encoding.Quotation :=
  ⟨⟨arity, quoteTarget body⟩, ⟨arity, body⟩, ⟨targetCanonicalBytes body, bound⟩⟩

private def parity : encoding.Quotation := quotation 2#usize (.Parameter 0#usize) (by
  change 13 ≤ Usize.max; scalar_tac)

private def template : record.Program :=
  ⟨⟨quotation 1#usize (.Parameter 0#usize) (by change 13 ≤ Usize.max; scalar_tac), 0#usize, ⟨1#usize, 1#usize⟩⟩,
    ⟨1#usize, .Value ⟨1#usize, .Parameter 0#usize⟩ ⟨1#usize, .Parameter 0#usize⟩, 1#usize, 1#usize⟩⟩

private def paritySource : owned.sequence.Captured :=
  ⟨⟨⟨0#u8, ⟨.Append, .Constant false⟩,
    ⟨[⟨.Append, template, ⟨false, parity⟩⟩], by change 1 ≤ Usize.max; scalar_tac⟩⟩⟩,
    alloc.vec.Vec.new Bool⟩

private def emptySource (operation : owned.Operation) : owned.sequence.Captured :=
  ⟨⟨⟨0#u8, ⟨operation, .Constant false⟩, alloc.vec.Vec.new owned.sequence.Tail⟩⟩,
    alloc.vec.Vec.new Bool⟩

private def unusedCapture (bit : Bool) : owned.sequence.Captured :=
  ⟨⟨⟨1#u8, ⟨.Append, .Constant false⟩, alloc.vec.Vec.new owned.sequence.Tail⟩⟩,
    ⟨[bit], by change 1 ≤ Usize.max; scalar_tac⟩⟩

private def varying : Widths := ⟨2, 3⟩
private def parityProfile : Readout.Profile paritySource := ⟨[false], [true]⟩

private theorem parity_built : Readout.build paritySource = ok parityProfile := by
  simp [Readout.build, Readout.row, paritySource, parityProfile, parity, template, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate]

private theorem varying_checked : check parityProfile varying = true := by decide

private theorem quotation_valid (arity : Usize) (body : core.Term)
    (bound : (targetCanonicalBytes body).length ≤ Usize.max)
    (budget : (targetCanonicalBytes body).length ≤ 262144) :
    quote_encoding ⟨arity, body⟩ ⟨targetCanonicalBytes body, bound⟩ = ok (.Ok (quotation arity body bound)) :=
  (Vav.Quotation.construct_iff _ _ _).mpr
    ⟨Vav.Checker.validate_canonical _ _ _ rfl budget, rfl⟩

private def declaration : assignment.Declaration :=
  ⟨⟨⟨1#usize, .Parameter 0#usize⟩, alloc.vec.Vec.deref template.assignment.condition.bytes⟩,
    0#usize, ⟨1#usize, 1#usize⟩⟩

private theorem declaration_realized :
    Vav.AssignmentRealization.Realizes (.Parameter 0#usize) ⟨1, by decide⟩ declaration :=
  Vav.Quotation.realizes ⟨1#usize, .Parameter 0#usize⟩ _ (quotation 1#usize (.Parameter 0#usize) _)
    ⟨1, by decide⟩ rfl (by change 0 < 1; decide)
    (quotation_valid 1#usize (.Parameter 0#usize) _ (by change 13 ≤ 262144; decide)) _ rfl _ _
    ((Vav.AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩)

private def recordChecked : Desc.Vave.Record.Checked template ⟨false, parity⟩ where
  declaration := declaration
  view := rfl
  scope := ⟨1, by decide⟩
  realized := declaration_realized
  entry := .value (.param ⟨0, by decide⟩)
  body := ⟨rfl, .value _ _ _ (by simp [program.Program.lower, term.Term.lower, core.lower])
    (by change 0 < 1; decide) rfl (.parameter _ (by decide)), rfl, rfl,
    by decide, by decide, by decide⟩
  cases := ⟨false, .param ⟨0, by decide⟩⟩
  selector := ⟨rfl, rfl, .parameter _ (by decide),
    quotation_valid 2#usize (.Parameter 0#usize) _ (by change 13 ≤ 262144; decide)⟩

private theorem records_checked : RecordsChecked paritySource := by
  intro item member
  simp only [paritySource, List.mem_cons, List.mem_nil_iff, or_false] at member
  subst item
  exact ⟨recordChecked, (), rfl, fun slot => Fin.elim0 slot⟩

/-- The positive source crosses the real all-tail admission and capture operations. -/
theorem admitted_varying :
    owned.sequence.Program.admit paritySource.program.source 2#usize = ok (.Ok paritySource.program) ∧
    owned.sequence.Program.capture paritySource.program paritySource.captures = ok (.Ok paritySource) ∧
    checkSource paritySource varying = ok true := by
  refine ⟨(admission_iff _ _ _).mpr ?_, (capture_iff _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  · exact ⟨by change 2 ≤ 2; decide,
      by simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, paritySource, template], rfl⟩
  · simpa only [varying_checked] using checkSource_of_build paritySource varying parityProfile parity_built

/-- Distinct counts with one observation share a fibre, while the two observed widths vary. -/
theorem noninjective_varying :
    Readout.decode parityProfile 0 = Readout.decode parityProfile 2 ∧ (0 : Nat) ≠ 2 ∧
    stateWidth parityProfile varying (Readout.decode parityProfile 0) = 2 ∧
    stateWidth parityProfile varying (Readout.decode parityProfile 1) = 3 := by
  simp [Readout.decode, parityProfile, stateWidth, varying, Widths.at, Readout.odd]

theorem incompatible_collapse : checkSource (emptySource .Append) varying = ok false := by
  simp [checkSource, Readout.build, Readout.row, emptySource, check, varying]

/-- A zero-width certificate accepts but supplies no inhabitant to transport. -/
theorem empty_fibre :
    checkSource (emptySource .Append) ⟨0, 0⟩ = ok true ∧
    ¬ Nonempty (Fin (stateWidth (⟨[], []⟩ : Readout.Profile (emptySource .Append)) ⟨0, 0⟩
      (Readout.decode (⟨[], []⟩ : Readout.Profile (emptySource .Append)) 1))) := by
  simp [checkSource, Readout.build, Readout.row, emptySource, check, stateWidth, Widths.at]
  exact ⟨Fin.elim0⟩

/-- Concrete 0 -> 2 -> 4 transport retains the supplied slot under either association. -/
theorem coherent_value (value : Fin (varying.at (Readout.odd 0))) :
    reindex parityProfile varying varying_checked
        (show Readout.decode parityProfile 2 = Readout.decode parityProfile 4 by
          apply Fin.ext; simp [Readout.decode, parityProfile])
        (reindex parityProfile varying varying_checked
          (show Readout.decode parityProfile 0 = Readout.decode parityProfile 2 by
            apply Fin.ext; simp [Readout.decode, parityProfile]) value) =
      reindex parityProfile varying varying_checked
        (show Readout.decode parityProfile 0 = Readout.decode parityProfile 4 by
          apply Fin.ext; simp [Readout.decode, parityProfile]) value :=
  reindex_comp parityProfile varying varying_checked _ _ value

/-- Identical rows and decisions do not identify complete submitted operations. -/
theorem distinct_sources_same_rows :
    emptySource .Append ≠ emptySource .FaultAfterAppend ∧
    Readout.build (emptySource .Append) = ok ⟨[], []⟩ ∧
    Readout.build (emptySource .FaultAfterAppend) = ok ⟨[], []⟩ ∧
    checkSource (emptySource .Append) ⟨2, 2⟩ = ok true ∧
    checkSource (emptySource .FaultAfterAppend) ⟨2, 2⟩ = ok true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro same
    have := congrArg (fun source => source.program.source.first.operation) same
    simp [emptySource] at this
  all_goals simp [Readout.build, Readout.row, emptySource, checkSource, check]

/-- Unused capture values remain different source data despite coincident observation rows. -/
theorem distinct_captures_same_rows :
    unusedCapture false ≠ unusedCapture true ∧
    Readout.build (unusedCapture false) = ok ⟨[], []⟩ ∧
    Readout.build (unusedCapture true) = ok ⟨[], []⟩ ∧
    checkSource (unusedCapture false) ⟨2, 2⟩ = ok true ∧
    checkSource (unusedCapture true) ⟨2, 2⟩ = ok true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro same
    have := congrArg (fun source => source.captures.val) same
    simp [unusedCapture] at this
  all_goals simp [Readout.build, Readout.row, unusedCapture, checkSource, check]

theorem wrong_build_rejected :
    ¬ Readout.build (emptySource .Append) = ok ⟨[false], [true]⟩ := by
  simp [Readout.build, Readout.row, emptySource]

theorem failure_not_incompatibility (source : owned.sequence.Captured) (widths : Widths)
    (error : Error) (failed : Readout.build source = fail error) :
    checkSource source widths = fail error ∧ checkSource source widths ≠ ok false := by
  have actual := checkSource_failed source widths error failed
  exact ⟨actual, by simp [actual]⟩

/-- A real generated commit supplies the receipt and its actual snapshot; the payload stays supplied. -/
theorem actual_commit_value (native : desc.prepared.Prepared) (origin : Desc.Claim)
    (ready : Desc.Prepared.Ready native origin (Desc.Source.request .Append false))
    (state : desc.State) (snapshot : native.outcome.resource = some state)
    (tagged : native.outcome.tag = .Ok)
    (value : Fin (varying.at (Readout.odd state.prefix.val.length))) :
    let receipt := Desc.Prepared.retained native ready.bounds
    let prepared : Prepared := ⟨paritySource, Desc.Source.primitive .Append false,
      ⟨[⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩], by scalar_tac⟩⟩
    desc.prepared.Prepared.commit native = ok (receipt, { native with store := Desc.Prepared.committed native }) ∧
    receipt.outcome.tag = .Ok ∧
    Prepared.selected prepared 0#usize receipt = ok (Readout.odd state.prefix.val.length) ∧
    (descend parityProfile varying varying_checked state.prefix.val.length value).val = value.val := by
  dsimp only
  refine ⟨Desc.Prepared.commit_eq native ready.bounds, tagged, ?_, rfl⟩
  have observed := prepared_value
    (⟨paritySource, Desc.Source.primitive .Append false,
      ⟨[⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩], by scalar_tac⟩⟩ : Prepared)
    records_checked parityProfile parity_built varying varying_checked 0#usize
    (Desc.Prepared.retained native ready.bounds) state (by change 0 < 1; decide)
    snapshot (Readout.odd state.prefix.val.length) value
  apply observed.1.mpr
  cases bit : Readout.odd state.prefix.val.length <;>
    simp [Readout.out_decode, Readout.output, parityProfile, bit]

/-- Entered terminal receipts remain non-successful, so they cannot satisfy a success premise. -/
theorem stopped_no_success (prepared : Prepared) (history : List desc.prepared.Receipt)
    (execution : Execution) (ended : StoppedAt prepared history execution)
    (stopped : execution.stop ≠ .Completed) :
    ∃ prior last, history = prior ++ [last] ∧ last.outcome.tag ≠ .Ok := by
  obtain ⟨_, _, classified⟩ := ended
  cases tag : execution.stop with
  | Completed => exact False.elim (stopped tag)
  | Refused =>
    obtain ⟨prior, last, same, _, tagged⟩ := (show ∃ prior last, history = prior ++ [last] ∧
      (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Refusal from by
        simpa [tag] using classified)
    exact ⟨prior, last, same, by simp [tagged]⟩
  | Faulted =>
    obtain ⟨prior, last, same, _, tagged⟩ := (show ∃ prior last, history = prior ++ [last] ∧
      (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Fault from by
        simpa [tag] using classified)
    exact ⟨prior, last, same, by simp [tagged]⟩

end Minerva.Verification.Vave.Sequence.Descent.Examples

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.admitted_varying' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.admitted_varying

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.noninjective_varying' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.noninjective_varying

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.incompatible_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.incompatible_collapse

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.empty_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.empty_fibre

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.coherent_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.coherent_value

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.distinct_sources_same_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.distinct_sources_same_rows

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.distinct_captures_same_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.distinct_captures_same_rows

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.wrong_build_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.wrong_build_rejected

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.failure_not_incompatibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.failure_not_incompatibility

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.actual_commit_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.actual_commit_value

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Examples.stopped_no_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Examples.stopped_no_success
