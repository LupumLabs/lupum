import Minerva.Verification.Intuit.BoundaryFormula.Representation
import Intuit.Dense.ExclusionCertificate
import Intuit.Dense.SaturationReceipt

/-! Physical present slots compile in order; actual source checks make them sound. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Sources

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

abbrev Range (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (records : Records) : Prop :=
  ∀ i ∈ presentIndices records, i < 2 ^ (subject.observation.atoms.val + (Code subject checked).impCount)

noncomputable def compile {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (records : Records) (range : Range subject checked records) : List (Profile subject checked) :=
  (presentIndices records).attach.map fun i =>
    (StorageNumbering.signatureIndex (Code subject checked)).symm ⟨i.val, range i.val i.property⟩

theorem compile_indices {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (records : Records) (range : Range subject checked records) :
    profileIndices checked (compile checked records range) = presentIndices records := by
  simp [profileIndices, compile, List.map_map]

theorem compile_length {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (records : Records) (range : Range subject checked records) :
    (compile checked records range).length = (presentIndices records).length := by
  simp only [compile, List.length_map, List.length_attach]

theorem present_bound (records : Records) (i : Nat) (member : i ∈ presentIndices records) :
    i < (recordValues records).length :=
  List.mem_range.mp (List.mem_filter.mp member).1

theorem present_record (records : Records) (i : Nat) (member : i ∈ presentIndices records) :
    ∃ entry, (recordValues records).getD i none = some entry := by
  have present := (List.mem_filter.mp member).2
  cases value : (recordValues records).getD i none with
  | none => simp only [value, Option.isSome_none, Bool.false_eq_true] at present
  | some entry => exact ⟨entry, rfl⟩

theorem table_range {layout : dense.DenseLayout} (basis : Intuit.Dense.Exclusions.Basis layout)
    (table : Slice (Option dense.certificate.DenseExclusion))
    (length : table.val.length = layout.signatures.val) :
    Range layout.subject basis.checked (some table) := by
  intro i member
  have bound := present_bound (some table) i member
  change i < table.val.length at bound
  rw [length, basis.count] at bound
  exact bound

theorem table_excluded {layout : dense.DenseLayout} (basis : Intuit.Dense.Exclusions.Basis layout)
    (table : Slice (Option dense.certificate.DenseExclusion))
    (meaning : Intuit.Dense.Exclusions.TableMeaning basis table)
    (valid : Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table))
    (listed : List (Profile layout.subject basis.checked))
    (indices : profileIndices basis.checked listed = presentIndices (some table)) :
    BoundaryCircuit.Excluded (Intuit.Presentation.semantic basis.checked.observation)
      (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
      basis.code listed := by
  intro profile member completion world same
  have physical : (StorageNumbering.signatureIndex basis.code profile).val ∈ presentIndices (some table) := by
    rw [←indices]
    exact List.mem_map.mpr ⟨profile, member, rfl⟩
  have bounded := present_bound (some table) _ physical
  change (StorageNumbering.signatureIndex basis.code profile).val < table.val.length at bounded
  let source : Fin layout.signatures.val :=
    ⟨(StorageNumbering.signatureIndex basis.code profile).val, by rw [←meaning.length]; exact bounded⟩
  have coordinate : basis.index source = StorageNumbering.signatureIndex basis.code profile := Fin.ext rfl
  obtain ⟨raw, present⟩ := present_record (some table) _ physical
  change table.val.getD (StorageNumbering.signatureIndex basis.code profile).val none = some raw at present
  have representation : Intuit.Dense.Admission.ExclusionRepresents layout.subject basis.checked
      (table.val.getD source.val none)
      meaning.table[(StorageNumbering.signatureIndex basis.code profile).val] := by
    simpa only [coordinate] using meaning.represents source
  have lawful : Signature.Local basis.code profile := by
    rw [←same]
    exact BoundaryAssignment.actual_local _ _ _ completion world
  cases recorded : meaning.table[(StorageNumbering.signatureIndex basis.code profile).val] with
  | none =>
    rw [recorded] at representation
    change table.val.getD (StorageNumbering.signatureIndex basis.code profile).val none = none at representation
    rw [present] at representation
    cases representation
  | some entry =>
    have found : CertificateCheck.records basis.code meaning.table ⟨profile, lawful⟩ = some entry := recorded
    have absent := Signature.excluded_unrealizable basis.code completion.model _ valid
      ⟨profile, lawful⟩ entry found ⟨completion.embed world⟩
    rw [BoundaryAssignment.actual_profile] at same
    exact absent same

/-- Layout and certificate constructor returns supply the represented source table. -/
theorem admitted {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : intuit_dense_layout_extraction_root subject sizing = ok (.Ok layout))
    (excluded : Intuit.Dense.Admission.Exclusions) (reasons : Intuit.Dense.Admission.Reasons)
    (limits : error.Limits) (certificate : dense.certificate.DenseCertificate)
    (run : intuit_dense_certificate_extraction_root layout excluded reasons limits = ok (.Ok certificate)) :
    certificate.layout.subject = subject ∧ certificate.exclusions = excluded ∧ certificate.reasons = reasons ∧
      ∃ basis : Intuit.Dense.Exclusions.Basis certificate.layout,
      ∃ _ : Intuit.Dense.Exclusions.TableMeaning basis certificate.exclusions, True := by
  have dimensions := (Intuit.Dense.layout_sound subject sizing layout sized).1
  obtain ⟨retained, exclusions, reasons, tables⟩ :=
    Intuit.Dense.Admission.returned_tables layout excluded reasons limits certificate run
  have same : certificate.layout.subject = subject := by rw [retained, dimensions.retained]
  have certificateChecked : Intuit.Frontier.Query.Valid certificate.layout.subject := same ▸ checked
  have certificateSized : Intuit.Dense.Matches certificate.layout.subject certificate.layout := by
    rw [same, retained]
    exact dimensions
  let basis : Intuit.Dense.Exclusions.Basis certificate.layout := ⟨certificateChecked, certificateSized⟩
  exact ⟨same, exclusions, reasons, basis,
    Intuit.Dense.Exclusions.TableMeaning.admitted certificate basis tables, trivial⟩

/-- Actual exclusion validation supplies soundness without a completeness premise. -/
theorem validated (certificate : dense.certificate.DenseCertificate)
    (basis : Intuit.Dense.Exclusions.Basis certificate.layout)
    (meaning : Intuit.Dense.Exclusions.TableMeaning basis certificate.exclusions)
    (scratch after : Slice Bool) (limits : error.Limits) (receipt : dense.exclusions.DenseExclusions)
    (run : intuit_dense_validate_exclusions_extraction_root certificate scratch limits =
      ok (.Ok (some receipt), after)) :
    receipt.certificate = certificate ∧
      BoundaryCircuit.Excluded (Intuit.Presentation.semantic basis.checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel certificate.layout.subject.observation) basis.checked.observation.model)
        basis.code (compile basis.checked (some certificate.exclusions) (table_range basis _ meaning.length)) := by
  obtain ⟨retained, valid, _, _, _⟩ := Intuit.Dense.Exclusions.returned certificate basis meaning scratch after limits receipt run
  exact ⟨retained, table_excluded basis certificate.exclusions meaning valid _ (compile_indices ..)⟩

/-- Actual saturation supplies a represented sound table; settled completeness is not used. -/
theorem saturated {layout : dense.DenseLayout} (basis : Intuit.Dense.Exclusions.Basis layout)
    (storage after : Slice (Option dense.certificate.DenseExclusion)) (scratch values : Slice Bool)
    (limits : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (run : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    receipt.layout = layout ∧ ∃ meaning : Intuit.Dense.Exclusions.TableMeaning basis receipt.exclusions,
      Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table) ∧
      BoundaryCircuit.Excluded (Intuit.Presentation.semantic basis.checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
        basis.code (compile basis.checked (some receipt.exclusions) (table_range basis _ meaning.length)) := by
  obtain ⟨retained, length, state, _, represented, _, _, _⟩ :=
    (Intuit.Dense.Saturation.returned basis storage after scratch values limits receipt run).1
  let meaning : Intuit.Dense.Exclusions.TableMeaning basis receipt.exclusions :=
    ⟨CertificateCheck.exclusionTable basis.code state.records, length, represented.slots⟩
  have valid : Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table) := by
    simpa only [meaning, CertificateCheck.records_exclusionTable] using state.valid
  exact ⟨retained, meaning, valid,
    table_excluded basis receipt.exclusions meaning valid _ (compile_indices ..)⟩

end Minerva.Verification.Intuit.BoundaryFormula.Sources


/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.Range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.Range

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.compile

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.compile_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.compile_indices

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.compile_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.compile_length

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.present_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.present_bound

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.present_record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.present_record

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.table_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.table_range

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.table_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.table_excluded

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.admitted

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.validated

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Sources.saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Sources.saturated
