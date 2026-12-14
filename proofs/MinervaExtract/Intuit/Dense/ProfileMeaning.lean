import Intuit.Dense.Profile
import Intuit.Dense.Decode

/-! Numbering and decoding recover the actual reconstructed profile, without realizability. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def rowProfile (rows : dense.reconstruct.DenseRows) (checked : Frontier.Query.Valid (subject rows))
    (world : Std.Usize) : Signature (subject rows).observation.atoms.val (BoundaryCoverage.program (subject rows) checked) :=
  ⟨fun atom => Intuit.Model.value (subject rows).query.model world.val atom.val,
    fun i => rows.values.val.getD
      (((BoundaryCoverage.program (subject rows) checked).implicationAt i).position.val * (worlds rows).val + world.val) false⟩

theorem numbered (rows : dense.reconstruct.DenseRows) (checked : Frontier.Query.Valid (subject rows))
    (world index : Std.Usize) (view : View rows world ⟨rows.assignment.layout, index⟩) :
    ((StorageNumbering.signatureIndex (BoundaryCoverage.program (subject rows) checked)).symm
      (Access.signatureIndex ⟨rows.assignment.layout, index⟩ view.valid checked)) = rowProfile rows checked world := by
  apply Prod.ext
  · funext atom
    rw [StorageNumbering.signature_atom]
    apply view.atoms atom.val
    rw [(Frontier.Check.subject (subject rows) checked).vocabulary]
    exact atom.isLt
  · funext i
    rw [Ordinal.signature_implication_scan]
    apply view.implications _ ((BoundaryCoverage.program (subject rows) checked).implicationAt i).position.isLt
    obtain ⟨left, right, entry, _, _⟩ := program_operands (dag rows).nodes
      (Frontier.Check.subject (subject rows) checked).nodes _ le_rfl i
    rw [entry]
    rfl

theorem reconstructed_profile (rows : dense.reconstruct.DenseRows)
    (valid : Access.ValidAssignment rows.assignment) (checked : Frontier.Query.Valid (subject rows))
    (scratch after : Slice Bool) (limits : error.Limits)
    (reconstructed : dense.reconstruct.DenseAssignment.reconstruct rows.assignment scratch limits = ok (.Ok rows, after))
    (world : Fin (Reconstruct.frame rows.assignment).worlds.val) (raw : Std.Usize) (position : raw.val = world.val) :
    rowProfile rows checked raw = BoundaryAssignment.profile (Intuit.Presentation.semantic checked.observation)
      (Reconstruct.interpretation rows.assignment checked) (BoundaryCoverage.program (subject rows) checked)
      ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
        (BoundaryCoverage.program (subject rows) checked)).symm (Access.assignmentIndex rows.assignment valid checked)) world := by
  obtain ⟨_, _, _, values⟩ := Reconstruct.returned_semantic rows.assignment valid checked scratch after limits rows reconstructed
  apply Prod.ext
  · funext atom
    simp only [rowProfile, BoundaryAssignment.profile, Reconstruct.interpretation, Intuit.Model.semantic,
      Intuit.Model.value, checked.model, Intuit.Presentation.rawModel, position]
  · funext i
    change rows.values.val.getD
      (((BoundaryCoverage.program (subject rows) checked).implicationAt i).position.val * (worlds rows).val + raw.val) false = _
    simpa only [worlds, checked.model, Intuit.Presentation.rawModel, position,
      BoundaryAssignment.profile, Program.encode, Reconstruct.frame] using
      values ((BoundaryCoverage.program (subject rows) checked).implicationAt i).position world

theorem returned (rows : dense.reconstruct.DenseRows) (matched : Matches (subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (subject rows))
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (limits : error.Limits) (signature : dense.access.DenseSignature)
    (profiled : intuit_dense_profile_extraction_root rows world limits = ok (.Ok (some signature))) :
    firstFailure rows world limits = none ∧ world.val < (worlds rows).val ∧ View rows world signature := by
  obtain ⟨result, actual, outcome⟩ := run rows matched checked storage world limits
  rw [profiled] at actual
  cases actual
  exact outcome

theorem accept_iff (rows : dense.reconstruct.DenseRows) (matched : Matches (subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (subject rows))
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (limits : error.Limits) :
    (∃ signature, intuit_dense_profile_extraction_root rows world limits = ok (.Ok (some signature))) ↔
      firstFailure rows world limits = none ∧ world.val < (worlds rows).val := by
  constructor
  · rintro ⟨signature, profiled⟩
    obtain ⟨ready, inside, _⟩ := returned rows matched checked storage world limits signature profiled
    exact ⟨ready, inside⟩
  · rintro ⟨ready, inside⟩
    obtain ⟨result, actual, outcome⟩ := run rows matched checked storage world limits
    cases result with
    | Err refusal => rw [Outcome, ready] at outcome; cases outcome
    | Ok signature =>
      cases signature with
      | none => exact False.elim ((not_le_of_gt inside) outcome.2)
      | some signature => exact ⟨signature, actual⟩

theorem decode_round_trip (rows : dense.reconstruct.DenseRows)
    (valid : Access.ValidAssignment rows.assignment) (checked : Frontier.Query.Valid (subject rows))
    (scratch after : Slice Bool) (reconstructionLimits : error.Limits)
    (reconstructed : dense.reconstruct.DenseAssignment.reconstruct rows.assignment scratch reconstructionLimits = ok (.Ok rows, after))
    (world index : Std.Usize) (profileLimits : error.Limits)
    (profiled : intuit_dense_profile_extraction_root rows world profileLimits =
      ok (.Ok (some ⟨rows.assignment.layout, index⟩)))
    (decodeScratch decodeAfter : Slice Bool) (decodeLimits : error.Limits) (decoded : dense.decode.DenseValues)
    (decodedRun : dense.decode.DenseSignature.decode ⟨rows.assignment.layout, index⟩ decodeScratch decodeLimits =
      ok (.Ok decoded, decodeAfter)) :
    ∀ node, node < (dag rows).nodes.val.length → decoded.values.val.getD node false =
      rows.values.val.getD (node * (worlds rows).val + world.val) false := by
  obtain ⟨_, length, _, rowValues⟩ := Reconstruct.returned_semantic rows.assignment valid checked scratch after
    reconstructionLimits rows reconstructed
  have storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length := by
    rw [length, checked.query.cells]
  obtain ⟨_, inside, view⟩ := returned rows valid.1 checked storage world profileLimits _ profiled
  let worldIndex : Fin (Reconstruct.frame rows.assignment).worlds.val :=
    ⟨world.val, by simpa only [worlds, checked.model, Intuit.Presentation.rawModel] using inside⟩
  have encoded := numbered rows checked world index view
  have profile := reconstructed_profile rows valid checked scratch after reconstructionLimits reconstructed worldIndex world rfl
  obtain ⟨_, _, decodedValues⟩ := Decode.returned_semantic ⟨rows.assignment.layout, index⟩ view.valid checked
    decodeScratch decodeAfter decodeLimits decoded decodedRun
  intro node bounded
  let i : Fin (dag rows).nodes.val.length := ⟨node, bounded⟩
  rw [decodedValues i, encoded, profile, BoundaryAssignment.profile_values]
  simpa only [worlds, checked.model, Intuit.Presentation.rawModel, Reconstruct.frame] using (rowValues i worldIndex).symm

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.rowProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.rowProfile

/-- info: 'Intuit.Dense.Profile.numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.numbered

/-- info: 'Intuit.Dense.Profile.reconstructed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.reconstructed_profile

/-- info: 'Intuit.Dense.Profile.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.returned

/-- info: 'Intuit.Dense.Profile.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.accept_iff

/-- info: 'Intuit.Dense.Profile.decode_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.decode_round_trip
