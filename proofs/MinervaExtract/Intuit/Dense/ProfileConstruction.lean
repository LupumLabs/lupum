import Intuit.Dense.ProfileMeaning

/-! The actual query, layout, assignment, reconstruction, profile and decoder roots compose. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result intuit

theorem absent_iff (rows : dense.reconstruct.DenseRows) (matched : Matches (subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (subject rows))
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (limits : error.Limits) :
    intuit_dense_profile_extraction_root rows world limits = ok (.Ok none) ↔
      firstFailure rows world limits = none ∧ (worlds rows).val ≤ world.val := by
  obtain ⟨result, actual, outcome⟩ := run rows matched checked storage world limits
  rw [actual]
  cases result with
  | Err refusal =>
    have failed : firstFailure rows world limits = some refusal := outcome
    constructor
    · intro impossible; cases impossible
    · rintro ⟨ready, _⟩
      rw [failed] at ready
      cases ready
  | Ok signature =>
    cases signature with
    | none => exact ⟨fun _ => outcome, fun _ => rfl⟩
    | some signature =>
      have inside : ¬(worlds rows).val ≤ world.val := not_le_of_gt outcome.2.1
      constructor
      · intro impossible; cases impossible
      · rintro ⟨_, outside⟩
        exact False.elim (inside outside)

theorem round_trip_available (rows : dense.reconstruct.DenseRows)
    (valid : Access.ValidAssignment rows.assignment) (checked : Frontier.Query.Valid (subject rows))
    (scratch after : Slice Bool) (reconstructionLimits : error.Limits)
    (reconstructed : dense.reconstruct.DenseAssignment.reconstruct rows.assignment scratch reconstructionLimits = ok (.Ok rows, after))
    (world : Std.Usize) (profileLimits : error.Limits)
    (ready : firstFailure rows world profileLimits = none) (inside : world.val < (worlds rows).val)
    (decodeScratch : Slice Bool) (decodeLimits : error.Limits)
    (decodeReady : InputsReady (subject rows) decodeLimits)
    (capacity : (dag rows).nodes.val.length ≤ decodeScratch.val.length)
    (allowance : (dag rows).nodes.val.length ≤ decodeLimits.work.val) :
    ∃ signature decoded decodeAfter,
      intuit_dense_profile_extraction_root rows world profileLimits = ok (.Ok (some signature)) ∧
      intuit_dense_decode_extraction_root signature decodeScratch decodeLimits = ok (.Ok decoded, decodeAfter) ∧
      decoded.signature = signature ∧
      ∀ node, node < (dag rows).nodes.val.length → decoded.values.val.getD node false =
        rows.values.val.getD (node * (worlds rows).val + world.val) false := by
  have length := (Reconstruct.returned_semantic rows.assignment valid checked scratch after
    reconstructionLimits rows reconstructed).2.1
  have storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length := by
    rw [length, checked.query.cells]
  obtain ⟨signature, profiled⟩ := (accept_iff rows valid.1 checked storage world profileLimits).mpr ⟨ready, inside⟩
  obtain ⟨_, _, view⟩ := returned rows valid.1 checked storage world profileLimits signature profiled
  rcases signature with ⟨signatureLayout, index⟩
  have sameLayout : signatureLayout = rows.assignment.layout := view.layout
  subst signatureLayout
  obtain ⟨decoded, decodeAfter, decodedRun⟩ :=
    (Decode.accept_iff ⟨rows.assignment.layout, index⟩ view.valid checked decodeScratch decodeLimits).mpr
      ⟨decodeReady, capacity, allowance⟩
  refine ⟨⟨rows.assignment.layout, index⟩, decoded, decodeAfter, profiled, decodedRun, ?_, ?_⟩
  · exact (Decode.returned_semantic _ view.valid checked decodeScratch decodeAfter decodeLimits decoded decodedRun).1
  · exact decode_round_trip rows valid checked scratch after reconstructionLimits reconstructed world index
      profileLimits profiled decodeScratch decodeAfter decodeLimits decoded decodedRun

theorem constructed (P : presentation.Presentation) (valid : Intuit.Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (queryWorld : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F queryWorld = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (admitted : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (index : Std.Usize) (selected : dense.access.DenseAssignment)
    (chosen : dense.access.DenseLayout.assignment layout index = ok (some selected))
    (scratch after : Slice Bool) (reconstructionLimits : error.Limits) (rows : dense.reconstruct.DenseRows)
    (reconstructed : intuit_dense_reconstruct_extraction_root selected scratch reconstructionLimits = ok (.Ok rows, after))
    (world : Std.Usize) (profileLimits : error.Limits) (signature : dense.access.DenseSignature)
    (profiled : intuit_dense_profile_extraction_root rows world profileLimits = ok (.Ok (some signature)))
    (decodeScratch decodeAfter : Slice Bool) (decodeLimits : error.Limits) (decoded : dense.decode.DenseValues)
    (decodedRun : intuit_dense_decode_extraction_root signature decodeScratch decodeLimits = ok (.Ok decoded, decodeAfter)) :
    selected.layout.subject = Q ∧ selected.index = index ∧ rows.assignment = selected ∧
      signature.layout = selected.layout ∧ decoded.signature = signature ∧
      ∀ node, node < (dag rows).nodes.val.length → decoded.values.val.getD node false =
        rows.values.val.getD (node * (worlds rows).val + world.val) false := by
  obtain ⟨_, _, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty queryWorld Q queried
  obtain ⟨retained, numberedAssignment, assignmentValid⟩ :=
    Access.constructed_assignment Q sizing layout admitted index selected chosen
  have selectedChecked : Frontier.Query.Valid selected.layout.subject := retained ▸ checked
  rw [Reconstruct.extraction_root] at reconstructed
  obtain ⟨same, length, _, _⟩ := Reconstruct.returned_semantic selected assignmentValid selectedChecked scratch after
    reconstructionLimits rows reconstructed
  subst selected
  have storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length := by
    rw [length, selectedChecked.query.cells]
  obtain ⟨_, _, view⟩ := returned rows assignmentValid.1 selectedChecked storage world profileLimits signature profiled
  rcases signature with ⟨signatureLayout, signatureIndex⟩
  have sameLayout : signatureLayout = rows.assignment.layout := view.layout
  subst signatureLayout
  rw [Decode.extraction_root] at decodedRun
  have decodedIdentity := (Decode.returned_semantic _ view.valid selectedChecked decodeScratch decodeAfter
    decodeLimits decoded decodedRun).1
  exact ⟨retained, numberedAssignment, rfl, rfl, decodedIdentity,
    decode_round_trip rows assignmentValid selectedChecked scratch after reconstructionLimits reconstructed
      world signatureIndex profileLimits profiled decodeScratch decodeAfter decodeLimits decoded decodedRun⟩

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.absent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.absent_iff

/-- info: 'Intuit.Dense.Profile.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.constructed

/-- info: 'Intuit.Dense.Profile.round_trip_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.round_trip_available
