import Minerva.Verification.Intuit.BoundaryFormula.Writer
import Minerva.Verification.Intuit.BoundaryFormula.Certify
import Minerva.Verification.Intuit.BoundaryFormula.Semantics
import Minerva.Verification.Intuit.BoundaryFormula.Sources

/-! Captured writer and certifier returns establish the selected universal claim. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Contract

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

abbrev Excluded (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (listed : List (Profile subject checked)) : Prop :=
  BoundaryCircuit.Excluded (Intuit.Presentation.semantic checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
    (Code subject checked) listed

abbrev Selected (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) : Prop :=
  ∀ C : Completion (Intuit.Frontier.exploration checked.observation),
    (request claim).claim.Holds C.model ⟨C.embed (Intuit.BoundaryCoverage.point subject checked)⟩
      (Intuit.Evaluation.rootFormula (Intuit.Frontier.Check.subject subject checked))

def ConclusionOutcome (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (self : dense.boundary.BoundaryFormula)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (output : core.result.Result dense.boundary.BoundaryConclusion dense.boundary.BoundaryError ×
      dense.boundary.BoundaryScratch × dense.boundary.BoundaryScratch × dense.boundary.BoundaryScratch) : Prop :=
  Certify.Outcome self proof assumptions scratch limits output ∧
    match output.1 with
    | .Err _ => True
    | .Ok _ => Selected subject checked claim

private theorem universal {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {claim : dense.universal.DenseClaim}
    {records : Records} {listed : List (Profile subject checked)}
    {before after : Slice formula.Node} {result : dense.boundary.BoundaryFormula}
    (written : Written subject checked claim records listed before after result)
    (excluded : Excluded subject checked listed)
    (unsatisfiable : ¬∃ values, CNF.Satisfies (Intuit.Cnf.asserted result.formula) values) :
    Selected subject checked claim := by
  intro completion
  exact BoundaryCircuit.unsatisfiable_universal _ _ _ _ _ _ _ excluded
    (Semantics.native_unsatisfiable written unsatisfiable) completion

private theorem certify {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {claim : dense.universal.DenseClaim}
    {records : Records} {listed : List (Profile subject checked)}
    {before after : Slice formula.Node} {result : dense.boundary.BoundaryFormula}
    (written : Written subject checked claim records listed before after result)
    (excluded : Excluded subject checked listed)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits) :
    ∃ output, intuit_boundary_certify_extraction_root result proof assumptions scratch limits = ok output ∧
      ConclusionOutcome subject checked claim result proof assumptions scratch limits output := by
  obtain ⟨⟨answer, encoding, assignment, trail⟩, run, frames, outcome⟩ :=
    Certify.root result proof assumptions scratch limits written.valid
      (by have := written.nonempty; omega) written.bitsEq
  cases answer with
  | Err failure => exact ⟨_, run, ⟨frames, outcome⟩, trivial⟩
  | Ok conclusion =>
    change Certify.Success result proof assumptions scratch limits conclusion encoding assignment trail at outcome
    have retained := outcome
    obtain ⟨_, _, _, _, _, _, _, _, unsatisfiable⟩ := outcome
    exact ⟨_, run, ⟨frames, retained⟩, universal written excluded unsatisfiable⟩

/-- Total actual plain writing followed by total actual certification. -/
theorem plain {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    ∃ pair, intuit_boundary_formula_extraction_root subject claim storage writing = ok pair ∧
      Writer.Outcome subject checked claim none [] storage writing pair ∧
      match pair.1 with
      | .Err _ => True
      | .Ok result => ∃ output,
          intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
          ConclusionOutcome subject checked claim result proof assumptions scratch checking output := by
  obtain ⟨⟨answer, after⟩, run, outcome⟩ := Writer.plain checked claim storage writing
  cases answer with
  | Err refusal => exact ⟨_, run, outcome, trivial⟩
  | Ok result =>
    refine ⟨_, run, outcome, ?_⟩
    exact certify outcome.2 (by intro profile member; cases member) proof assumptions scratch checking

/-- Successful public native returns retain the original subject and selected claim. -/
theorem plain_returned {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage after : Slice formula.Node) (writing : error.Limits)
    (result : dense.boundary.BoundaryFormula)
    (written : intuit_boundary_formula_extraction_root subject claim storage writing = ok (.Ok result, after))
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits)
    (conclusion : dense.boundary.BoundaryConclusion) (encoding assignment trail : dense.boundary.BoundaryScratch)
    (accepted : intuit_boundary_certify_extraction_root result proof assumptions scratch checking =
      ok (.Ok conclusion, encoding, assignment, trail)) :
    Written subject checked claim none [] storage after result ∧
      Certify.ScratchFrames result scratch encoding assignment trail ∧
      Certify.Success result proof assumptions scratch checking conclusion encoding assignment trail ∧
      conclusion.subject = subject ∧ conclusion.claim = claim ∧ conclusion.records.val = 0 ∧
      Selected subject checked claim := by
  obtain ⟨_, exactWrite⟩ := Writer.plain_returned checked claim storage after writing result written
  obtain ⟨frames, success⟩ := Certify.returned result proof assumptions scratch checking exactWrite.valid
    (by have := exactWrite.nonempty; omega) exactWrite.bitsEq conclusion encoding assignment trail accepted
  have retained := success
  obtain ⟨subjectEq, claimEq, recordsEq, _, _, _, _, _, unsatisfiable⟩ := success
  refine ⟨exactWrite, frames, retained, subjectEq.trans exactWrite.subjectEq,
    claimEq.trans exactWrite.claimEq, ?_, ?_⟩
  · rw [recordsEq, exactWrite.recordsEq]
    rfl
  · exact universal exactWrite (by intro profile member; cases member) unsatisfiable

/-- Actual query construction supplies the native subject validity used by the pipeline. -/
theorem constructed_plain (presentation : presentation.Presentation) (valid : Intuit.Presentation.Valid presentation)
    (dag : formula.Formula) (nodes : Intuit.Formula.Valid dag.atoms.val dag.nodes)
    (nonempty : dag.nodes.val.length ≠ 0) (world : Std.Usize) (subject : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query presentation dag world = ok (.Ok subject))
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    ∃ checked : Intuit.Frontier.Query.Valid subject,
      subject.observation = presentation ∧
      Intuit.Query.Matches (Intuit.Presentation.rawModel presentation) dag world subject.query ∧
      ∃ pair, intuit_boundary_formula_extraction_root subject claim storage writing = ok pair ∧
        Writer.Outcome subject checked claim none [] storage writing pair ∧
        match pair.1 with
        | .Err _ => True
        | .Ok result => ∃ output,
            intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
            ConclusionOutcome subject checked claim result proof assumptions scratch checking output := by
  obtain ⟨retained, matched, checked⟩ := Intuit.Frontier.Query.valid_of_construction
    presentation valid dag nodes nonempty world subject queried
  exact ⟨checked, retained, matched, plain checked claim storage writing proof assumptions scratch checking⟩

/-- An actual validation return supplies the sound source used by the native writer. -/
theorem validated (certificate : dense.certificate.DenseCertificate)
    (basis : Intuit.Dense.Exclusions.Basis certificate.layout)
    (meaning : Intuit.Dense.Exclusions.TableMeaning basis certificate.exclusions)
    (sourceScratch sourceAfter : Slice Bool) (validation : error.Limits)
    (receipt : dense.exclusions.DenseExclusions)
    (validated : intuit_dense_validate_exclusions_extraction_root certificate sourceScratch validation =
      ok (.Ok (some receipt), sourceAfter))
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    receipt.certificate = certificate ∧
      let listed := Sources.compile basis.checked (some certificate.exclusions) (Sources.table_range basis _ meaning.length)
      ∃ pair, intuit_boundary_validated_formula_extraction_root receipt claim storage writing = ok pair ∧
        Writer.Outcome certificate.layout.subject basis.checked claim (some certificate.exclusions) listed storage writing pair ∧
        match pair.1 with
        | .Err _ => True
        | .Ok result => ∃ output,
            intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
            ConclusionOutcome certificate.layout.subject basis.checked claim result proof assumptions scratch checking output := by
  obtain ⟨retained, excluded⟩ := Sources.validated certificate basis meaning sourceScratch sourceAfter validation receipt validated
  refine ⟨retained, ?_⟩
  dsimp only
  cases retained
  obtain ⟨⟨answer, after⟩, actual, outcome⟩ := Writer.validated receipt basis.checked claim _
    (Sources.compile_indices ..) (Intuit.Dense.Access.signature_width_bound basis.sized) storage writing
  cases answer with
  | Err refusal => exact ⟨_, actual, outcome, trivial⟩
  | Ok result => exact ⟨_, actual, outcome, certify outcome.2 excluded proof assumptions scratch checking⟩

/-- An actual saturation return supplies sound present slots without requiring completeness. -/
theorem saturated {layout : dense.DenseLayout} (basis : Intuit.Dense.Exclusions.Basis layout)
    (sourceStorage sourceAfter : Slice (Option dense.certificate.DenseExclusion))
    (sourceScratch sourceValues : Slice Bool) (saturation : error.Limits)
    (receipt : dense.saturation.DenseSaturation)
    (saturated : intuit_dense_saturate_extraction_root layout sourceStorage sourceScratch saturation =
      ok (.Ok receipt, sourceAfter, sourceValues))
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    receipt.layout = layout ∧
      ∃ meaning : Intuit.Dense.Exclusions.TableMeaning basis receipt.exclusions,
      let listed := Sources.compile basis.checked (some receipt.exclusions) (Sources.table_range basis _ meaning.length)
      ∃ pair, intuit_boundary_settled_formula_extraction_root receipt claim storage writing = ok pair ∧
        Writer.Outcome layout.subject basis.checked claim (some receipt.exclusions) listed storage writing pair ∧
        match pair.1 with
        | .Err _ => True
        | .Ok result => ∃ output,
            intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
            ConclusionOutcome layout.subject basis.checked claim result proof assumptions scratch checking output := by
  obtain ⟨retained, meaning, _, excluded⟩ :=
    Sources.saturated basis sourceStorage sourceAfter sourceScratch sourceValues saturation receipt saturated
  refine ⟨retained, meaning, ?_⟩
  dsimp only
  cases retained
  obtain ⟨⟨answer, after⟩, actual, outcome⟩ := Writer.settled receipt basis.checked claim _
    (Sources.compile_indices ..) (Intuit.Dense.Access.signature_width_bound basis.sized) storage writing
  cases answer with
  | Err refusal => exact ⟨_, actual, outcome, trivial⟩
  | Ok result => exact ⟨_, actual, outcome, certify outcome.2 excluded proof assumptions scratch checking⟩

private theorem returned {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {claim : dense.universal.DenseClaim}
    {records : Records} {listed : List (Profile subject checked)}
    {before after : Slice formula.Node} {result : dense.boundary.BoundaryFormula}
    (written : Written subject checked claim records listed before after result)
    (excluded : Excluded subject checked listed)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits)
    (conclusion : dense.boundary.BoundaryConclusion) (encoding assignment trail : dense.boundary.BoundaryScratch)
    (accepted : intuit_boundary_certify_extraction_root result proof assumptions scratch checking =
      ok (.Ok conclusion, encoding, assignment, trail)) :
    Certify.ScratchFrames result scratch encoding assignment trail ∧
      Certify.Success result proof assumptions scratch checking conclusion encoding assignment trail ∧
      conclusion.subject = subject ∧ conclusion.claim = claim ∧ conclusion.records.val = listed.length ∧
      Selected subject checked claim := by
  obtain ⟨frames, success⟩ := Certify.returned result proof assumptions scratch checking written.valid
    (by have := written.nonempty; omega) written.bitsEq conclusion encoding assignment trail accepted
  have retained := success
  obtain ⟨subjectEq, claimEq, recordsEq, _, _, _, _, _, unsatisfiable⟩ := success
  exact ⟨frames, retained, subjectEq.trans written.subjectEq, claimEq.trans written.claimEq,
    by rw [recordsEq, written.recordsEq], universal written excluded unsatisfiable⟩

theorem validated_returned (certificate : dense.certificate.DenseCertificate)
    (basis : Intuit.Dense.Exclusions.Basis certificate.layout)
    (meaning : Intuit.Dense.Exclusions.TableMeaning basis certificate.exclusions)
    (sourceScratch sourceAfter : Slice Bool) (validation : error.Limits)
    (receipt : dense.exclusions.DenseExclusions)
    (validated : intuit_dense_validate_exclusions_extraction_root certificate sourceScratch validation =
      ok (.Ok (some receipt), sourceAfter))
    (claim : dense.universal.DenseClaim) (storage after : Slice formula.Node) (writing : error.Limits)
    (result : dense.boundary.BoundaryFormula)
    (wrote : intuit_boundary_validated_formula_extraction_root receipt claim storage writing = ok (.Ok result, after))
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits)
    (conclusion : dense.boundary.BoundaryConclusion) (encoding assignment trail : dense.boundary.BoundaryScratch)
    (accepted : intuit_boundary_certify_extraction_root result proof assumptions scratch checking =
      ok (.Ok conclusion, encoding, assignment, trail)) :
    let listed := Sources.compile basis.checked (some certificate.exclusions) (Sources.table_range basis _ meaning.length)
    Written certificate.layout.subject basis.checked claim (some certificate.exclusions) listed storage after result ∧
      Certify.ScratchFrames result scratch encoding assignment trail ∧
      Certify.Success result proof assumptions scratch checking conclusion encoding assignment trail ∧
      conclusion.subject = certificate.layout.subject ∧ conclusion.claim = claim ∧
      conclusion.records.val = listed.length ∧ Selected certificate.layout.subject basis.checked claim := by
  obtain ⟨retained, excluded⟩ := Sources.validated certificate basis meaning sourceScratch sourceAfter validation receipt validated
  dsimp only
  cases retained
  obtain ⟨_, exactWrite⟩ := Writer.some_returned basis.checked claim _ receipt.certificate.exclusions
    (Sources.compile_indices ..) (Intuit.Dense.Access.signature_width_bound basis.sized) storage after writing result wrote
  exact ⟨exactWrite, returned exactWrite excluded proof assumptions scratch checking conclusion encoding assignment trail accepted⟩

theorem saturated_returned {layout : dense.DenseLayout} (basis : Intuit.Dense.Exclusions.Basis layout)
    (sourceStorage sourceAfter : Slice (Option dense.certificate.DenseExclusion))
    (sourceScratch sourceValues : Slice Bool) (saturation : error.Limits)
    (receipt : dense.saturation.DenseSaturation)
    (saturated : intuit_dense_saturate_extraction_root layout sourceStorage sourceScratch saturation =
      ok (.Ok receipt, sourceAfter, sourceValues))
    (claim : dense.universal.DenseClaim) (storage after : Slice formula.Node) (writing : error.Limits)
    (result : dense.boundary.BoundaryFormula)
    (wrote : intuit_boundary_settled_formula_extraction_root receipt claim storage writing = ok (.Ok result, after))
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits)
    (conclusion : dense.boundary.BoundaryConclusion) (encoding assignment trail : dense.boundary.BoundaryScratch)
    (accepted : intuit_boundary_certify_extraction_root result proof assumptions scratch checking =
      ok (.Ok conclusion, encoding, assignment, trail)) :
    ∃ meaning : Intuit.Dense.Exclusions.TableMeaning basis receipt.exclusions,
    let listed := Sources.compile basis.checked (some receipt.exclusions) (Sources.table_range basis _ meaning.length)
    Written layout.subject basis.checked claim (some receipt.exclusions) listed storage after result ∧
      Certify.ScratchFrames result scratch encoding assignment trail ∧
      Certify.Success result proof assumptions scratch checking conclusion encoding assignment trail ∧
      conclusion.subject = layout.subject ∧ conclusion.claim = claim ∧ conclusion.records.val = listed.length ∧
      Selected layout.subject basis.checked claim := by
  obtain ⟨retained, meaning, _, excluded⟩ :=
    Sources.saturated basis sourceStorage sourceAfter sourceScratch sourceValues saturation receipt saturated
  refine ⟨meaning, ?_⟩
  dsimp only
  cases retained
  obtain ⟨_, exactWrite⟩ := Writer.some_returned basis.checked claim _ receipt.exclusions
    (Sources.compile_indices ..) (Intuit.Dense.Access.signature_width_bound basis.sized) storage after writing result wrote
  exact ⟨exactWrite, returned exactWrite excluded proof assumptions scratch checking conclusion encoding assignment trail accepted⟩

/-- Actual query, layout, admission and validation traces feed the complete native path. -/
theorem constructed_validated (presentation : presentation.Presentation) (valid : Intuit.Presentation.Valid presentation)
    (dag : formula.Formula) (nodes : Intuit.Formula.Valid dag.atoms.val dag.nodes)
    (nonempty : dag.nodes.val.length ≠ 0) (world : Std.Usize) (subject : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query presentation dag world = ok (.Ok subject))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : intuit_dense_layout_extraction_root subject sizing = ok (.Ok layout))
    (excluded : Intuit.Dense.Admission.Exclusions) (reasons : Intuit.Dense.Admission.Reasons)
    (admission : error.Limits) (certificate : dense.certificate.DenseCertificate)
    (admitted : intuit_dense_certificate_extraction_root layout excluded reasons admission = ok (.Ok certificate))
    (sourceScratch sourceAfter : Slice Bool) (validation : error.Limits) (receipt : dense.exclusions.DenseExclusions)
    (validated : intuit_dense_validate_exclusions_extraction_root certificate sourceScratch validation =
      ok (.Ok (some receipt), sourceAfter))
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    receipt.certificate = certificate ∧ certificate.layout.subject = subject ∧
      certificate.exclusions = excluded ∧ certificate.reasons = reasons ∧
      ∃ basis : Intuit.Dense.Exclusions.Basis certificate.layout,
      ∃ meaning : Intuit.Dense.Exclusions.TableMeaning basis certificate.exclusions,
      let listed := Sources.compile basis.checked (some certificate.exclusions) (Sources.table_range basis _ meaning.length)
      ∃ pair, intuit_boundary_validated_formula_extraction_root receipt claim storage writing = ok pair ∧
        Writer.Outcome certificate.layout.subject basis.checked claim (some certificate.exclusions) listed storage writing pair ∧
        match pair.1 with
        | .Err _ => True
        | .Ok result => ∃ output,
            intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
            ConclusionOutcome certificate.layout.subject basis.checked claim result proof assumptions scratch checking output := by
  obtain ⟨_, _, checked⟩ := Intuit.Frontier.Query.valid_of_construction presentation valid dag nodes nonempty world subject queried
  obtain ⟨subjectEq, excludedEq, reasonsEq, basis, meaning, _⟩ :=
    Sources.admitted checked sizing layout sized excluded reasons admission certificate admitted
  obtain ⟨retained, pipeline⟩ := Contract.validated certificate basis meaning sourceScratch sourceAfter validation receipt validated
    claim storage writing proof assumptions scratch checking
  exact ⟨retained, subjectEq, excludedEq, reasonsEq, basis, meaning, pipeline⟩

/-- Actual query, layout and saturation traces feed the complete native path. -/
theorem constructed_saturated (presentation : presentation.Presentation) (valid : Intuit.Presentation.Valid presentation)
    (dag : formula.Formula) (nodes : Intuit.Formula.Valid dag.atoms.val dag.nodes)
    (nonempty : dag.nodes.val.length ≠ 0) (world : Std.Usize) (subject : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query presentation dag world = ok (.Ok subject))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : intuit_dense_layout_extraction_root subject sizing = ok (.Ok layout))
    (sourceStorage sourceAfter : Slice (Option dense.certificate.DenseExclusion))
    (sourceScratch sourceValues : Slice Bool) (saturation : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (saturated : intuit_dense_saturate_extraction_root layout sourceStorage sourceScratch saturation =
      ok (.Ok receipt, sourceAfter, sourceValues))
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (writing : error.Limits)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (scratch : dense.boundary.BoundaryScratch) (checking : error.Limits) :
    receipt.layout.subject = subject ∧
      ∃ basis : Intuit.Dense.Exclusions.Basis layout,
      ∃ meaning : Intuit.Dense.Exclusions.TableMeaning basis receipt.exclusions,
      let listed := Sources.compile basis.checked (some receipt.exclusions) (Sources.table_range basis _ meaning.length)
      ∃ pair, intuit_boundary_settled_formula_extraction_root receipt claim storage writing = ok pair ∧
        Writer.Outcome layout.subject basis.checked claim (some receipt.exclusions) listed storage writing pair ∧
        match pair.1 with
        | .Err _ => True
        | .Ok result => ∃ output,
            intuit_boundary_certify_extraction_root result proof assumptions scratch checking = ok output ∧
            ConclusionOutcome layout.subject basis.checked claim result proof assumptions scratch checking output := by
  obtain ⟨_, _, checked⟩ := Intuit.Frontier.Query.valid_of_construction presentation valid dag nodes nonempty world subject queried
  have dimensions := (Intuit.Dense.layout_sound subject sizing layout sized).1
  let basis : Intuit.Dense.Exclusions.Basis layout :=
    ⟨dimensions.retained ▸ checked, by rw [dimensions.retained]; exact dimensions⟩
  obtain ⟨retained, meaning, pipeline⟩ := Contract.saturated basis sourceStorage sourceAfter sourceScratch sourceValues saturation
    receipt saturated claim storage writing proof assumptions scratch checking
  exact ⟨by rw [retained, dimensions.retained], basis, meaning, pipeline⟩

end Minerva.Verification.Intuit.BoundaryFormula.Contract


/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.Excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.Excluded

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.Selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.Selected

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.ConclusionOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.ConclusionOutcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.plain

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.plain_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.plain_returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_plain

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.validated

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.saturated

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.validated_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.validated_returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.saturated_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.saturated_returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_validated

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Contract.constructed_saturated
