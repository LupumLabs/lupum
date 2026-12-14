import Intuit.Dense.LocalityScan

/-! Local validation preserves the complete decoded view and distinguishes rejection from refusal. -/

namespace Intuit.Dense.Locality

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def Shape (decoded : dense.decode.DenseValues) : Prop :=
  Intuit.Formula.Valid decoded.signature.layout.subject.query.formula.atoms.val
    decoded.signature.layout.subject.query.formula.nodes ∧
  decoded.values.val.length = decoded.signature.layout.subject.query.formula.nodes.val.length

def Violation (nodes : Slice formula.Node) (values : Slice Bool) (work : ℕ) : Prop :=
  ∃ position < nodes.val.length, Prefix nodes values position ∧
    obeys values position (nodes.val.getD position .Bottom) = false ∧ position < work

def Outcome (decoded : dense.decode.DenseValues) (limits : error.Limits) :
    core.result.Result (Option dense.locality.DenseLocalValues) error.Refusal → Prop
  | .Err refusal =>
      dense.preflight decoded.signature.layout.subject limits = ok (.Err refusal) ∨
      (InputsReady decoded.signature.layout.subject limits ∧ refusal = workRefusal ∧
        limits.work.val < decoded.signature.layout.subject.query.formula.nodes.val.length ∧
        Prefix decoded.signature.layout.subject.query.formula.nodes decoded.values limits.work.val)
  | .Ok none => InputsReady decoded.signature.layout.subject limits ∧
      Violation decoded.signature.layout.subject.query.formula.nodes decoded.values limits.work.val
  | .Ok (some receipt) => InputsReady decoded.signature.layout.subject limits ∧
      decoded.signature.layout.subject.query.formula.nodes.val.length ≤ limits.work.val ∧
      receipt.decoded = decoded ∧
      Prefix decoded.signature.layout.subject.query.formula.nodes decoded.values
        decoded.signature.layout.subject.query.formula.nodes.val.length

theorem violation_not_prefix (nodes : Slice formula.Node) (values : Slice Bool) (work stop : ℕ)
    (bad : Violation nodes values work) (bound : min nodes.val.length work ≤ stop) :
    ¬Prefix nodes values stop := by
  rintro checked
  obtain ⟨position, inside, _, failed, reached⟩ := bad
  have law := checked position (by omega)
  simp only [failed, Bool.false_eq_true] at law

theorem input_refusal (decoded : dense.decode.DenseValues) (limits : error.Limits)
    (refusal : error.Refusal)
    (refused : dense.preflight decoded.signature.layout.subject limits = ok (.Err refusal)) :
    intuit_dense_local_extraction_root decoded limits = ok (.Err refusal) := by
  simp only [intuit_dense_local_extraction_root, dense.locality.DenseValues.validate_local,
    dense.decode.DenseValues.impl.signature, dense.access.DenseSignature.impl.layout,
    dense.DenseLayout.impl.subject, refused, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem run (decoded : dense.decode.DenseValues) (shape : Shape decoded) (limits : error.Limits) :
    ∃ result, intuit_dense_local_extraction_root decoded limits = ok result ∧ Outcome decoded limits result := by
  obtain ⟨input, inputRun, inputOutcome⟩ := preflight decoded.signature.layout.subject limits
  cases input with
  | Err refusal => exact ⟨_, input_refusal decoded limits refusal inputRun, Or.inl inputRun⟩
  | Ok done =>
    cases done
    simp only [intuit_dense_local_extraction_root, dense.locality.DenseValues.validate_local,
      dense.decode.DenseValues.impl.signature, dense.access.DenseSignature.impl.layout,
      dense.DenseLayout.impl.subject, inputRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨result, scanned, outcome⟩ := scan_run decoded shape.1 (by rw [shape.2]) ⟨limits.work⟩
    dsimp only at outcome
    rw [scanned]
    simp only [bind_tc_ok]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, Or.inr ⟨inputOutcome, outcome⟩⟩
    | Ok pair =>
      rcases pair with ⟨passed, rest⟩
      cases passed with
      | false =>
        obtain ⟨position, inside, checked, bad, spent⟩ := outcome
        exact ⟨_, rfl, inputOutcome, position, inside, checked, bad, by omega⟩
      | true =>
        exact ⟨_, rfl, inputOutcome, by have := outcome.1; omega, rfl, outcome.2⟩

theorem accept_iff (decoded : dense.decode.DenseValues) (shape : Shape decoded) (limits : error.Limits) :
    (∃ receipt, intuit_dense_local_extraction_root decoded limits = ok (.Ok (some receipt))) ↔
      InputsReady decoded.signature.layout.subject limits ∧
      decoded.signature.layout.subject.query.formula.nodes.val.length ≤ limits.work.val ∧
      Prefix decoded.signature.layout.subject.query.formula.nodes decoded.values
        decoded.signature.layout.subject.query.formula.nodes.val.length := by
  obtain ⟨result, actual, outcome⟩ := run decoded shape limits
  rw [actual]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · rintro ⟨ready, enough, _⟩
      rcases outcome with input | work
      · rw [Access.preflight_ready _ _ ready] at input
        cases input
      · have := work.2.2.1; omega
  | Ok receipt =>
    cases receipt with
    | none =>
      constructor
      · rintro ⟨_, impossible⟩; cases impossible
      · rintro ⟨_, _, checked⟩
        exact False.elim (violation_not_prefix _ _ _ _ outcome.2 (Nat.min_le_left _ _) checked)
    | some receipt =>
      exact ⟨fun _ => ⟨outcome.1, outcome.2.1, outcome.2.2.2⟩, fun _ => ⟨receipt, rfl⟩⟩

theorem reject_iff (decoded : dense.decode.DenseValues) (shape : Shape decoded) (limits : error.Limits) :
    intuit_dense_local_extraction_root decoded limits = ok (.Ok none) ↔
      InputsReady decoded.signature.layout.subject limits ∧
      Violation decoded.signature.layout.subject.query.formula.nodes decoded.values limits.work.val := by
  obtain ⟨result, actual, outcome⟩ := run decoded shape limits
  rw [actual]
  cases result with
  | Err refusal =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨ready, bad⟩
      rcases outcome with input | work
      · rw [Access.preflight_ready _ _ ready] at input
        cases input
      · exact False.elim (violation_not_prefix _ _ _ _ bad (Nat.min_le_right _ _) work.2.2.2)
  | Ok receipt =>
    cases receipt with
    | none => exact ⟨fun _ => outcome, fun _ => rfl⟩
    | some receipt =>
      constructor
      · intro impossible; cases impossible
      · rintro ⟨_, bad⟩
        exact False.elim (violation_not_prefix _ _ _ _ bad (Nat.min_le_left _ _) outcome.2.2.2)

theorem work_refusal_iff (decoded : dense.decode.DenseValues) (shape : Shape decoded) (limits : error.Limits)
    (ready : InputsReady decoded.signature.layout.subject limits) :
    intuit_dense_local_extraction_root decoded limits = ok (.Err workRefusal) ↔
      limits.work.val < decoded.signature.layout.subject.query.formula.nodes.val.length ∧
      Prefix decoded.signature.layout.subject.query.formula.nodes decoded.values limits.work.val := by
  obtain ⟨result, actual, outcome⟩ := run decoded shape limits
  rw [actual]
  cases result with
  | Err refusal =>
    rcases outcome with input | work
    · rw [Access.preflight_ready _ _ ready] at input
      cases input
    · exact ⟨fun _ => work.2.2, fun _ => by rw [work.2.1]⟩
  | Ok receipt =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨short, checked⟩
      cases receipt with
      | none => exact False.elim (violation_not_prefix _ _ _ _ outcome.2 (Nat.min_le_right _ _) checked)
      | some receipt => have := outcome.2.1; omega

theorem retained (decoded : dense.decode.DenseValues) (shape : Shape decoded) (limits : error.Limits)
    (receipt : dense.locality.DenseLocalValues)
    (accepted : intuit_dense_local_extraction_root decoded limits = ok (.Ok (some receipt))) :
    receipt.decoded = decoded ∧
      intuit_dense_local_values_extraction_root receipt = ok decoded ∧
      intuit_dense_local_work_extraction_root receipt = ok (Slice.len decoded.signature.layout.subject.query.formula.nodes) := by
  obtain ⟨result, actual, outcome⟩ := run decoded shape limits
  rw [accepted] at actual
  cases actual
  have same := outcome.2.2.1
  refine ⟨same, by simp only [intuit_dense_local_values_extraction_root,
    dense.locality.DenseLocalValues.impl.decoded, same], ?_⟩
  simp only [intuit_dense_local_work_extraction_root, dense.locality.DenseLocalValues.work,
    dense.decode.DenseValues.impl.values, same, bind_tc_ok]
  congr 1
  have length := shape.2
  scalar_tac

theorem decoded_accept_iff (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (decoding : error.Limits) (decoded : dense.decode.DenseValues)
    (constructed : intuit_dense_decode_extraction_root selected scratch decoding = ok (.Ok decoded, after))
    (limits : error.Limits) :
    let code := BoundaryCoverage.program selected.layout.subject checked
    let key := (StorageNumbering.signatureIndex code).symm (Access.signatureIndex selected valid checked)
    (∃ receipt, intuit_dense_local_extraction_root decoded limits = ok (.Ok (some receipt))) ↔
      InputsReady selected.layout.subject limits ∧
      selected.layout.subject.query.formula.nodes.val.length ≤ limits.work.val ∧ Signature.Local code key := by
  dsimp only
  obtain ⟨same, length, _⟩ := Decode.returned_semantic selected valid checked scratch after decoding decoded constructed
  have shape : Shape decoded := ⟨by rw [same]; exact Decode.nodesValid selected checked, by rw [same]; exact length⟩
  rw [accept_iff decoded shape limits, same]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact (prefix_iff_implications _ (Frontier.Check.subject selected.layout.subject checked).nodes decoded.values).trans
    (Predicates.local_returned selected valid checked scratch after decoding decoded constructed).symm

end Intuit.Dense.Locality

/-- info: 'Intuit.Dense.Locality.violation_not_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.violation_not_prefix

/-- info: 'Intuit.Dense.Locality.input_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.input_refusal

/-- info: 'Intuit.Dense.Locality.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.run

/-- info: 'Intuit.Dense.Locality.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.accept_iff

/-- info: 'Intuit.Dense.Locality.reject_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.reject_iff

/-- info: 'Intuit.Dense.Locality.work_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.work_refusal_iff

/-- info: 'Intuit.Dense.Locality.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.retained

/-- info: 'Intuit.Dense.Locality.decoded_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.decoded_accept_iff
