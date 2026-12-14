import Intuit.Memory

/-! Range admission and selected cells retain the exact proof-local tables. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result WP intuit

def ValidRange (range : core.ops.range.Range Std.Usize) (available : Std.Usize) : Prop :=
  range.start.val ≤ range.«end».val ∧ range.«end».val ≤ available.val

theorem proof_range (position : Std.Usize) (table : frontier.negation.ProofTable)
    (range : core.ops.range.Range Std.Usize) (available : Std.Usize) :
    ∃ result, frontier.negation.proof_range position table range available = ok result ∧
      match result with
      | .Err failure =>
          failure = .Rejected (.ProofRange position table range.start range.«end» available) ∧
          ¬ValidRange range available
      | .Ok _ => ValidRange range available := by
  rw [frontier.negation.proof_range]
  by_cases reversed : range.start > range.«end»
  · simp only [reversed, ite_true]
    exact ⟨_, rfl, rfl, fun valid => (not_le_of_gt reversed) valid.1⟩
  · simp only [reversed, ite_false]
    by_cases outside : range.«end» > available
    · simp only [outside, ite_true]
      exact ⟨_, rfl, rfl, fun valid => (not_le_of_gt outside) valid.2⟩
    · simp only [outside, ite_false]
      exact ⟨_, rfl, le_of_not_gt reversed, le_of_not_gt outside⟩

theorem selected_range {α : Type} (cells : Slice α) (range : core.ops.range.Range Std.Usize)
    (valid : ValidRange range (Slice.len cells)) :
    ∃ selected, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) cells range = ok selected ∧
      selected.val = cells.val.slice range.start.val range.«end».val ∧
      selected.val.length = range.«end».val - range.start.val := by
  obtain ⟨selected, sliced, content, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec range cells valid.1 valid.2)
  exact ⟨selected, by simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using sliced, content, length⟩

structure EvidenceRanges (proofs : frontier.negation.FrontierProofs) (entry : frontier.negation.FrontierProof) : Prop where
  steps : ValidRange entry.steps (Slice.len proofs.steps)
  literals : ValidRange entry.literals (Slice.len proofs.literals)
  hints : ValidRange entry.hints (Slice.len proofs.hints)

structure SelectedEvidence (proofs : frontier.negation.FrontierProofs) (entry : frontier.negation.FrontierProof)
    (selected : frontier.negation.Evidence) : Prop where
  steps : selected.steps.val = proofs.steps.val.slice entry.steps.start.val entry.steps.«end».val
  literals : selected.literals.val = proofs.literals.val.slice entry.literals.start.val entry.literals.«end».val
  hints : selected.hints.val = proofs.hints.val.slice entry.hints.start.val entry.hints.«end».val

theorem selected_evidence (proofs : frontier.negation.FrontierProofs) (entry : frontier.negation.FrontierProof)
    (valid : EvidenceRanges proofs entry) :
    ∃ selected : frontier.negation.Evidence,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice rup.RupStep)
        proofs.steps entry.steps = ok selected.steps ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice cnf.Literal)
        proofs.literals entry.literals = ok selected.literals ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.Usize)
        proofs.hints entry.hints = ok selected.hints ∧
      SelectedEvidence proofs entry selected := by
  obtain ⟨steps, stepsRun, stepCells, _⟩ := selected_range proofs.steps entry.steps valid.steps
  obtain ⟨literals, literalsRun, literalCells, _⟩ := selected_range proofs.literals entry.literals valid.literals
  obtain ⟨hints, hintsRun, hintCells, _⟩ := selected_range proofs.hints entry.hints valid.hints
  exact ⟨⟨steps, literals, hints⟩, stepsRun, literalsRun, hintsRun, stepCells, literalCells, hintCells⟩

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.proof_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.proof_range

/-- info: 'Intuit.Frontier.Negation.selected_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.selected_range

/-- info: 'Intuit.Frontier.Negation.selected_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.selected_evidence
