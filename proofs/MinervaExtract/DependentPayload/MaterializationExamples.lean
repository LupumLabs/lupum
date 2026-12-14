import DependentPayload.Materialization

namespace DependentPayload.Materialization.Examples

open Aeneas Aeneas.Std dependent_payload

private def a : Clause := ⟨⟨[0#usize], by scalar_tac⟩⟩
private def b : Clause := ⟨⟨[1#usize], by scalar_tac⟩⟩
private def top : Clause := ⟨⟨[], by simp⟩⟩
private def index : Index :=
  ⟨⟨⟨[b], by scalar_tac⟩⟩, ⟨⟨[a, a], by scalar_tac⟩⟩⟩
private def payload : Payload :=
  ⟨⟨⟨[b, top], by scalar_tac⟩⟩, ⟨[true, false, true], by scalar_tac⟩⟩

private theorem fits : Fits index payload where
  clauses := by change 1 + 2 * 2 ≤ Std.Usize.max; scalar_tac
  pairs := by
    intro left hl right hr
    simp only [index, List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
    simp only [payload, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst left
    rcases hr with rfl | rfl <;> simp [a, b, top] <;> scalar_tac

private theorem valid : ValidInputs 2 index payload where
  lower := by simp [ValidRegion, ValidAtoms, index, b]
  extension := by simp [ValidRegion, ValidAtoms, index, a]
  input := by simp [ValidRegion, ValidAtoms, payload, b, top]

theorem duplicate_clauses_retained :
    contents (region index payload fits).clauses.val =
      [[1#usize], [0#usize, 1#usize], [0#usize], [0#usize, 1#usize], [0#usize]] := by
  rw [region_contents]
  rfl

theorem exact_counts : (region index payload fits).clauses.val.length = 5 ∧
    atomCount (region index payload fits).clauses.val = 7 ∧
      regionWork (region index payload fits).clauses.val = 12 := by
  rw [region_length, region_atomCount, region_work]
  decide

theorem flipped_bits : (transform index payload fits).bits.val = [false, true, false] := rfl

theorem named_output_valid : ValidInputs 2 index (transform index payload fits) :=
  transform_valid valid fits

theorem current_refusal_future_membership :
    regionValue [false, false] (region index payload fits).clauses.val = false ∧
      regionValue [true, false] (region index payload fits).clauses.val = true := by
  rw [region_value, region_value]
  decide

theorem empty_input_retains_lower (source : Index) (original : Payload) :
    output source { original with input := ⟨⟨[], by simp⟩⟩ } =
      contents source.lower.clauses.val := by
  simp [output, contents, product]

end DependentPayload.Materialization.Examples

/-- info: 'DependentPayload.Materialization.Examples.duplicate_clauses_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.duplicate_clauses_retained

/-- info: 'DependentPayload.Materialization.Examples.exact_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.exact_counts

/-- info: 'DependentPayload.Materialization.Examples.flipped_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.flipped_bits

/-- info: 'DependentPayload.Materialization.Examples.named_output_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.named_output_valid

/-- info: 'DependentPayload.Materialization.Examples.current_refusal_future_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.current_refusal_future_membership

/-- info: 'DependentPayload.Materialization.Examples.empty_input_retains_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.Examples.empty_input_retains_lower
