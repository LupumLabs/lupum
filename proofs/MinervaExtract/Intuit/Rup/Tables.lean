import Intuit.Rup.Replay
import Intuit.Cnf.Shape

/-! Runtime base spans recover the exact clauses of the checked CNF encoding. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

theorem positions_cell (start : ℕ) (clauses : Cnf.Clauses) (index : ℕ) (inside : index < clauses.length) :
    (Cnf.positions start clauses).getD index 0 = start + (clauses.take (index + 1)).flatten.length := by
  induction clauses generalizing start index with
  | nil => simp only [List.length_nil] at inside; omega
  | cons clause rest ih =>
    cases index with
    | zero => simp [Cnf.positions]
    | succ index =>
      have bound : index < rest.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using inside
      simp only [Cnf.positions, List.getD_cons_succ, List.take_succ_cons, List.flatten_cons, List.length_append]
      rw [ih _ _ bound]
      omega

theorem flattened_clause (clauses : Cnf.Clauses) (index : ℕ) (inside : index < clauses.length) :
    (clauses.flatten.drop (clauses.take index).flatten.length).take
      ((clauses.take (index + 1)).flatten.length - (clauses.take index).flatten.length) = clauses[index] := by
  have split : clauses.flatten = (clauses.take index).flatten ++ (clauses.drop index).flatten := by
    rw [←List.flatten_append, List.take_append_drop]
  have next := List.take_succ_eq_append_getElem inside
  rw [next, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, Nat.add_sub_cancel_left]
  rw [split, List.drop_left, List.drop_eq_getElem_cons inside, List.flatten_cons, List.take_left]

theorem end_value (ends : Slice Std.Usize) (index : ℕ) :
    (ends.val.getD index 0#usize).val = (ends.val.map UScalar.val).getD index 0 := by
  cases found : ends.val[index]? <;> simp only [List.getD, List.getElem?_map, found] <;> rfl

theorem base_boundaries (proof : rup.RupProof) (clauses : Cnf.Clauses)
    (ends : proof.encoding.ends.val.map UScalar.val = Cnf.positions 0 clauses)
    (index : ℕ) (inside : index < proof.encoding.ends.val.length) :
    (baseSpan proof index).start.val = (clauses.take index).flatten.length ∧
      (baseSpan proof index).«end».val = (clauses.take (index + 1)).flatten.length := by
  have length : proof.encoding.ends.val.length = clauses.length := by
    have equal := congrArg List.length ends
    simpa only [List.length_map, Cnf.positions_length] using equal
  have bound : index < clauses.length := by omega
  have stop : (baseSpan proof index).«end».val = (clauses.take (index + 1)).flatten.length := by
    change (proof.encoding.ends.val.getD index 0#usize).val = _
    rw [end_value, ends, positions_cell 0 clauses index bound, Nat.zero_add]
  have start : (baseSpan proof index).start.val = (clauses.take index).flatten.length := by
    by_cases zero : index = 0
    · subst index
      simp only [baseSpan, ite_true, List.take_zero, List.flatten_nil, List.length_nil]
      rfl
    · change (if index = 0 then 0#usize else proof.encoding.ends.val.getD (index - 1) 0#usize).val = _
      rw [if_neg zero, end_value, ends, positions_cell 0 clauses (index - 1) (by omega), Nat.zero_add]
      congr 3
      omega
  exact ⟨start, stop⟩

theorem base_clause (proof : rup.RupProof) (clauses : Cnf.Clauses)
    (ends : proof.encoding.ends.val.map UScalar.val = Cnf.positions 0 clauses)
    (literals : proof.encoding.literals.val.map Cnf.decode = clauses.flatten)
    (index : ℕ) (inside : index < proof.encoding.ends.val.length) :
    spanClause proof (baseSpan proof index) = clauses.getD index [] := by
  have length : proof.encoding.ends.val.length = clauses.length := by
    have equal := congrArg List.length ends
    simpa only [List.length_map, Cnf.positions_length] using equal
  have bound : index < clauses.length := by omega
  obtain ⟨start, stop⟩ := base_boundaries proof clauses ends index inside
  change segment proof.encoding.literals (baseSpan proof index).start.val (baseSpan proof index).«end».val = _
  rw [start, stop]
  simp only [segment, List.map_take, List.map_drop, literals]
  rw [flattened_clause clauses index bound]
  simp only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some]

theorem base_bounds (proof : rup.RupProof) (clauses : Cnf.Clauses)
    (ends : proof.encoding.ends.val.map UScalar.val = Cnf.positions 0 clauses)
    (literals : proof.encoding.literals.val.map Cnf.decode = clauses.flatten)
    (index : ℕ) (inside : index < proof.encoding.ends.val.length) :
    (baseSpan proof index).start.val ≤ (baseSpan proof index).«end».val ∧
      (baseSpan proof index).«end».val ≤ proof.encoding.literals.val.length := by
  obtain ⟨start, stop⟩ := base_boundaries proof clauses ends index inside
  have length : proof.encoding.ends.val.length = clauses.length := by
    have equal := congrArg List.length ends
    simpa only [List.length_map, Cnf.positions_length] using equal
  have bound : index < clauses.length := by omega
  have capacity : proof.encoding.literals.val.length = clauses.flatten.length := by
    simpa only [List.length_map] using congrArg List.length literals
  have next : (clauses.take (index + 1)).flatten.length = (clauses.take index).flatten.length + clauses[index].length := by
    rw [List.take_succ_eq_append_getElem bound, List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
  have full : clauses.flatten.length = (clauses.take (index + 1)).flatten.length + (clauses.drop (index + 1)).flatten.length := by
    rw [←List.length_append, ←List.flatten_append, List.take_append_drop]
  rw [start, stop, capacity]
  omega

theorem decoded_index (literal : cnf.Literal) : Cnf.literalIndex (Cnf.decode literal) = (indexOf literal).val := by
  cases literal <;> rfl

theorem base_models (proof : rup.RupProof) (clauses : Cnf.Clauses)
    (ends : proof.encoding.ends.val.map UScalar.val = Cnf.positions 0 clauses)
    (literals : proof.encoding.literals.val.map Cnf.decode = clauses.flatten) (values : ℕ → Bool) :
    ModelsThrough proof 0 values ↔ CNF.Satisfies clauses values := by
  have length : proof.encoding.ends.val.length = clauses.length := by
    have equal := congrArg List.length ends
    simpa only [List.length_map, Cnf.positions_length] using equal
  constructor
  · intro models clause member
    obtain ⟨index, bound, same⟩ := List.getElem_of_mem member
    have holds := models.1 index (by omega)
    rw [base_clause proof clauses ends literals index (by omega)] at holds
    simpa only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some, same] using holds
  · intro models
    refine ⟨?_, fun _ impossible => by omega⟩
    intro index inside
    rw [base_clause proof clauses ends literals index inside]
    have bound : index < clauses.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some]
    exact models _ (List.getElem_mem bound)

theorem encoded_refuted {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {proof : rup.RupProof} {limits : error.Limits}
    (encoded : Cnf.Encoded F ends literals proof.encoding afterEnds afterLiterals)
    (ready : Cnf.Ready F ends literals limits) (assumptions : Slice Bool)
    (refuted : Refuted proof assumptions) :
    ¬∃ values, CNF.Rup.Compatible (baseline assumptions) values ∧ CNF.Satisfies (Cnf.clauses proof.encoding) values := by
  obtain ⟨endTable, literalTable⟩ := encoded.tables ready
  rintro ⟨values, agrees, models⟩
  rw [encoded.clauses ready] at models
  exact refuted ⟨values, agrees, (base_models proof (Cnf.asserted F) endTable literalTable values).mpr models⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.positions_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.positions_cell

/-- info: 'Intuit.Rup.flattened_clause' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.flattened_clause

/-- info: 'Intuit.Rup.end_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.end_value

/-- info: 'Intuit.Rup.base_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.base_boundaries

/-- info: 'Intuit.Rup.base_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.base_clause

/-- info: 'Intuit.Rup.base_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.base_bounds

/-- info: 'Intuit.Rup.decoded_index' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.decoded_index

/-- info: 'Intuit.Rup.base_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.base_models

/-- info: 'Intuit.Rup.encoded_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.encoded_refuted
