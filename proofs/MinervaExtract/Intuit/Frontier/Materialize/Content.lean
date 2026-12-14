import Intuit.Frontier.Materialize.Construction

/-! Logical identities of the exact returned valuation and embedding. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std intuit

theorem Returned.known_value {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (input : Input witness) (dimensions : LayoutFor witness layout) (cell : ℕ)
    (inside : cell < witness.subject.observation.values.val.length) :
    tables.valuation.val.getD cell false = witness.subject.observation.values.val.getD cell false := by
  have size : witness.subject.observation.values.val.length ≤ layout.valuation.val := by
    rw [input.valuation, dimensions.valuation]
    simp only [Slice.len_val]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have value := result.valueWrites.output result.valuation cell (inside.trans_le size)
  change tables.valuation.val.getD cell false = if cell < witness.subject.observation.values.val.length then _ else _ at value
  simpa only [inside, ite_true] using value

theorem Returned.sink_value {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (input : Input witness) (dimensions : LayoutFor witness layout)
    (pending : (Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted = false)
    (atom : ℕ) (inside : atom < witness.subject.observation.atoms.val) :
    tables.valuation.val.getD (witness.subject.observation.values.val.length + atom) false =
      witness.values.val.getD atom false := by
  have cells := dimensions.valuation
  simp only [pending, Bool.false_eq_true, not_false_eq_true, decide_true, ite_true, Slice.len_val] at cells
  have bound : witness.subject.observation.values.val.length + atom < layout.valuation.val := by
    rw [input.valuation, cells]
    nlinarith
  have value := result.valueWrites.output result.valuation _ bound
  change tables.valuation.val.getD _ false = if _ then _ else _ at value
  simpa only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left] using value

theorem Returned.identity {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (dimensions : LayoutFor witness layout) (world : ℕ)
    (inside : world < witness.subject.observation.reachability.rows.prefixes.val.length) :
    (tables.embedding.val.getD world 0#usize).val = world := by
  apply result.embeddingWrites.output result.embedding world
  simpa only [dimensions.embedding, Slice.len_val] using inside

theorem Returned.closed {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (world : ℕ) (inside : world < tables.rows.prefixes.val.length) :
    (Rows.header tables.rows world).exhausted = true := (result.rows.headers world inside).1

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Returned.known_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.known_value

/-- info: 'Intuit.Frontier.Materialize.Returned.sink_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.sink_value

/-- info: 'Intuit.Frontier.Materialize.Returned.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.identity

/-- info: 'Intuit.Frontier.Materialize.Returned.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.closed
