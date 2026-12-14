import Intuit.Frontier.Materialize.Copy
import Intuit.Frontier.Materialize.Layout

/-! Correspondence for the generated candidate copy loops. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def EmbeddingAt (i : ℕ) (value : Std.Usize) : Prop := value.val = i

def ValuationAt (witness : frontier.FrontierWitness) (i : ℕ) (value : Bool) : Prop :=
  value = if i < witness.subject.observation.values.val.length then
    witness.subject.observation.values.val.getD i false
  else witness.values.val.getD (i - witness.subject.observation.values.val.length) false

theorem write_embedding (layout : frontier.materialize.FrontierLayout) (before : Slice Std.Usize)
    (capacity : layout.embedding.val ≤ before.val.length) :
    ∃ after, frontier.materialize.write_embedding layout before = ok after ∧
      Written 0#usize before after layout.embedding.val EmbeddingAt := by
  unfold frontier.materialize.write_embedding frontier.materialize.write_embedding_loop
  apply copy_loop (index := Prod.snd) (output := Prod.fst) (stable := fun _ => True)
  · exact capacity
  · trivial
  · rfl
  · rfl
  · rintro ⟨current, world⟩ _ more inside
    change world.val < layout.embedding.val at more
    change world.val < current.val.length at inside
    have more' : world < layout.embedding := more
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
    refine ⟨(current.setAtNat world.val world, next), world, ?_, trivial, ?_, rfl, rfl⟩
    · simp only [frontier.materialize.write_embedding_loop.body, more', ite_true,
        slice_update current world world inside, bind_tc_ok, nextRun]
    · simpa using nextValue
  · rintro ⟨current, world⟩ _ last
    change world.val = layout.embedding.val at last
    have stop : ¬world < layout.embedding := by change ¬world.val < layout.embedding.val; omega
    simp only [frontier.materialize.write_embedding_loop.body, stop, ite_false]

theorem write_valuation (witness : frontier.FrontierWitness)
    (layout : frontier.materialize.FrontierLayout) (before : Slice Bool)
    (capacity : layout.valuation.val ≤ before.val.length)
    (size : layout.valuation.val ≤ witness.subject.observation.values.val.length + witness.values.val.length) :
    ∃ after, frontier.materialize.write_valuation witness layout before = ok after ∧
      Written false before after layout.valuation.val (ValuationAt witness) := by
  simp only [frontier.materialize.write_valuation, presentation.Presentation.model,
    reachability.Reachability.impl.frame, model.Model.valuation, bind_tc_ok]
  unfold frontier.materialize.write_valuation_loop
  apply copy_loop (index := Prod.snd) (output := Prod.fst) (stable := fun _ => True)
  · exact capacity
  · trivial
  · rfl
  · rfl
  · rintro ⟨current, cell⟩ _ more inside
    change cell.val < layout.valuation.val at more
    change cell.val < current.val.length at inside
    have more' : cell < layout.valuation := more
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
    by_cases known : cell.val < witness.subject.observation.values.val.length
    · have known' : cell < Slice.len witness.subject.observation.values := known
      let value := witness.subject.observation.values.val.getD cell.val false
      refine ⟨(current.setAtNat cell.val value, next), value, ?_, trivial, ?_, rfl, ?_⟩
      · simp only [frontier.materialize.write_valuation_loop.body, more', ite_true, known',
          slice_index _ cell false known,
          nextRun, bind_tc_ok]
        rw [slice_update current cell _ inside]
        rfl
      · simpa using nextValue
      · exact if_pos known |>.symm
    · have known' : ¬cell < Slice.len witness.subject.observation.values := known
      obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := cell) (y := Slice.len witness.subject.observation.values) (by scalar_tac))
      have offsetVal : offset.val = cell.val - witness.subject.observation.values.val.length := by
        simpa using offsetValue.1
      have offsetBound : offset.val < witness.values.val.length := by omega
      let value := witness.values.val.getD offset.val false
      refine ⟨(current.setAtNat cell.val value, next), value, ?_, trivial, ?_, rfl, ?_⟩
      · simp only [frontier.materialize.write_valuation_loop.body, more', ite_true, known',
          ite_false, offsetRun, bind_tc_ok, slice_index _ offset false offsetBound, nextRun]
        rw [slice_update current cell _ inside]
        rfl
      · simpa using nextValue
      · dsimp only [ValuationAt, value, Prod.snd]
        rw [if_neg known, offsetVal]
  · rintro ⟨current, cell⟩ _ last
    change cell.val = layout.valuation.val at last
    have stop : ¬cell < layout.valuation := by change ¬cell.val < layout.valuation.val; omega
    simp only [frontier.materialize.write_valuation_loop.body, stop, ite_false]

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.EmbeddingAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.EmbeddingAt

/-- info: 'Intuit.Frontier.Materialize.ValuationAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.ValuationAt

/-- info: 'Intuit.Frontier.Materialize.write_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.write_embedding

/-- info: 'Intuit.Frontier.Materialize.write_valuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.write_valuation
