import Intuit.Dense.DecodeMeaning

/-! Generated writes initialize exactly the metered prefix and preserve its suffix. -/

namespace Intuit.Dense.Decode

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem value (word coordinate : Std.Usize) (node : formula.Node) (scratch : Slice Bool)
    {atoms position : ℕ} (valid : Intuit.Formula.NodeValid atoms position node)
    (capacity : position ≤ scratch.val.length) (atomWidth : atoms < Usize.numBits)
    (coordinateWidth : coordinate.val < Usize.numBits) :
    dense.decode.value word node coordinate scratch =
      ok (localValue word.val coordinate.val (fun i => scratch.val.getD i false) node) := by
  cases node with
  | Atom atom => exact Access.bit word atom (lt_trans valid atomWidth)
  | Bottom | Top => rfl
  | Imp left right => exact Access.bit word coordinate coordinateWidth
  | And left right | Or left right =>
    have leftInside : left.val < scratch.val.length := lt_of_lt_of_le valid.1 capacity
    have rightInside : right.val < scratch.val.length := lt_of_lt_of_le valid.2 capacity
    simp only [dense.decode.value, slice_index scratch left false leftInside,
      slice_index scratch right false rightInside, bind_tc_ok, localValue]
    cases scratch.val.getD left.val false <;> rfl

theorem prefix_count (nodes : List formula.Node) (position : ℕ) :
    (nodes.take position).countP isImplication ≤ nodes.countP isImplication := by
  have same : (nodes.take position).countP isImplication + (nodes.drop position).countP isImplication =
      nodes.countP isImplication := by rw [← List.countP_append, List.take_append_drop]
  omega

theorem count_next (nodes : List formula.Node) (position : ℕ) (inside : position < nodes.length) :
    (nodes.take (position + 1)).countP isImplication =
      (nodes.take position).countP isImplication + if isImplication nodes[position] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem inside, List.countP_append, List.countP_singleton]

def Written (F : formula.Formula) (valid : Intuit.Formula.Valid F.atoms.val F.nodes)
    (word : Std.Usize) (before after : Slice Bool) (count : ℕ) : Prop :=
  Preserves before after 0 count ∧ ∀ i : Fin F.nodes.val.length, i.val < count →
    after.val.getD i.val false = values word.val F.nodes valid i

def TableOutcome (F : formula.Formula) (valid : Intuit.Formula.Valid F.atoms.val F.nodes)
    (word : Std.Usize) (scratch : Slice Bool) (budget : error.Budget)
    (pair : core.result.Result error.Budget error.Refusal × Slice Bool) : Prop :=
  Written F valid word scratch pair.2 (min budget.remaining.val F.nodes.val.length) ∧
    match pair.1 with
    | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < F.nodes.val.length
    | .Ok rest => rest.remaining.val + F.nodes.val.length = budget.remaining.val

theorem table (F : formula.Formula) (valid : Intuit.Formula.Valid F.atoms.val F.nodes)
    (word : Std.Usize) (scratch : Slice Bool) (budget : error.Budget)
    (capacity : F.nodes.val.length ≤ scratch.val.length)
    (width : F.atoms.val + F.nodes.val.countP isImplication < Usize.numBits) :
    ∃ pair, dense.decode.table F word scratch budget = ok pair ∧
      TableOutcome F valid word scratch budget pair := by
  let inv := fun state : Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    state.2.2.2.val ≤ F.nodes.val.length ∧
      state.2.1.remaining.val + state.2.2.2.val = budget.remaining.val ∧
      state.2.2.1.val = F.atoms.val + (F.nodes.val.take state.2.2.2.val).countP isImplication ∧
      Written F valid word scratch state.1 state.2.2.2.val
  simp only [dense.decode.table, formula.Formula.impl.atoms, bind_tc_ok, dense.decode.table_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => F.nodes.val.length - state.2.2.2.val)
  · rintro ⟨current, remaining, coordinate, position⟩ ⟨bounded, exactWork, exactCoordinate, preserved, earlier⟩
    dsimp at bounded exactWork exactCoordinate preserved earlier ⊢
    simp only [dense.decode.table_loop.body, formula.Formula.impl.nodes, bind_tc_ok]
    by_cases more : position.val < F.nodes.val.length
    · have rawMore : position < Slice.len F.nodes := more
      simp only [rawMore, ite_true]
      obtain ⟨spent, spentRun, spentOutcome⟩ := spend remaining
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        have done : budget.remaining.val = position.val := by omega
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨by simpa only [Written, done, min_eq_left bounded] using And.intro preserved earlier,
          spentOutcome.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨raw, readRun, rawValue⟩ := spec_imp_exists (Slice.index_usize_spec F.nodes position more)
        rw [readRun]
        simp only [bind_tc_ok]
        have currentCapacity : F.nodes.val.length ≤ current.val.length := by rw [preserved.1]; exact capacity
        have currentInside : position.val < current.val.length := lt_of_lt_of_le more currentCapacity
        have coordinateWidth : coordinate.val < Usize.numBits := by
          have countBound := prefix_count F.nodes.val position.val
          omega
        have atomWidth : F.atoms.val < Usize.numBits := by omega
        rw [value word coordinate raw current (by simpa only [rawValue] using valid ⟨position.val, more⟩)
          (show position.val ≤ current.val.length by omega) atomWidth coordinateWidth]
        simp only [bind_tc_ok]
        let decoded := localValue word.val coordinate.val (fun i => current.val.getD i false) raw
        obtain ⟨updated, updateRun, updateValue⟩ := spec_imp_exists
          (Slice.update_spec current position decoded currentInside)
        rw [updateRun]
        simp only [bind_tc_ok]
        have coordinateFits : coordinate.val < Usize.max := by
          have room : Usize.numBits < 2 ^ Usize.numBits := Nat.lt_two_pow_self
          simp only [Usize.max]
          omega
        obtain ⟨expectedCoordinate, coordinateRun, coordinateValue⟩ :=
          implication_increment raw coordinate coordinateFits
        apply spec_bind (Pₘ := fun next => next.val = coordinate.val + if isImplication raw then 1 else 0)
        · exact exists_imp_spec ⟨expectedCoordinate, coordinateRun, coordinateValue⟩
        intro nextCoordinate coordinateValue
        obtain ⟨nextPosition, positionRun, positionValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize)
            (by have := Slice.length_ineq F.nodes; scalar_tac))
        have next : nextPosition.val = position.val + 1 := by simpa using positionValue
        rw [positionRun]
        simp only [bind_tc_ok, spec_ok]
        have currentValue : decoded = values word.val F.nodes valid ⟨position.val, more⟩ := by
          dsimp [decoded]
          rw [rawValue, exactCoordinate]
          apply node word.val F.nodes valid ⟨position.val, more⟩
          intro j
          exact earlier ⟨j.val, lt_trans j.isLt more⟩ j.isLt
        change (nextPosition.val ≤ F.nodes.val.length ∧
          rest.remaining.val + nextPosition.val = budget.remaining.val ∧
          nextCoordinate.val = F.atoms.val + (F.nodes.val.take nextPosition.val).countP isImplication ∧
          Written F valid word scratch updated nextPosition.val) ∧
          F.nodes.val.length - nextPosition.val < F.nodes.val.length - position.val
        refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
        · rw [rawValue] at coordinateValue
          rw [next, count_next _ _ more]
          omega
        · have updatedEq : updated = current.setAtNat position.val decoded := by
            simpa only [Slice.set] using updateValue
          rw [updatedEq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa only [Slice.setAtNat, List.length_set] using preserved.1
          · intro queried outside
            have after : position.val < queried := by omega
            rw [updated_value current position.val queried decoded currentInside, if_neg (by omega)]
            exact preserved.2 queried (Or.inr (by omega))
          · intro i processed
            rw [updated_value current position.val i.val decoded currentInside]
            by_cases same : position.val = i.val
            · rw [if_pos same]
              have sameIndex : (⟨position.val, more⟩ : Fin F.nodes.val.length) = i := Fin.ext same
              exact sameIndex ▸ currentValue
            · rw [if_neg same]
              exact earlier i (by omega)
    · have rawMore : ¬position < Slice.len F.nodes := more
      have done : position.val = F.nodes.val.length := by omega
      have enough : F.nodes.val.length ≤ budget.remaining.val := by omega
      simp only [rawMore, ite_false, spec_ok]
      exact ⟨by simpa only [Written, min_eq_right enough, done] using And.intro preserved earlier,
        by omega⟩
  · exact ⟨by simp, by simp, by simp, ⟨preserves_refl scratch 0 0, by simp⟩⟩

end Intuit.Dense.Decode

/-- info: 'Intuit.Dense.Decode.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.value

/-- info: 'Intuit.Dense.Decode.prefix_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.prefix_count

/-- info: 'Intuit.Dense.Decode.count_next' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.count_next

/-- info: 'Intuit.Dense.Decode.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.table
