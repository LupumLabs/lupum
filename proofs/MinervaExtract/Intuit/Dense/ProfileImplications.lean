import Intuit.Dense.ProfileAtoms
import Intuit.Dense.DecodeTable

/-! Implication coordinates follow stored DAG order, independently of local validity. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem prefix_lt (nodes : List formula.Node) (before position : ℕ)
    (earlier : before < position) (bounded : position ≤ nodes.length)
    (selected : isImplication (nodes.getD before .Bottom) = true) :
    (nodes.take before).countP isImplication < (nodes.take position).countP isImplication := by
  have inside : before < nodes.length := lt_of_lt_of_le earlier bounded
  have next := Decode.count_next nodes before inside
  have monotone := Decode.prefix_count (nodes.take position) (before + 1)
  rw [List.take_take, Nat.min_eq_left (by omega)] at monotone
  rw [List.getD_eq_getElem (hn := inside)] at selected
  simp only [selected, ite_true] at next
  omega

theorem node_step (rows : dense.reconstruct.DenseRows) (world word coordinate node : Std.Usize)
    (raw : formula.Node) (inside : coordinate.val < Usize.numBits)
    (cell : node.val * rows.assignment.layout.subject.query.model.frame.worlds.val + world.val < rows.values.val.length) :
    ∃ next : Std.Usize × Std.Usize, (match raw with
      | .Atom _ | .Bottom | .Top | .And _ _ | .Or _ _ => ok (word, coordinate)
      | .Imp _ _ => do
        let stored ← dense.reconstruct.DenseRows.impl.values rows
        let base ← node * rows.assignment.layout.subject.query.model.frame.worlds
        let offset ← base + world
        let value ← Slice.index_usize stored offset
        let encoded ← dense.profile.set_bit word coordinate value
        let advanced ← coordinate + 1#usize
        ok (encoded, advanced)) = ok next ∧
      next.1.val = (if isImplication raw then writeBit word.val coordinate.val
        (rows.values.val.getD (node.val * rows.assignment.layout.subject.query.model.frame.worlds.val + world.val) false)
        else word.val) ∧
      next.2.val = coordinate.val + if isImplication raw then 1 else 0 := by
  cases raw <;> try exact ⟨(word, coordinate), rfl, rfl, by simp [isImplication]⟩
  simp only [dense.reconstruct.DenseRows.impl.values, bind_tc_ok,
    matrix_index_bind rows.values rows.assignment.layout.subject.query.model.frame.worlds node world cell]
  obtain ⟨encoded, encodeRun, encodeValue⟩ := set_bit word coordinate _ inside
  have fits : coordinate.val < Usize.max := by
    have room : Usize.numBits < 2 ^ Usize.numBits := Nat.lt_two_pow_self
    simp only [Usize.max]
    omega
  obtain ⟨advanced, advanceRun, advanceValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := coordinate) (y := 1#usize) (by scalar_tac))
  exact ⟨(encoded, advanced), by simp only [encodeRun, advanceRun, bind_tc_ok], encodeValue,
    by simpa [isImplication] using advanceValue⟩

abbrev dag (rows : dense.reconstruct.DenseRows) := rows.assignment.layout.subject.query.formula
abbrev worlds (rows : dense.reconstruct.DenseRows) := rows.assignment.layout.subject.query.model.frame.worlds
abbrev coordinate (rows : dense.reconstruct.DenseRows) (position : ℕ) :=
  (dag rows).atoms.val + ((dag rows).nodes.val.take position).countP isImplication

def ImplicationsWritten (rows : dense.reconstruct.DenseRows) (world initial word position : ℕ) : Prop :=
  word < 2 ^ coordinate rows position ∧
    (∀ atom, atom < (dag rows).atoms.val → word.testBit atom = initial.testBit atom) ∧
    ∀ node, node < position → isImplication ((dag rows).nodes.val.getD node .Bottom) = true →
      word.testBit (coordinate rows node) = rows.values.val.getD (node * (worlds rows).val + world) false

def ImplicationOutcome (rows : dense.reconstruct.DenseRows) (world initial : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Budget .Work ∧ budget.remaining.val < (dag rows).nodes.val.length
  | .Ok pair => ImplicationsWritten rows world.val initial.val pair.1.val (dag rows).nodes.val.length ∧
      pair.2.remaining.val + (dag rows).nodes.val.length = budget.remaining.val

theorem implications (rows : dense.reconstruct.DenseRows) (world initial : Std.Usize) (budget : error.Budget)
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (inside : world.val < (worlds rows).val)
    (width : (dag rows).atoms.val + (dag rows).nodes.val.countP isImplication < Usize.numBits)
    (initialBound : initial.val < 2 ^ (dag rows).atoms.val) :
    ∃ result, dense.profile.implications rows world initial budget = ok result ∧
      ImplicationOutcome rows world initial budget result := by
  let inv := fun state : Std.Usize × error.Budget × Std.Usize × Std.Usize =>
    state.2.2.2.val ≤ (dag rows).nodes.val.length ∧
      state.2.1.remaining.val + state.2.2.2.val = budget.remaining.val ∧
      state.2.2.1.val = coordinate rows state.2.2.2.val ∧
      ImplicationsWritten rows world.val initial.val state.1.val state.2.2.2.val
  simp only [dense.profile.implications, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.formula, query.Query.impl.model,
    model.Model.impl.frame, frame.Frame.impl.worlds, formula.Formula.impl.atoms,
    bind_tc_ok, dense.profile.implications_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => (dag rows).nodes.val.length - state.2.2.2.val)
  · rintro ⟨word, remaining, current, position⟩ ⟨bounded, exactWork, exactCoordinate, wordBound, atomsWritten, earlier⟩
    dsimp at bounded exactWork exactCoordinate wordBound atomsWritten earlier ⊢
    simp only [dense.profile.implications_loop.body, formula.Formula.impl.nodes, bind_tc_ok]
    by_cases more : position.val < (dag rows).nodes.val.length
    · have rawMore : position < Slice.len (dag rows).nodes := more
      simp only [rawMore, ite_true]
      obtain ⟨spent, spendRun, spendOutcome⟩ := spend remaining
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨spendOutcome.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          slice_index (dag rows).nodes position .Bottom more]
        have currentWidth : current.val < Usize.numBits := by
          have := Decode.prefix_count (dag rows).nodes.val position.val
          dsimp [coordinate] at exactCoordinate
          omega
        have cell : position.val * (worlds rows).val + world.val < rows.values.val.length := by nlinarith
        apply spec_bind (Pₘ := fun pair =>
          pair.1.val = (if isImplication ((dag rows).nodes.val.getD position.val .Bottom) then
            writeBit word.val current.val (rows.values.val.getD (position.val * (worlds rows).val + world.val) false)
            else word.val) ∧
          pair.2.val = current.val + if isImplication ((dag rows).nodes.val.getD position.val .Bottom) then 1 else 0)
        · exact exists_imp_spec (node_step rows world word current position
            ((dag rows).nodes.val.getD position.val .Bottom) currentWidth cell)
        rintro ⟨encoded, advanced⟩ ⟨encodeValue, advanceValue⟩
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize)
            (by have := Slice.length_ineq (dag rows).nodes; scalar_tac))
        have nextPosition : next.val = position.val + 1 := by simpa using nextValue
        rw [nextRun]
        simp only [bind_tc_ok]
        have nextCoordinate : coordinate rows next.val = current.val +
            if isImplication ((dag rows).nodes.val.getD position.val .Bottom) then 1 else 0 := by
          rw [nextPosition]
          simp only [coordinate, Decode.count_next _ _ more, List.getD_eq_getElem (hn := more)]
          dsimp [coordinate] at exactCoordinate
          omega
        change (next.val ≤ (dag rows).nodes.val.length ∧
          rest.remaining.val + next.val = budget.remaining.val ∧
          advanced.val = coordinate rows next.val ∧
          ImplicationsWritten rows world.val initial.val encoded.val next.val) ∧
          (dag rows).nodes.val.length - next.val < (dag rows).nodes.val.length - position.val
        refine ⟨⟨by omega, by omega, advanceValue.trans nextCoordinate.symm, ?_⟩, by omega⟩
        by_cases selected : isImplication ((dag rows).nodes.val.getD position.val .Bottom) = true
        · rw [if_pos selected] at encodeValue
          refine ⟨?_, ?_, ?_⟩
          · rw [encodeValue, nextCoordinate, if_pos selected]
            exact writeBit_bound _ _ _ (exactCoordinate ▸ wordBound)
          · intro atom ha
            rw [encodeValue, writeBit_before _ _ _ _ (by dsimp [coordinate] at exactCoordinate; omega)]
            exact atomsWritten atom ha
          · intro node processed implication
            rw [encodeValue]
            by_cases before : node < position.val
            · have ordinal := prefix_lt (dag rows).nodes.val node position.val before bounded implication
              rw [writeBit_before _ _ _ _ (by dsimp [coordinate] at exactCoordinate ⊢; omega)]
              exact earlier node before implication
            · have same : node = position.val := by omega
              subst node
              rw [← exactCoordinate]
              exact writeBit_at _ _ _ (exactCoordinate ▸ wordBound)
        · rw [if_neg selected] at encodeValue
          refine ⟨?_, ?_, ?_⟩
          · rw [encodeValue, nextCoordinate, if_neg selected, Nat.add_zero, exactCoordinate]
            exact wordBound
          · simpa only [encodeValue] using atomsWritten
          · intro node processed implication
            rw [encodeValue]
            apply earlier node _ implication
            by_contra outside
            have same : node = position.val := by omega
            exact selected (same ▸ implication)
    · have rawMore : ¬position < Slice.len (dag rows).nodes := more
      have last : position.val = (dag rows).nodes.val.length := by omega
      simp only [rawMore, ite_false, spec_ok]
      exact ⟨last ▸ And.intro wordBound (And.intro atomsWritten earlier), last ▸ exactWork⟩
  · exact ⟨by simp, by simp, by simp [coordinate], by
      simpa [ImplicationsWritten, coordinate] using initialBound⟩

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.prefix_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.prefix_lt

/-- info: 'Intuit.Dense.Profile.node_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.node_step

/-- info: 'Intuit.Dense.Profile.dag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.dag

/-- info: 'Intuit.Dense.Profile.worlds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.worlds

/-- info: 'Intuit.Dense.Profile.coordinate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.coordinate

/-- info: 'Intuit.Dense.Profile.ImplicationsWritten' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.ImplicationsWritten

/-- info: 'Intuit.Dense.Profile.ImplicationOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.ImplicationOutcome

/-- info: 'Intuit.Dense.Profile.implications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.implications
