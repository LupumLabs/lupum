import Intuit.Dense.SaturationReasons

/-! The implication scan spends one node visit and at most one target search per coordinate. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def SelectionOutcome {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (source : Fin layout.signatures.val) (scratch : Slice Bool) (initial : error.Budget) (bound : ℕ)
    (pair : core.result.Result (Option Std.Usize × error.Budget) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 layout.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial bound refusal
    | .Ok (reason, rest) => Spent initial rest bound ∧ SelectionLaw basis raw source reason

theorem reason_run {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (capacity : layout.signatures.val ≤ raw.val.length) (source : Std.Usize)
    (inside : source.val < layout.signatures.val) (lawful : Signature.Local basis.code (basis.key ⟨source.val, inside⟩))
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.saturation.reason ⟨layout, source⟩ raw scratch initial = ok pair ∧
      SelectionOutcome basis raw ⟨source.val, inside⟩ scratch initial
        (layout.subject.query.formula.nodes.val.length + basis.code.impCount *
          (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))) pair := by
  let nodes := layout.subject.query.formula.nodes
  let cost := layout.signatures.val * (1 + 2 * nodes.val.length)
  let used := fun position => position + (nodes.val.take position).countP isImplication * cost
  have totalCount : nodes.val.countP isImplication = basis.code.impCount :=
    (formula_count nodes (Frontier.Check.subject layout.subject basis.checked).nodes).symm
  have usedBound (position : ℕ) (bounded : position ≤ nodes.val.length) :
      used position ≤ nodes.val.length + basis.code.impCount * cost := by
    have count := Decode.prefix_count nodes.val position
    rw [totalCount] at count
    exact Nat.add_le_add bounded (Nat.mul_le_mul_right cost count)
  let inv := fun state : Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    state.2.2.2.val ≤ nodes.val.length ∧
      state.2.2.1.val = layout.subject.query.formula.atoms.val + (nodes.val.take state.2.2.2.val).countP isImplication ∧
      Preserves scratch state.1 0 nodes.val.length ∧ Spent initial state.2.1 (used state.2.2.2.val) ∧
      CoveredReasons basis raw ⟨source.val, inside⟩ state.2.2.2.val
  simp only [dense.saturation.reason, dense.access.DenseSignature.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.formula, formula.Formula.impl.atoms,
    bind_tc_ok, dense.saturation.reason_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.2.val)
  · rintro ⟨current, budget, coordinate, position⟩ ⟨bounded, offset, preserved, spent, earlier⟩
    dsimp only [Prod.fst, Prod.snd] at bounded offset preserved spent earlier ⊢
    simp only [dense.saturation.reason_loop.body, formula.Formula.impl.nodes, bind_tc_ok]
    by_cases more : position.val < nodes.val.length
    · have moreRaw : position < Slice.len layout.subject.query.formula.nodes := more
      simp only [moreRaw, ite_true]
      obtain ⟨result, charged, charge⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        refine ⟨preserved, Or.inl ⟨charge.1, ?_⟩⟩
        have count := Decode.prefix_count nodes.val position.val
        rw [totalCount] at count
        have countBound := Nat.mul_le_mul_right cost count
        have budgetBound := spent.2
        have exhausted := charge.2
        change initial.remaining.val < nodes.val.length + basis.code.impCount * cost
        dsimp only [used] at budgetBound
        omega
      | Ok chargedBudget =>
        have chargedCost : Spent budget chargedBudget 1 := ⟨by omega, by omega⟩
        have spentCharge := spent_trans spent chargedCost
        rw [slice_index nodes position .Bottom more]
        simp only [bind_tc_ok]
        obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
        have nextValue : next.val = position.val + 1 := by simpa using nextValue
        have nextBound : next.val ≤ nodes.val.length := by omega
        have counted := Decode.count_next nodes.val position.val more
        rw [←List.getD_eq_getElem nodes.val formula.Node.Bottom more] at counted
        have advance (after : Slice Bool) (rest : error.Budget) (nextCoordinate : Std.Usize)
            (sameCoordinate : nextCoordinate.val = layout.subject.query.formula.atoms.val +
              (nodes.val.take next.val).countP isImplication)
            (safe : Preserves current after 0 nodes.val.length) (consumed : Spent initial rest (used next.val))
            (currentLaw : ∀ reason, (basis.code.implicationAt reason).position.val = position.val →
              (basis.key ⟨source.val, inside⟩).2 reason = false → HasWitness basis raw ⟨source.val, inside⟩ reason) :
            inv (after, rest, nextCoordinate, next) ∧ nodes.val.length - next.val < nodes.val.length - position.val := by
          refine ⟨⟨nextBound, sameCoordinate, preserves_trans preserved safe, consumed, ?_⟩, by omega⟩
          rw [nextValue]
          exact covered_next basis raw _ _ earlier currentLaw
        cases node : nodes.val.getD position.val .Bottom with
        | Imp left right =>
          obtain ⟨reason, located, antecedent, consequent⟩ := reason_at basis ⟨position.val, more⟩ left right node
          have readBit := reason_bit basis source coordinate inside reason (by rw [located]; exact offset)
          simp only [dense.access.DenseSignature.impl.index, bind_tc_ok, readBit]
          have incremented : (nodes.val.take (position.val + 1)).countP isImplication =
              (nodes.val.take position.val).countP isImplication + 1 := by simpa only [node, isImplication, ite_true] using counted
          have nextUsed : used next.val = used position.val + 1 + cost := by
            simp only [used, nextValue, incremented, Nat.add_mul, Nat.one_mul]
            omega
          have width : layout.subject.query.formula.atoms.val + nodes.val.countP isImplication < Usize.numBits :=
            Access.signature_width_bound basis.sized
          have countBound := Decode.prefix_count nodes.val (position.val + 1)
          have coordinateFits : coordinate.val + 1 ≤ Usize.max := Access.coordinate_fits (by omega)
          obtain ⟨nextCoordinate, increment, coordinateValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := coordinate) (y := 1#usize) (by simpa using coordinateFits))
          have coordinateValue : nextCoordinate.val = coordinate.val + 1 := by simpa using coordinateValue
          have nextOffset : nextCoordinate.val = layout.subject.query.formula.atoms.val +
              (nodes.val.take next.val).countP isImplication := by rw [nextValue, incremented]; omega
          have sameReason {other : basis.code.Implications}
              (same : (basis.code.implicationAt other).position.val = position.val) : other = reason := by
            apply basis.code.implication_position_injective
            apply Fin.ext
            exact same.trans located.symm
          cases bitValue : (basis.key ⟨source.val, inside⟩).2 reason with
          | true =>
            simp only [ite_true, increment, advanced, bind_tc_ok, spec_ok]
            apply advance current chargedBudget nextCoordinate nextOffset (preserves_refl _ _ _)
              (spent_mono spentCharge (by rw [nextUsed]; omega))
            intro other same missing
            rw [sameReason same, bitValue] at missing
            cases missing
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            obtain ⟨⟨result, after⟩, searched, safe, outcome⟩ := supported_run basis raw capacity source inside
              reason left right antecedent consequent current chargedBudget
            rw [searched]
            simp only [bind_tc_ok, uncurry_apply_pair]
            cases result with
            | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, spec_ok]
              refine ⟨preserves_trans preserved safe, ?_⟩
              have refused : Refused nodes.val.length scratch.val.length chargedBudget cost refusal := by
                simpa only [preserved.1] using outcome
              apply refused_mono (refused_after spentCharge refused)
              rw [←nextUsed]
              exact usedBound next.val nextBound
            | Ok pair =>
              rcases pair with ⟨found, rest⟩
              obtain ⟨consumed, witness⟩ := outcome
              have totalSpent : Spent initial rest (used next.val) := by
                rw [nextUsed]
                exact spent_trans spentCharge consumed
              cases found with
              | true =>
                simp only [increment, advanced, bind_tc_ok]
                apply advance after rest nextCoordinate nextOffset safe totalSpent
                intro other same _
                rw [sameReason same]
                exact witness.mp rfl
              | false =>
                dsimp only
                exact ⟨preserves_trans preserved safe, spent_mono totalSpent (usedBound next.val nextBound),
                  lawful, reason, located.symm, bitValue, fun present => Bool.false_ne_true (witness.mpr present)⟩
        | Atom atom | Bottom | Top | And left right | Or left right =>
          have unchanged : (nodes.val.take (position.val + 1)).countP isImplication =
              (nodes.val.take position.val).countP isImplication := by
            simpa only [node, isImplication, Bool.false_eq_true, ite_false, Nat.add_zero] using counted
          have nextUsed : used next.val = used position.val + 1 := by
            simp only [used, nextValue, unchanged]
            omega
          simp only [advanced, bind_tc_ok, spec_ok]
          apply advance current chargedBudget coordinate (by rw [nextValue, unchanged]; exact offset)
            (preserves_refl _ _ _) (by rw [nextUsed]; exact spentCharge)
          intro reason located _
          exact False.elim (nonimplication basis ⟨position.val, more⟩ (by change isImplication (nodes.val.getD position.val .Bottom) = false; simp only [node, isImplication]) reason located)
    · have finished : position.val = nodes.val.length := by omega
      have noMore : ¬position < Slice.len layout.subject.query.formula.nodes := more
      simp only [noMore, ite_false, spec_ok]
      refine ⟨preserved, ?_, ?_⟩
      · simpa only [used, finished, List.take_length, totalCount] using spent
      · intro _ reason missing
        exact earlier reason (by rw [finished]; exact (basis.code.implicationAt reason).position.isLt) missing
  · exact ⟨by simp, by simp, preserves_refl _ _ _, ⟨by simp, by simp [used]⟩,
      fun _ impossible => by cases impossible⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.reason_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.reason_run
