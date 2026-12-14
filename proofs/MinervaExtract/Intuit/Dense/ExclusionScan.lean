import Intuit.Dense.ExclusionRow

/-! The source scan validates the complete admitted table without interpreting missing records as realizable. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

def scanCost (layout : dense.DenseLayout) : ℕ := layout.signatures.val * (1 + rowCost layout)

theorem scan_run {layout : dense.DenseLayout} (basis : Basis layout) {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.exclusions.scan layout raw scratch initial = ok pair ∧
      Outcome layout.subject.query.formula.nodes.val.length scratch initial (scanCost layout)
        (∀ i, meaning.Slot i) pair := by
  unfold dense.exclusions.scan dense.exclusions.scan_loop
  let cost := 1 + rowCost layout
  let inv := fun state : Slice Bool × error.Budget × Std.Usize =>
    state.2.2.val ≤ layout.signatures.val ∧ Preserves scratch state.1 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial state.2.1 (state.2.2.val * cost) ∧ ∀ i, i.val < state.2.2.val → meaning.Slot i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.signatures.val - state.2.2.val)
  · rintro ⟨current, budget, position⟩ ⟨bound, preserved, spent, checked⟩
    dsimp only [Prod.fst, Prod.snd] at bound preserved spent checked ⊢
    rw [dense.exclusions.scan_loop.body]
    by_cases inside : position < Slice.len raw
    · have before : position.val < layout.signatures.val := by
        change position.val < raw.val.length at inside
        rw [meaning.length] at inside
        exact inside
      have stepBound : position.val * cost + (1 + rowCost layout) ≤ scanCost layout := by
        change position.val * cost + cost ≤ layout.signatures.val * cost
        calc
          _ = (position.val + 1) * cost := by simp only [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right cost before
      simp only [if_pos inside]
      obtain ⟨result, charged, outcome⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        refine ⟨preserved, Or.inl ⟨outcome.1, ?_⟩⟩
        have available := spent.2
        have empty : budget.remaining.val = 0 := outcome.2
        dsimp only [scanCost, cost] at stepBound available
        change initial.remaining.val < layout.signatures.val * (1 + rowCost layout)
        omega
      | Ok chargedBudget =>
        have chargedCost : Spent budget chargedBudget 1 := ⟨by omega, by omega⟩
        have prefixCost := spent_trans spent chargedCost
        rw [slice_index raw position none inside]
        simp only [bind_tc_ok]
        obtain ⟨⟨result, after⟩, actual, safe, outcome⟩ := row_run basis meaning position before current chargedBudget
        rw [actual]
        simp only [bind_tc_ok, uncurry_apply_pair]
        cases result with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          refine ⟨preserves_trans preserved safe, ?_⟩
          have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length chargedBudget
              (rowCost layout) refusal := by simpa only [preserved.1] using outcome
          exact refused_mono (refused_after prefixCost refused) (by simpa only [Nat.add_assoc] using stepBound)
        | Ok pair =>
          rcases pair with ⟨flag, rest⟩
          simp only [bind_tc_ok, uncurry_apply_pair]
          have total := spent_trans prefixCost outcome.1
          cases flag with
          | false =>
            simp only [Bool.false_eq_true, ite_false, spec_ok]
            exact ⟨preserves_trans preserved safe,
              spent_mono total (by simpa only [Nat.add_assoc] using stepBound),
              iff_of_false Bool.false_ne_true (fun all => Bool.false_ne_true (outcome.2.mpr (all ⟨position.val, before⟩)))⟩
          | true =>
            simp only [ite_true]
            obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq raw; scalar_tac))
            have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
            rw [advanced]
            simp only [bind_tc_ok, spec_ok]
            have totalSpent : Spent initial rest (next.val * cost) := by
              rw [nextPosition, Nat.add_mul, Nat.one_mul]
              simpa only [Nat.add_assoc] using total
            refine ⟨⟨by dsimp; omega, preserves_trans preserved safe, totalSpent, ?_⟩, by omega⟩
            intro i beforeNext
            by_cases earlier : i.val < position.val
            · exact checked i earlier
            · have same : i = ⟨position.val, before⟩ := by
                apply Fin.ext
                change i.val = position.val
                dsimp at beforeNext
                omega
              exact same ▸ outcome.2.mp rfl
    · have finished : position.val = layout.signatures.val := by
        change ¬position.val < raw.val.length at inside
        rw [meaning.length] at inside
        omega
      simp only [if_neg inside, spec_ok, Outcome]
      exact ⟨preserved, by simpa only [finished, cost, scanCost] using spent,
        iff_of_true True.intro (fun i => checked i (by rw [finished]; exact i.isLt))⟩
  · exact ⟨by simp, preserves_refl _ _ _, ⟨by simp, by simp⟩, fun _ impossible => by cases impossible⟩

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.scan_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.scan_run
