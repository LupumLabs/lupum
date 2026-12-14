import MinervaOrder.ThresholdConfluence

/-!
# Quotient resource bounds

These are semantic carrier and strict-potential bounds, not machine allocation
policies. Zero heights contribute zero cuts and one coordinate value.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- The existing box represented as a product of bounded coordinate ordinals. -/
def boxEquiv (h : ι → ℕ) : Box h ≃ (∀ i, Fin (h i + 1)) where
  toFun x i := ⟨x.1 i, Nat.lt_succ_of_le (x.2 i)⟩
  invFun x := ⟨fun i => (x i).val, fun i => Nat.le_of_lt_succ (x i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Program

variable [Fintype ι]

/-- Total positive cut count, equal to the sum of quotient heights. -/
def cutCount (P : Program h) : ℕ := ∑ i, P.height i

/-- Exact quotient carrier size. -/
theorem quotient_card (P : Program h) : Nat.card (Box P.height) = ∏ i, (P.height i + 1) := by
  rw [Nat.card_congr (boxEquiv P.height), Nat.card_pi]
  simp only [Nat.card_fin]

/-- Exponential in explicit cuts, independently of numeric height magnitudes. -/
theorem quotient_card_le (P : Program h) : Nat.card (Box P.height) ≤ 2 ^ P.cutCount := by
  rw [P.quotient_card, cutCount, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => (show P.height i + 1 ≤ 2 ^ P.height i from Nat.lt_two_pow_self))

/-- Coordinate rank is a strict potential bounded by the total cut count. -/
theorem quotient_potential (P : Program h) (s : Box P.height) :
    IsPotential (unit P.quotient.net) s (fun x => ∑ i, x.1 i) P.cutCount where
  strict x _ i hne := by
    apply Finset.sum_lt_sum
    · intro j _
      exact le_unit P.quotient.net i x j
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [unit_of_enabled ((unit_ne_iff _ _ _).mp hne)]
      simp only [fire, raise_apply_self, Nat.lt_succ_self]
  bound x _ := Finset.sum_le_sum (fun i _ => x.2 i)

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Program.quotient_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.quotient_card

/-- info: 'MinervaOrder.Threshold.Program.quotient_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.quotient_card_le

/-- info: 'MinervaOrder.Threshold.Program.quotient_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.quotient_potential
