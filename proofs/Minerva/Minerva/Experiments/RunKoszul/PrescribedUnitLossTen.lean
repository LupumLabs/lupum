import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenBridge
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenVerified
import Mathlib.Order.Minimal

/-!
# The ten-name frontier for prescribed unit-shift losses

The checked deletion profiles extend the four-generator bound to ten
contextual names. A feasible zero through that size yields a minimal base
for the prescribed pair and a named blocked append.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators

universe v

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- A minimal feasible zero context on at most ten names has a global
generator of size at most four and loses the prescribed declaration after
appending the hidden unit. -/
theorem exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_ten
    {total residual : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (small : K.card ≤ 10) :
    ∃ X raised, X.card ≤ 4 ∧ ContextClosure total residual hidden a b X K ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b := by
  obtain ⟨X, bounded, closes⟩ := exists_seed_of_minimal_prescribed_unit_zero_of_profiles_excluded
    TenDeletion.profiles_excluded translation inverse distinct ending hiddenOne mask feasible zero minimal small
  obtain ⟨raised, context⟩ := feasible
  exact ⟨X, raised, bounded, closes, context,
    (context.unit_loss_iff_sum_eq_zero translation inverse distinct ending hiddenOne mask).mpr zero⟩

/-- A feasible zero reference with at most ten names supplies a minimal
feasible zero for the same pair, a four-name generator and a named blocked
append. -/
theorem exists_bounded_prescribed_unit_loss_of_card_le_ten
    {total residual : RunClass A source} {hidden a b : Event} {K₀ : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (reference : FeasibleContext total residual hidden K₀ a b)
    (referenceZero : source + (∑ x ∈ K₀, weight x) = 0) (small : K₀.card ≤ 10) :
    ∃ K X raised, K ⊆ K₀ ∧ X.card ≤ 4 ∧ ContextClosure total residual hidden a b X K ∧
      source + (∑ x ∈ K, weight x) = 0 ∧
      (∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
        source + (∑ x ∈ J, weight x) ≠ 0) ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b ∧
      (EdgeObstruction total residual hidden K a ∨
        EdgeObstruction total residual hidden K b ∨
        EdgeObstruction total residual hidden (insert a K) b) := by
  let loses (J : Finset Event) := J ⊆ K₀ ∧ FeasibleContext total residual hidden J a b ∧
    source + (∑ x ∈ J, weight x) = 0
  obtain ⟨K, minimalLoss⟩ := exists_minimal_of_wellFoundedLT loses
    ⟨K₀, Finset.Subset.rfl, reference, referenceZero⟩
  obtain ⟨below, feasible, zero⟩ := minimalLoss.prop
  have minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0 := by
    intro J proper possible zeroJ
    exact minimalLoss.not_prop_of_lt proper
      ⟨(Finset.ssubset_iff_subset_ne.mp proper).1.trans below, possible, zeroJ⟩
  obtain ⟨X, raised, bounded, closes, context, lost⟩ :=
    exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_ten
      translation inverse distinct ending hiddenOne mask feasible zero minimal
      ((Finset.card_le_card below).trans small)
  exact ⟨K, X, raised, below, bounded, closes, zero, minimal, context, lost,
    edge_obstruction_of_lost_declaration inverse distinct ending context lost⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss_of_card_le_ten

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss_of_card_le_ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss_of_card_le_ten
