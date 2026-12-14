import Minerva.Experiments.RunKoszul.ClosureInterpolation
import Minerva.Experiments.RunKoszul.PairFaceEnvelope
import Minerva.Experiments.RunKoszul.SixStateParity

/-!
# Three generators for a prescribed lost pair in six states

Parity applies to actual pair-top faces below the reference. Feasibility
also asks for the hidden face, and the least feasible superset of a seed
gives the closure for the original pair.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators
open SixStateParity (zeroIndicator)

universe v

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- With the exact pair mask and the hidden weight two, the raised
declaration fails precisely when the actual base state is zero. -/
theorem SquareContext.lost_iff_sum_eq_zero
    {total residual raised : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenTwo : weight hidden = 2) (mask : ∀ state, A.declared state a b ↔ state ≠ 2)
    (context : SquareContext total residual hidden K a b raised) :
    (¬ A.declared raised.target a b) ↔ source + (∑ x ∈ K, weight x) = 0 := by
  obtain ⟨base, before, names, raise⟩ := context.base_ending inverse distinct ending
  have baseState := target_eq_sum_of_translations translation
    (before.distinct (distinct_of_snoc distinct ending))
  rw [names] at baseState
  rw [target_eq_add_of_snoc translation raise, baseState, hiddenTwo, mask, not_not]
  exact ⟨fun eq => add_right_cancel (eq.trans (zero_add _).symm), fun eq => by rw [eq, zero_add]⟩

/-- Every inclusion-minimal feasible zero-state context below a feasible
reference is the closure of at most three names for the prescribed pair.
The closure uses all feasible contexts for that pair. -/
theorem exists_small_seed_of_minimal_prescribed_loss
    {total residual : RunClass A source} {hidden a b : Event} {K₀ K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (mask : ∀ state, A.declared state a b ↔ state ≠ 2)
    (reference : FeasibleContext total residual hidden K₀ a b) (below : K ⊆ K₀)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0) :
    ∃ X, X.card ≤ 3 ∧ ContextClosure total residual hidden a b X K := by
  have residualDistinct := distinct_of_snoc distinct ending
  have referenceSquare : ActualSquare residual K₀ a b := by
    obtain ⟨_, context⟩ := reference
    exact context.square
  let envelope := PairFaceEnvelope residual K₀ a b
  let restricted (J : Finset Event) := FeasibleContext total residual hidden J a b ∧ J ⊆ K₀
  let indicator (J : Finset Event) := zeroIndicator (source + (∑ x ∈ J, weight x))
  have inter : ∀ ⦃H T⦄, envelope H → envelope T → envelope (H ∩ T) := by
    intro H T left right
    exact left.inter inverse residualDistinct right
  have lastDeletion : ∀ ⦃H T⦄, envelope H → envelope T → H ⊂ T →
      ∃ x ∈ T, x ∉ H ∧ envelope (T.erase x) := by
    intro H T left right proper
    exact PairFaceEnvelope.exists_erase inverse residualDistinct referenceSquare left right proper
  have feasibleInter : ∀ ⦃H T⦄, restricted H → restricted T → restricted (H ∩ T) := by
    intro H T left right
    exact ⟨left.1.inter inverse distinct ending right.1, Finset.inter_subset_left.trans left.2⟩
  have parity : ∀ ⦃T⦄, envelope T → T ⊆ K → 3 < (ClosureInterpolation.removable envelope T).card →
      (∑ S ∈ (ClosureInterpolation.removable envelope T).powerset, indicator (T \ S)) = 0 := by
    intro T member _ large
    apply SixStateParity.sum_zeroIndicator_sdiff_eq_zero source weight
      (fun _ present => (ClosureInterpolation.mem_removable.mp present).1) large
    intro S selected
    exact PairFaceEnvelope.avoids_two translation inverse residualDistinct referenceSquare mask
      (ClosureInterpolation.sdiff_mem_of_subset_removable inter member selected)
  obtain ⟨X, selected, small, closes⟩ := ClosureInterpolation.exists_seed_of_cube_parity
    indicator inter lastDeletion feasibleInter (fun _ other => other.1.pairFaceEnvelope other.2)
    ⟨feasible, below⟩ (by simp [indicator, zero, zeroIndicator])
    (fun _ other proper => by simp [indicator, zeroIndicator, minimal proper other.1]) parity
  refine ⟨X, small, ⟨feasible, selected, ?_⟩⟩
  intro J other contains
  have withinReference : restricted (J ∩ K₀) :=
    ⟨other.inter inverse distinct ending reference, Finset.inter_subset_right⟩
  exact ((closes withinReference).mp (Finset.subset_inter contains (selected.trans below))).trans
    Finset.inter_subset_left

/-- A feasible zero-state reference contains a loss for the supplied pair
generated by at most three names. The same losing square supplies a named
residual append whose lift is blocked. -/
theorem exists_bounded_prescribed_loss
    {total residual : RunClass A source} {hidden a b : Event} {K₀ : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenTwo : weight hidden = 2) (mask : ∀ state, A.declared state a b ↔ state ≠ 2)
    (reference : FeasibleContext total residual hidden K₀ a b)
    (referenceZero : source + (∑ x ∈ K₀, weight x) = 0) :
    ∃ K X raised, K ⊆ K₀ ∧ X.card ≤ 3 ∧ ContextClosure total residual hidden a b X K ∧
      source + (∑ x ∈ K, weight x) = 0 ∧ SquareContext total residual hidden K a b raised ∧
      ¬ A.declared raised.target a b ∧
      (EdgeObstruction total residual hidden K a ∨
        EdgeObstruction total residual hidden K b ∨
        EdgeObstruction total residual hidden (insert a K) b) := by
  classical
  let losesAt (n : Nat) := ∃ K : Finset Event, K.card = n ∧ K ⊆ K₀ ∧
    FeasibleContext total residual hidden K a b ∧ source + (∑ x ∈ K, weight x) = 0
  have someLoss : ∃ n, losesAt n :=
    ⟨K₀.card, K₀, rfl, Finset.Subset.rfl, reference, referenceZero⟩
  obtain ⟨K, size, below, feasible, zero⟩ := Nat.find_spec someLoss
  have minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0 := by
    intro J proper possible zeroJ
    exact Nat.find_min someLoss (size ▸ Finset.card_lt_card proper)
      ⟨J, rfl, (Finset.ssubset_iff_subset_ne.mp proper).1.trans below, possible, zeroJ⟩
  obtain ⟨X, small, closure⟩ :=
    exists_small_seed_of_minimal_prescribed_loss translation inverse distinct ending mask
      reference below feasible zero minimal
  obtain ⟨raised, context⟩ := feasible
  have lost := (context.lost_iff_sum_eq_zero translation inverse distinct ending hiddenTwo mask).mpr zero
  exact ⟨K, X, raised, below, small, closure, zero, context, lost,
    edge_obstruction_of_lost_declaration inverse distinct ending context lost⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.lost_iff_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.lost_iff_sum_eq_zero

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_loss

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_loss
