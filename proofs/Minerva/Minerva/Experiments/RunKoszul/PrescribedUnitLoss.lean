import Minerva.Experiments.RunKoszul.ClosureInterpolation
import Minerva.Experiments.RunKoszul.PairFaceEnvelope
import Minerva.Experiments.RunKoszul.UnitShiftCubes

/-!
# Prescribed unit-shift losses in six states

The two characteristics bound the removable support on the pair-top envelope.
The resulting seed generates the minimal zero context under the global
feasible closure for the fixed pair.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators
open ClosureInterpolation (removable signedCubeCoefficient)

universe v

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
variable [∀ state a b, Decidable (A.declared state a b)]

private def evenNames (weight : Event → ZMod 6) (K : Finset Event) : Finset Event :=
  K.filter (fun x => weight x = 2 ∨ weight x = 4)

private def threeNames (weight : Event → ZMod 6) (K : Finset Event) : Finset Event :=
  K.filter (fun x => weight x = 3)

/-- The bound counts names of weight two or four and names of weight three
inside the context. Repeated weights contribute separately. -/
def prescribedUnitSeedBound (weight : Event → ZMod 6) (K : Finset Event) : Nat :=
  min K.card (max 4 (min (evenNames weight K).card ((threeNames weight K).card + 1)))

/-- The two counted classes are disjoint. For at most eight contextual names,
at least one of the characteristic-specific bounds is at most four. -/
theorem prescribedUnitSeedBound_le_four_of_card_le_eight
    (weight : Event → ZMod 6) (K : Finset Event) (small : K.card ≤ 8) :
    prescribedUnitSeedBound weight K ≤ 4 := by
  have disjoint : Disjoint (evenNames weight K) (threeNames weight K) := by
    apply Finset.disjoint_left.mpr
    intro x even three
    have hEven := (Finset.mem_filter.mp even).2
    have hThree := (Finset.mem_filter.mp three).2
    rw [hThree] at hEven
    exact (by decide : ¬ ((3 : ZMod 6) = 2 ∨ (3 : ZMod 6) = 4)) hEven
  have total : (evenNames weight K).card + (threeNames weight K).card ≤ K.card := by
    rw [← Finset.card_union_of_disjoint disjoint]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  apply (Nat.min_le_right _ _).trans
  apply Nat.max_le.mpr
  refine ⟨le_rfl, ?_⟩
  by_cases smallEven : (evenNames weight K).card ≤ 4
  · exact (Nat.min_le_left _ _).trans smallEven
  · exact (Nat.min_le_right _ _).trans (by omega)

/-- In the prescribed mask, raising an actual square by the unit-weight
occurrence loses its declaration precisely at a zero base. -/
theorem SquareContext.unit_loss_iff_sum_eq_zero
    {total residual raised : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (context : SquareContext total residual hidden K a b raised) :
    (¬ A.declared raised.target a b) ↔ source + (∑ x ∈ K, weight x) = 0 := by
  obtain ⟨base, before, names, raise⟩ := context.base_ending inverse distinct ending
  have baseState := target_eq_sum_of_translations translation
    (before.distinct (distinct_of_snoc distinct ending))
  rw [names] at baseState
  rw [target_eq_add_of_snoc translation raise, baseState, hiddenOne, mask, not_not]
  exact ⟨fun eq => add_right_cancel (eq.trans (zero_add _).symm), fun eq => by rw [eq, zero_add]⟩

private def unitZeroIndicator (R : Type*) [CommRing R]
    (source : ZMod 6) (weight : Event → ZMod 6) (J : Finset Event) : R :=
  if source + (∑ x ∈ J, weight x) = 0 then 1 else 0

/-- The pair-top envelope supplies every vertex used to certify the degree.
Intersecting a global feasible superset with the reference recovers the
global closure law from the restricted interpolation. -/
private theorem exists_unit_seed_from_signed_cubes {R : Type*} [CommRing R] [Nontrivial R]
    {total residual : RunClass A source} {hidden a b : Event} {K₀ K : Finset Event} {degree : Nat}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (reference : FeasibleContext total residual hidden K₀ a b) (below : K ⊆ K₀)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0)
    (vanishes : ∀ ⦃T axes : Finset Event⦄, T ⊆ K → axes ⊆ T → degree < axes.card →
      (∀ S ⊆ axes, source + (∑ x ∈ T \ S, weight x) ≠ 1) →
      signedCubeCoefficient (unitZeroIndicator R source weight) T axes = 0) :
    ∃ X, X.card ≤ degree ∧ ContextClosure total residual hidden a b X K := by
  have residualDistinct := distinct_of_snoc distinct ending
  have referenceSquare : ActualSquare residual K₀ a b := by
    obtain ⟨_, context⟩ := reference
    exact context.square
  let envelope := PairFaceEnvelope residual K₀ a b
  let restricted (J : Finset Event) := FeasibleContext total residual hidden J a b ∧ J ⊆ K₀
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
  have cubes : ∀ ⦃T⦄, envelope T → T ⊆ K → degree < (removable envelope T).card →
      signedCubeCoefficient (unitZeroIndicator R source weight) T (removable envelope T) = 0 := by
    intro T member inside large
    apply vanishes inside (fun _ present => (ClosureInterpolation.mem_removable.mp present).1) large
    intro S selected
    apply (mask _).mp
    exact (ClosureInterpolation.sdiff_mem_of_subset_removable inter member selected).declared_sum
      inverse translation residualDistinct referenceSquare
  obtain ⟨X, selected, small, closes⟩ := ClosureInterpolation.exists_seed_of_cube_signed
    (unitZeroIndicator R source weight) inter lastDeletion feasibleInter
    (fun _ other => other.1.pairFaceEnvelope other.2) ⟨feasible, below⟩
    (by simp [unitZeroIndicator, zero])
    (fun _ other proper => by simp [unitZeroIndicator, minimal proper other.1]) cubes
  refine ⟨X, small, ⟨feasible, selected, ?_⟩⟩
  intro J other contains
  have withinReference : restricted (J ∩ K₀) :=
    ⟨other.inter inverse distinct ending reference, Finset.inter_subset_right⟩
  exact ((closes withinReference).mp (Finset.subset_inter contains (selected.trans below))).trans
    Finset.inter_subset_left

/-- Every inclusion-minimal feasible zero context below the supplied feasible
reference has a globally least feasible closure generated by a seed of size
at most the two characteristic bounds and the size of the context itself. -/
theorem exists_small_seed_of_minimal_prescribed_unit_loss
    {total residual : RunClass A source} {hidden a b : Event} {K₀ K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (reference : FeasibleContext total residual hidden K₀ a b) (below : K ⊆ K₀)
    (feasible : FeasibleContext total residual hidden K a b)
    (zero : source + (∑ x ∈ K, weight x) = 0)
    (minimal : ∀ ⦃J⦄, J ⊂ K → FeasibleContext total residual hidden J a b →
      source + (∑ x ∈ J, weight x) ≠ 0) :
    ∃ X raised, X.card ≤ prescribedUnitSeedBound weight K ∧ ContextClosure total residual hidden a b X K ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b := by
  let evenCount := (evenNames weight K).card
  let threeCount := (threeNames weight K).card
  have evenBound : ∃ X, X.card ≤ max 4 evenCount ∧ ContextClosure total residual hidden a b X K := by
    apply exists_unit_seed_from_signed_cubes (R := ZMod 2) translation inverse distinct ending mask
      reference below feasible zero minimal
    intro T axes inside included large avoids
    have bad : ∃ x ∈ axes, weight x ≠ 2 ∧ weight x ≠ 4 := by
      by_contra none
      have onlyEven : axes ⊆ evenNames weight K := by
        intro x member
        refine Finset.mem_filter.mpr ⟨inside (included member), ?_⟩
        by_contra nonEven
        exact none ⟨x, member, fun two => nonEven (Or.inl two), fun four => nonEven (Or.inr four)⟩
      have atMost : axes.card ≤ evenCount := Finset.card_le_card onlyEven
      omega
    simpa only [signedCubeCoefficient, unitZeroIndicator] using
      UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_two source weight included
        ((Nat.le_max_left _ _).trans_lt large) avoids bad
  have threeBound : ∃ X, X.card ≤ max 4 (threeCount + 1) ∧
      ContextClosure total residual hidden a b X K := by
    apply exists_unit_seed_from_signed_cubes (R := ZMod 3) translation inverse distinct ending mask
      reference below feasible zero minimal
    intro T axes inside included large avoids
    have within : (axes.filter (fun x => weight x = 3)).card ≤ threeCount :=
      Finset.card_le_card (Finset.filter_subset_filter _ (included.trans inside))
    have partition : (axes.filter (fun x => weight x = 3)).card +
        (axes.filter (fun x => weight x ≠ 3)).card = axes.card :=
      Finset.card_filter_add_card_filter_not (s := axes) (fun x => weight x = 3)
    have bad : 1 < (axes.filter (fun x => weight x ≠ 3)).card := by omega
    simpa only [signedCubeCoefficient, unitZeroIndicator] using
      UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_three source weight included
        ((Nat.le_max_left _ _).trans_lt large) avoids bad
  obtain ⟨raised, context⟩ := feasible
  have lost := (context.unit_loss_iff_sum_eq_zero translation inverse distinct ending hiddenOne mask).mpr zero
  by_cases evenSmaller : evenCount ≤ threeCount + 1
  · obtain ⟨X, small, closure⟩ := evenBound
    unfold prescribedUnitSeedBound
    rw [min_eq_left evenSmaller]
    exact ⟨X, raised, Nat.le_min_of_le_of_le (Finset.card_le_card closure.contains) small, closure, context, lost⟩
  · obtain ⟨X, small, closure⟩ := threeBound
    unfold prescribedUnitSeedBound
    rw [min_eq_right (Nat.le_of_not_ge evenSmaller)]
    exact ⟨X, raised, Nat.le_min_of_le_of_le (Finset.card_le_card closure.contains) small, closure, context, lost⟩

/-- A feasible zero reference supplies a bounded seed for the same pair and
a named residual append whose lift is blocked. -/
theorem exists_bounded_prescribed_unit_loss
    {total residual : RunClass A source} {hidden a b : Event} {K₀ : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (hiddenOne : weight hidden = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (reference : FeasibleContext total residual hidden K₀ a b)
    (referenceZero : source + (∑ x ∈ K₀, weight x) = 0) :
    ∃ K X raised, K ⊆ K₀ ∧ X.card ≤ prescribedUnitSeedBound weight K ∧
      ContextClosure total residual hidden a b X K ∧ source + (∑ x ∈ K, weight x) = 0 ∧
      SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b ∧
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
  obtain ⟨X, raised, small, closure, context, lost⟩ :=
    exists_small_seed_of_minimal_prescribed_unit_loss translation inverse distinct ending hiddenOne mask
      reference below feasible zero minimal
  exact ⟨K, X, raised, below, small, closure, zero, context, lost,
    edge_obstruction_of_lost_declaration inverse distinct ending context lost⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribedUnitSeedBound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribedUnitSeedBound

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribedUnitSeedBound_le_four_of_card_le_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.prescribedUnitSeedBound_le_four_of_card_le_eight

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.unit_loss_iff_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.unit_loss_iff_sum_eq_zero

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_small_seed_of_minimal_prescribed_unit_loss

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_prescribed_unit_loss
