/-
Finite-support observations shared by the semantic and source-contact layers.

`Support` denotes a finite set of positive counters. The definitions remain
total on every `Finset Nat`; callers state positivity or representation
invariants separately.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat

namespace MinervaOrder

namespace FiniteSupport

/-- A finite counter support. -/
abbrev Support := Finset Nat

/-- The greatest gap-free, one-based prefix contained in a support. -/
def floor (support : Support) : Nat :=
  Nat.findGreatest (fun n => Finset.Icc 1 n ⊆ support) support.card

/-- Counters above the gap-free prefix. -/
def excess (support : Support) : Nat :=
  support.card - floor support

/-- Starts of positive components other than the component anchored at one. -/
def exceptionStarts (support : Support) : Support :=
  support.filter fun dot =>
    1 < dot ∧ dot.pred ∉ support

/-- Right endpoints of adjacent pairs owned exclusively by opposite inputs. -/
def oppositeExclusiveAdjacencyRights (left right : Support) : Support :=
  (left ∪ right).filter fun dot =>
    1 < dot ∧
      ((dot ∈ left \ right ∧ dot.pred ∈ right \ left) ∨
        (dot ∈ right \ left ∧ dot.pred ∈ left \ right))

@[simp]
theorem mem_exceptionStarts {support : Support} {dot : Nat} :
    dot ∈ exceptionStarts support ↔
      dot ∈ support ∧ 1 < dot ∧ dot.pred ∉ support := by
  simp [exceptionStarts]

@[simp]
theorem mem_oppositeExclusiveAdjacencyRights
    {left right : Support} {dot : Nat} :
    dot ∈ oppositeExclusiveAdjacencyRights left right ↔
      1 < dot ∧
        ((dot ∈ left \ right ∧ dot.pred ∈ right \ left) ∨
          (dot ∈ right \ left ∧ dot.pred ∈ left \ right)) := by
  simp only [oppositeExclusiveAdjacencyRights, Finset.mem_filter,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · exact fun member => member.2
  · intro property
    refine ⟨?_, property⟩
    rcases property.2 with leftToRight | rightToLeft
    · exact Or.inl leftToRight.1.1
    · exact Or.inr rightToLeft.1.1

@[simp]
theorem oppositeExclusiveAdjacencyRights_comm (left right : Support) :
    oppositeExclusiveAdjacencyRights left right =
      oppositeExclusiveAdjacencyRights right left := by
  ext dot
  simp only [mem_oppositeExclusiveAdjacencyRights]
  tauto

@[simp]
theorem oppositeExclusiveAdjacencyRights_self (support : Support) :
    oppositeExclusiveAdjacencyRights support support = ∅ := by
  ext dot
  simp

/-- The selected prefix is contained in the support. -/
theorem floor_subset (support : Support) :
    Finset.Icc 1 (floor support) ⊆ support := by
  have empty : Finset.Icc 1 0 ⊆ support := by
    rw [Finset.Icc_eq_empty (by omega)]
    exact Finset.empty_subset support
  exact Nat.findGreatest_spec
    (P := fun n => Finset.Icc 1 n ⊆ support) (Nat.zero_le _) empty

/-- Floor-relative starts coincide with the floor-free boundary. -/
theorem mem_exceptionStarts_iff_above_floor
    {support : Support} {dot : Nat} :
    dot ∈ exceptionStarts support ↔
      dot ∈ support ∧ floor support + 1 < dot ∧ dot.pred ∉ support := by
  rw [mem_exceptionStarts]
  constructor
  · rintro ⟨member, positive, predecessorAbsent⟩
    refine ⟨member, ?_, predecessorAbsent⟩
    by_contra bounded
    apply predecessorAbsent
    apply floor_subset support
    simp only [Finset.mem_Icc]
    have dotLe : dot ≤ (floor support).succ := by omega
    exact ⟨(Nat.le_pred_iff_lt (by omega)).mpr positive,
      Nat.pred_le_iff.mpr dotLe⟩
  · rintro ⟨member, aboveFloor, predecessorAbsent⟩
    exact ⟨member, by omega, predecessorAbsent⟩

/-- Any contained prefix bounds the selected floor from below. -/
theorem le_floor {support : Support} {n : Nat}
    (subset : Finset.Icc 1 n ⊆ support) : n ≤ floor support := by
  refine Nat.le_findGreatest ?_ subset
  calc
    n = (Finset.Icc 1 n).card := by rw [Nat.card_Icc]; omega
    _ ≤ support.card := Finset.card_le_card subset

/-- The floor never exceeds the support cardinality. -/
theorem floor_le_card (support : Support) : floor support ≤ support.card :=
  Nat.findGreatest_le support.card

/-- Floor is monotone under inclusion. -/
theorem floor_mono {left right : Support} (subset : left ⊆ right) :
    floor left ≤ floor right :=
  le_floor ((floor_subset left).trans subset)

/-- A union component starts only where one of its inputs starts. -/
theorem exceptionStarts_union_subset (left right : Support) :
    exceptionStarts (left ∪ right) ⊆
      exceptionStarts left ∪ exceptionStarts right := by
  intro dot member
  simp only [mem_exceptionStarts, Finset.mem_union] at member ⊢
  rcases member.1 with leftMember | rightMember
  · exact Or.inl ⟨leftMember, member.2.1, fun predecessor =>
      member.2.2 (Or.inl predecessor)⟩
  · exact Or.inr ⟨rightMember, member.2.1, fun predecessor =>
      member.2.2 (Or.inr predecessor)⟩

/-- Residual component count is subadditive under union. -/
theorem exceptionStarts_union_card_le (left right : Support) :
    (exceptionStarts (left ∪ right)).card ≤
      (exceptionStarts left).card + (exceptionStarts right).card :=
  (Finset.card_le_card (exceptionStarts_union_subset left right)).trans
    (Finset.card_union_le (exceptionStarts left) (exceptionStarts right))

/-- Touching singleton components show the union bound is not an equality. -/
theorem exceptionStarts_union_not_additive :
    ∃ left right : Support,
      (exceptionStarts (left ∪ right)).card <
        (exceptionStarts left).card + (exceptionStarts right).card :=
  ⟨{2}, {3}, by decide⟩

private def exceptionStartBit (support : Support) (dot : Nat) : Nat :=
  if 1 < dot ∧ dot ∈ support ∧ dot.pred ∉ support then 1 else 0

private def oppositeExclusiveAdjacencyBit
    (left right : Support) (dot : Nat) : Nat :=
  if 1 < dot ∧
      ((dot ∈ left \ right ∧ dot.pred ∈ right \ left) ∨
        (dot ∈ right \ left ∧ dot.pred ∈ left \ right))
    then 1
    else 0

private theorem exceptionStartBit_exchange
    (left right : Support) (dot : Nat) :
    exceptionStartBit left dot + exceptionStartBit right dot =
      exceptionStartBit (left ∪ right) dot +
        exceptionStartBit (left ∩ right) dot +
          oppositeExclusiveAdjacencyBit left right dot := by
  by_cases positive : 1 < dot
  · by_cases dotLeft : dot ∈ left
    <;> by_cases dotRight : dot ∈ right
    <;> by_cases predecessorLeft : dot - 1 ∈ left
    <;> by_cases predecessorRight : dot - 1 ∈ right
    <;> simp [exceptionStartBit, oppositeExclusiveAdjacencyBit,
      positive, dotLeft, dotRight, predecessorLeft, predecessorRight]
  · simp [exceptionStartBit, oppositeExclusiveAdjacencyBit, positive]

private theorem exceptionStarts_card_eq_sum
    (support ambient : Support) (subset : support ⊆ ambient) :
    (exceptionStarts support).card =
      ∑ dot ∈ ambient, exceptionStartBit support dot := by
  rw [exceptionStarts, Finset.card_filter]
  calc
    (∑ dot ∈ support, if 1 < dot ∧ dot.pred ∉ support then 1 else 0) =
        ∑ dot ∈ support, exceptionStartBit support dot := by
      apply Finset.sum_congr rfl
      intro dot member
      simp [exceptionStartBit, member]
    _ = ∑ dot ∈ ambient, exceptionStartBit support dot :=
      Finset.sum_subset subset fun dot _ absent => by
        simp [exceptionStartBit, absent]

private theorem oppositeExclusiveAdjacencyRights_card_eq_sum
    (left right : Support) :
    (oppositeExclusiveAdjacencyRights left right).card =
      ∑ dot ∈ left ∪ right,
        oppositeExclusiveAdjacencyBit left right dot := by
  rw [oppositeExclusiveAdjacencyRights, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro dot _
  rfl

/-- Residual starts satisfy an exact union-intersection exchange law. -/
theorem exceptionStarts_exchange (left right : Support) :
    (exceptionStarts left).card + (exceptionStarts right).card =
      (exceptionStarts (left ∪ right)).card +
        (exceptionStarts (left ∩ right)).card +
          (oppositeExclusiveAdjacencyRights left right).card := by
  rw [exceptionStarts_card_eq_sum left (left ∪ right)
      Finset.subset_union_left,
    exceptionStarts_card_eq_sum right (left ∪ right)
      Finset.subset_union_right,
    exceptionStarts_card_eq_sum (left ∪ right) (left ∪ right)
      Finset.Subset.rfl,
    exceptionStarts_card_eq_sum (left ∩ right) (left ∪ right)
      (Finset.inter_subset_left.trans Finset.subset_union_left),
    oppositeExclusiveAdjacencyRights_card_eq_sum]
  calc
    (∑ dot ∈ left ∪ right, exceptionStartBit left dot) +
        ∑ dot ∈ left ∪ right, exceptionStartBit right dot =
      ∑ dot ∈ left ∪ right,
        (exceptionStartBit left dot + exceptionStartBit right dot) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ dot ∈ left ∪ right,
        ((exceptionStartBit (left ∪ right) dot +
            exceptionStartBit (left ∩ right) dot) +
          oppositeExclusiveAdjacencyBit left right dot) := by
      apply Finset.sum_congr rfl
      intro dot _
      exact exceptionStartBit_exchange left right dot
    _ = (∑ dot ∈ left ∪ right,
          (exceptionStartBit (left ∪ right) dot +
            exceptionStartBit (left ∩ right) dot)) +
        ∑ dot ∈ left ∪ right,
          oppositeExclusiveAdjacencyBit left right dot := by
      rw [Finset.sum_add_distrib]
    _ = (∑ dot ∈ left ∪ right,
          exceptionStartBit (left ∪ right) dot) +
        (∑ dot ∈ left ∪ right,
          exceptionStartBit (left ∩ right) dot) +
        ∑ dot ∈ left ∪ right,
          oppositeExclusiveAdjacencyBit left right dot := by
      rw [Finset.sum_add_distrib]

/-- Residual component count is submodular. -/
theorem exceptionStarts_inter_card_add_union_card_le (left right : Support) :
    (exceptionStarts (left ∩ right)).card +
        (exceptionStarts (left ∪ right)).card ≤
      (exceptionStarts left).card + (exceptionStarts right).card := by
  have exchange := exceptionStarts_exchange left right
  omega

/-- A complete prefix has its endpoint as floor. -/
theorem floor_Icc (n : Nat) : floor (Finset.Icc 1 n) = n := by
  refine le_antisymm ?_ (le_floor Finset.Subset.rfl)
  have bounded := floor_le_card (Finset.Icc 1 n)
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at bounded

/-- Intersection takes the smaller floor. -/
theorem floor_inter (left right : Support) :
    floor (left ∩ right) = min (floor left) (floor right) := by
  refine le_antisymm (le_min (floor_mono Finset.inter_subset_left)
    (floor_mono Finset.inter_subset_right)) (le_floor ?_)
  refine Finset.subset_inter ?_ ?_
  · exact (Finset.Icc_subset_Icc_right (min_le_left _ _)).trans
      (floor_subset left)
  · exact (Finset.Icc_subset_Icc_right (min_le_right _ _)).trans
      (floor_subset right)

/-- Union dominates the deeper input floor. -/
theorem max_floor_le_floor_union (left right : Support) :
    max (floor left) (floor right) ≤ floor (left ∪ right) :=
  max_le (floor_mono Finset.subset_union_left)
    (floor_mono Finset.subset_union_right)

/-- Floor is supermodular. -/
theorem floor_supermodular (left right : Support) :
    floor left + floor right ≤ floor (left ∪ right) + floor (left ∩ right) := by
  have unionBound := max_floor_le_floor_union left right
  have intersection := floor_inter left right
  rcases le_total (floor left) (floor right) with ordered | ordered
  · rw [max_eq_right ordered] at unionBound
    rw [min_eq_left ordered] at intersection
    omega
  · rw [max_eq_left ordered] at unionBound
    rw [min_eq_right ordered] at intersection
    omega

/-- Union and intersection exchange excess against prefix advance. -/
theorem exchange_balance (left right : Support) :
    excess (left ∪ right) + excess (left ∩ right) + floor (left ∪ right)
      = excess left + excess right + max (floor left) (floor right) := by
  have modular := Finset.card_union_add_card_inter left right
  have intersection := floor_inter left right
  have unionFloor := floor_le_card (left ∪ right)
  have intersectionFloor := floor_le_card (left ∩ right)
  have leftFloor := floor_le_card left
  have rightFloor := floor_le_card right
  simp only [excess]
  rcases le_total (floor left) (floor right) with ordered | ordered
  · rw [max_eq_right ordered]
    rw [min_eq_left ordered] at intersection
    omega
  · rw [max_eq_left ordered]
    rw [min_eq_right ordered] at intersection
    omega

/-- Excess is submodular. -/
theorem excess_submodular (left right : Support) :
    excess (left ∪ right) + excess (left ∩ right) ≤ excess left + excess right := by
  have balance := exchange_balance left right
  have unionBound := max_floor_le_floor_union left right
  omega

/-- Filling the first hole can lower excess. -/
theorem excess_not_monotone :
    ∃ left right : Support, left ⊆ right ∧ excess right < excess left :=
  ⟨{2}, {1, 2}, by decide, by decide⟩

end FiniteSupport

end MinervaOrder

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.FiniteSupport.mem_exceptionStarts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.mem_exceptionStarts

/-- info: 'MinervaOrder.FiniteSupport.mem_oppositeExclusiveAdjacencyRights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.mem_oppositeExclusiveAdjacencyRights

/-- info: 'MinervaOrder.FiniteSupport.oppositeExclusiveAdjacencyRights_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.oppositeExclusiveAdjacencyRights_comm

/-- info: 'MinervaOrder.FiniteSupport.oppositeExclusiveAdjacencyRights_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.oppositeExclusiveAdjacencyRights_self

/-- info: 'MinervaOrder.FiniteSupport.floor_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_subset

/-- info: 'MinervaOrder.FiniteSupport.mem_exceptionStarts_iff_above_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.mem_exceptionStarts_iff_above_floor

/-- info: 'MinervaOrder.FiniteSupport.le_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.le_floor

/-- info: 'MinervaOrder.FiniteSupport.floor_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_le_card

/-- info: 'MinervaOrder.FiniteSupport.floor_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_mono

/-- info: 'MinervaOrder.FiniteSupport.exceptionStarts_union_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exceptionStarts_union_subset

/-- info: 'MinervaOrder.FiniteSupport.exceptionStarts_union_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exceptionStarts_union_card_le

/-- info: 'MinervaOrder.FiniteSupport.exceptionStarts_union_not_additive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exceptionStarts_union_not_additive

/-- info: 'MinervaOrder.FiniteSupport.exceptionStarts_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exceptionStarts_exchange

/-- info: 'MinervaOrder.FiniteSupport.exceptionStarts_inter_card_add_union_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exceptionStarts_inter_card_add_union_card_le

/-- info: 'MinervaOrder.FiniteSupport.floor_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_Icc

/-- info: 'MinervaOrder.FiniteSupport.floor_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_inter

/-- info: 'MinervaOrder.FiniteSupport.max_floor_le_floor_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.max_floor_le_floor_union

/-- info: 'MinervaOrder.FiniteSupport.floor_supermodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.floor_supermodular

/-- info: 'MinervaOrder.FiniteSupport.exchange_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.exchange_balance

/-- info: 'MinervaOrder.FiniteSupport.excess_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.excess_submodular

/-- info: 'MinervaOrder.FiniteSupport.excess_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteSupport.excess_not_monotone
