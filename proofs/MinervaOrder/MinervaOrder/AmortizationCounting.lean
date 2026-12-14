/-
Finite counting for the failed-level race.

The deterministic core keeps absence explicit. An arrival rank is
either a zero-based position or `never`; `never` is the point at
infinity for race comparisons. This avoids sentinel arithmetic and
makes the no-blocker and never-covered cases total.
-/
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import MinervaOrder.Amortization

namespace MinervaOrder

namespace Amortization

namespace Counting

open FiniteSupport GradeAbstraction VectorShell
open scoped BigOperators

/-! ## Rank identification -/

/-- A zero-based arrival position, or absence from the delivery. -/
inductive ArrivalRank where
  | arrives (position : ℕ)
  | never
  deriving DecidableEq, Repr

namespace ArrivalRank

/-- Advance a rank across one delivered frame. -/
def shift : ArrivalRank → ArrivalRank
  | arrives position => arrives (position + 1)
  | never => never

/-- Strict rank order with `never` as the point at infinity. -/
def Before : ArrivalRank → ArrivalRank → Prop
  | arrives left, arrives right => left < right
  | arrives _, never => True
  | never, _ => False

instance (left right : ArrivalRank) : Decidable (Before left right) := by
  cases left with
  | arrives left =>
      cases right with
      | arrives right => exact Nat.decLt left right
      | never => exact isTrue trivial
  | never => exact isFalse fun h => h

theorem shift_before_shift (left right : ArrivalRank) :
    Before (shift left) (shift right) ↔ Before left right := by
  cases left <;> cases right <;> simp [Before, shift]

theorem zero_before_shift (rank : ArrivalRank) :
    Before (arrives 0) (shift rank) := by
  cases rank <;> simp [Before, shift]

theorem not_shift_before_zero (rank : ArrivalRank) :
    ¬ Before (shift rank) (arrives 0) := by
  cases rank <;> simp [Before, shift]

end ArrivalRank

/-- The first frame whose floor reaches the level. -/
def firstBlockerRank (j : ℕ) : List Supp → ArrivalRank
  | [] => .never
  | frame :: rest =>
      if j ≤ floor frame then .arrives 0
      else (firstBlockerRank j rest).shift

/-- The first prefix length whose accumulated state covers the
level. -/
def coverageRank (j : ℕ) : List Supp → Supp → ArrivalRank
  | [], state =>
      if j ≤ floor state then .arrives 0 else .never
  | frame :: rest, state =>
      if j ≤ floor state then .arrives 0
      else (coverageRank j rest (state ∪ frame)).shift

/-- The failure bit is exactly the first-blocker-before-coverage
rank comparison. Duplicate frame contents remain distinct list
occurrences. -/
theorem failedAt_eq_blockerBeforeCoverage
    (j : ℕ) (frames : List Supp) (state : Supp) :
    failedAt j frames state =
      if ArrivalRank.Before (firstBlockerRank j frames)
          (coverageRank j frames state) then 1 else 0 := by
  induction frames generalizing state with
  | nil =>
      simp [failedAt, firstBlockerRank, coverageRank,
        ArrivalRank.Before]
  | cons frame rest ih =>
      by_cases hstate : j ≤ floor state
      · rw [failedAt_eq_zero_of_floor_ge (frame :: rest) hstate]
        by_cases hframe : j ≤ floor frame
        · simp [firstBlockerRank, coverageRank, hstate, hframe,
            ArrivalRank.Before]
        · cases hrank : firstBlockerRank j rest <;>
            simp [firstBlockerRank, coverageRank, hstate, hframe,
              hrank, ArrivalRank.Before, ArrivalRank.shift]
      · have hstate' : floor state < j := Nat.not_le.mp hstate
        by_cases hframe : j ≤ floor frame
        · simp [failedAt, firstBlockerRank, coverageRank, hstate,
            hstate', hframe, ArrivalRank.zero_before_shift]
        · simp only [failedAt, firstBlockerRank, coverageRank,
            if_neg hstate, if_neg hframe]
          simpa only [ArrivalRank.shift_before_shift] using
            ih (state ∪ frame)

/-! ## Finite occurrence orders -/

/-- A delivery order of `m` labeled frame occurrences. -/
abbrev OccurrenceOrder (m : ℕ) := Equiv.Perm (Fin m)

/-- Deliver each labeled occurrence exactly once in the selected
order. Equal frame contents remain distinct occurrences. -/
def deliver {m : ℕ} (frames : Fin m → Supp)
    (order : OccurrenceOrder m) : List Supp :=
  List.ofFn (frames ∘ order)

/-- Reordering occurrences preserves the frame multiset. -/
theorem deliver_perm {m : ℕ} (frames : Fin m → Supp)
    (order : OccurrenceOrder m) :
    (deliver frames order).Perm (List.ofFn frames) :=
  order.ofFn_comp_perm frames

/-- The zero-based position of a labeled occurrence. -/
def occurrenceRank {m : ℕ} (order : OccurrenceOrder m)
    (occurrence : Fin m) : ℕ :=
  (order.symm occurrence).val

theorem occurrenceRank_apply {m : ℕ} (order : OccurrenceOrder m)
    (position : Fin m) :
    occurrenceRank order (order position) = position.val := by
  simp [occurrenceRank]

/-- All free delivery orders of the labeled occurrences. -/
def allOrders (m : ℕ) : Finset (OccurrenceOrder m) := Finset.univ

theorem allOrders_nonempty (m : ℕ) : (allOrders m).Nonempty := by
  exact ⟨1, Finset.mem_univ _⟩

theorem card_allOrders (m : ℕ) :
    (allOrders m).card = Nat.factorial m := by
  simp [allOrders, Fintype.card_perm]

/-- An occurrence order respects every edge of a causal relation. -/
def Respects {m : ℕ} (precedes : Fin m → Fin m → Prop)
    (order : OccurrenceOrder m) : Prop :=
  ∀ ⦃left right⦄, precedes left right →
    occurrenceRank order left < occurrenceRank order right

instance {m : ℕ} (precedes : Fin m → Fin m → Prop)
    [DecidableRel precedes] (order : OccurrenceOrder m) :
    Decidable (Respects precedes order) := by
  unfold Respects
  infer_instance

/-- The finite sample of linear extensions of a causal relation.
A cyclic relation yields the empty sample. -/
def linearExtensions {m : ℕ} (precedes : Fin m → Fin m → Prop)
    [DecidableRel precedes] : Finset (OccurrenceOrder m) :=
  (allOrders m).filter (Respects precedes)

theorem linearExtensions_subset_allOrders {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes] :
    linearExtensions precedes ⊆ allOrders m :=
  Finset.filter_subset _ _

/-! ## Causal precedence counts -/

/-- `first` precedes every other member of `contenders`. Membership
of `first` is kept separate so callers can express the relevant
subset relation once. -/
def StrictlyFirst {m : ℕ} (order : OccurrenceOrder m)
    (first : Fin m) (contenders : Finset (Fin m)) : Prop :=
  ∀ ⦃other⦄, other ∈ contenders → other ≠ first →
    occurrenceRank order first < occurrenceRank order other

instance {m : ℕ} (order : OccurrenceOrder m) (first : Fin m)
    (contenders : Finset (Fin m)) :
    Decidable (StrictlyFirst order first contenders) := by
  unfold StrictlyFirst
  infer_instance

/-- Add the edges that force `first` ahead of every other contender. -/
def augmentEarliest {m : ℕ} (precedes : Fin m → Fin m → Prop)
    (first : Fin m) (contenders : Finset (Fin m))
    (left right : Fin m) : Prop :=
  precedes left right ∨
    left = first ∧ right ∈ contenders ∧ right ≠ first

instance {m : ℕ} (precedes : Fin m → Fin m → Prop)
    [DecidableRel precedes] (first : Fin m)
    (contenders : Finset (Fin m)) :
    DecidableRel (augmentEarliest precedes first contenders) := by
  intro left right
  unfold augmentEarliest
  infer_instance

theorem respects_augmentEarliest_iff {m : ℕ}
    (precedes : Fin m → Fin m → Prop)
    (first : Fin m) (contenders : Finset (Fin m))
    (order : OccurrenceOrder m) :
    Respects (augmentEarliest precedes first contenders) order ↔
      Respects precedes order ∧ StrictlyFirst order first contenders := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro left right hprecedes
      exact h (Or.inl hprecedes)
    · intro other hmem hne
      exact h (Or.inr ⟨rfl, hmem, hne⟩)
  · rintro ⟨hprecedes, hfirst⟩ left right
      (hbase | ⟨rfl, hmem, hne⟩)
    · exact hprecedes hbase
    · exact hfirst hmem hne

/-- Augmenting the relation is exactly filtering its extensions by
the corresponding earliest-contender predicate. -/
theorem linearExtensions_augmentEarliest {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (first : Fin m) (contenders : Finset (Fin m)) :
    linearExtensions (augmentEarliest precedes first contenders) =
      (linearExtensions precedes).filter fun order =>
        StrictlyFirst order first contenders := by
  ext order
  simp [linearExtensions, allOrders, respects_augmentEarliest_iff]

/-- A designated subset certified to contain only contenders. -/
abbrev DesignatedContenders {m : ℕ}
    (contenders : Finset (Fin m)) :=
  { designated : Finset (Fin m) // designated ⊆ contenders }

/-- Some designated contender is first among all contenders. -/
def EarliestFrom {m : ℕ} (order : OccurrenceOrder m)
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) : Prop :=
  ∃ first ∈ designated.1, StrictlyFirst order first contenders

instance {m : ℕ} (order : OccurrenceOrder m)
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    Decidable (EarliestFrom order contenders designated) := by
  unfold EarliestFrom
  infer_instance

/-- A certified designated set disjoint from the contenders is empty. -/
theorem designated_eq_empty_of_disjoint {m : ℕ}
    {contenders : Finset (Fin m)}
    (designated : DesignatedContenders contenders)
    (hdisjoint : Disjoint designated.1 contenders) :
    designated.1 = ∅ := by
  exact Finset.eq_empty_of_forall_notMem fun occurrence hmem =>
    Finset.disjoint_left.mp hdisjoint hmem (designated.2 hmem)

/-- Linear extensions whose earliest contender is designated. -/
def earliestExtensions {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    Finset (OccurrenceOrder m) :=
  (linearExtensions precedes).filter fun order =>
    EarliestFrom order contenders designated

theorem earliestExtensions_eq_biUnion {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    earliestExtensions precedes contenders designated =
      designated.1.biUnion fun first =>
        linearExtensions
          (augmentEarliest precedes first contenders) := by
  ext order
  simp only [earliestExtensions, Finset.mem_filter,
    Finset.mem_biUnion, linearExtensions_augmentEarliest, EarliestFrom]
  aesop

/-- The winning extensions partition by their unique earliest
designated contender. A cyclic augmentation contributes zero. -/
theorem card_earliestExtensions {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    (earliestExtensions precedes contenders designated).card =
      ∑ first ∈ designated.1,
        (linearExtensions
          (augmentEarliest precedes first contenders)).card := by
  rw [earliestExtensions_eq_biUnion, Finset.card_biUnion]
  intro left hleft right hright hne
  change Disjoint
    (linearExtensions (augmentEarliest precedes left contenders))
    (linearExtensions (augmentEarliest precedes right contenders))
  rw [Finset.disjoint_left]
  intro order horderLeft horderRight
  have hfirstLeft : StrictlyFirst order left contenders := by
    rw [linearExtensions_augmentEarliest] at horderLeft
    exact (Finset.mem_filter.mp horderLeft).2
  have hfirstRight : StrictlyFirst order right contenders := by
    rw [linearExtensions_augmentEarliest] at horderRight
    exact (Finset.mem_filter.mp horderRight).2
  exact (Nat.lt_asymm
    (hfirstLeft (designated.2 hright) hne.symm))
    (hfirstRight (designated.2 hleft) hne)

/-- Exact stochastic-precedence rate over uniform linear
extensions. The empty extension sample has rate zero. -/
def precedenceRate {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) : ℚ :=
  (earliestExtensions precedes contenders designated).card /
    (linearExtensions precedes).card

/-- The precedence numerator reduces to ordinary linear-extension
counts of one-edge-family augmentations. -/
theorem precedenceRate_eq_augmentedCounts {m : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    precedenceRate precedes contenders designated =
      (∑ first ∈ designated.1,
        (linearExtensions
          (augmentEarliest precedes first contenders)).card) /
        (linearExtensions precedes).card := by
  rw [precedenceRate, card_earliestExtensions]

/-! ## Exact finite expectations -/

/-- Expected failure bit over an explicit finite order sample. -/
def expectedFailureAt {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (j : ℕ) (frames : Fin m → Supp) (state : Supp) : ℚ :=
  𝔼 order ∈ orders, (failedAt j (deliver frames order) state : ℚ)

/-- Expected failed-level count over an explicit finite order
sample. -/
def expectedFailCount {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (N : ℕ) (frames : Fin m → Supp) (state : Supp) : ℚ :=
  𝔼 order ∈ orders, (failCount N (deliver frames order) state : ℚ)

/-- Expected release over an explicit finite order sample. -/
def expectedRelease {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (frames : Fin m → Supp) (state : Supp) : ℚ :=
  𝔼 order ∈ orders, (releaseSum (deliver frames order) state : ℚ)

/-- Expected overlap mass over an explicit finite order sample. -/
def expectedOverlap {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (frames : Fin m → Supp) (state : Supp) : ℚ :=
  𝔼 order ∈ orders, (overlapSum (deliver frames order) state : ℚ)

/-- Expected frame-floor total over an explicit finite order sample. -/
def expectedFrameFloors {m : ℕ}
    (orders : Finset (OccurrenceOrder m))
    (frames : Fin m → Supp) : ℚ :=
  𝔼 order ∈ orders,
    ((deliver frames order).map floor).sum

/-- Orders in which the blocker wins the level race. -/
def failureOrders {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (j : ℕ) (frames : Fin m → Supp) (state : Supp) :
    Finset (OccurrenceOrder m) :=
  orders.filter fun order =>
    ArrivalRank.Before
      (firstBlockerRank j (deliver frames order))
      (coverageRank j (deliver frames order) state)

/-- The exact rational failure rate of an explicit order sample.
The empty sample has rate zero, matching `Finset.expect`. -/
def failureRate {m : ℕ} (orders : Finset (OccurrenceOrder m))
    (j : ℕ) (frames : Fin m → Supp) (state : Supp) : ℚ :=
  (failureOrders orders j frames state).card / orders.card

/-- The rank comparison is the exact finite failure indicator under
every occurrence-order sample. -/
theorem expectedFailureAt_eq_race {m : ℕ}
    (orders : Finset (OccurrenceOrder m)) (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    expectedFailureAt orders j frames state =
      𝔼 order ∈ orders,
        if ArrivalRank.Before
            (firstBlockerRank j (deliver frames order))
            (coverageRank j (deliver frames order) state)
        then (1 : ℚ) else 0 := by
  apply Finset.expect_congr rfl
  intro order _
  rw [failedAt_eq_blockerBeforeCoverage]
  split <;> simp_all

/-- Finite expectation is the exact count ratio of failing orders. -/
theorem expectedFailureAt_eq_failureRate {m : ℕ}
    (orders : Finset (OccurrenceOrder m)) (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    expectedFailureAt orders j frames state =
      failureRate orders j frames state := by
  classical
  rw [expectedFailureAt_eq_race]
  simp [Finset.expect, failureRate, failureOrders,
    NNRat.smul_def, div_eq_mul_inv]
  ring

/-- Under free delivery, the exact denominator is `m!`. -/
theorem free_failureRate_denominator {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    failureRate (allOrders m) j frames state =
      (failureOrders (allOrders m) j frames state).card /
        Nat.factorial m := by
  unfold failureRate
  rw [card_allOrders]

/-- Linearity of the finite failed-level count. -/
theorem expectedFailCount_eq_sum {m : ℕ}
    (orders : Finset (OccurrenceOrder m)) (N : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    expectedFailCount orders N frames state =
      ∑ j ∈ Finset.Icc 1 N,
        expectedFailureAt orders j frames state := by
  unfold expectedFailCount expectedFailureAt failCount
  simp_rw [Nat.cast_sum]
  exact Finset.expect_sum_comm orders (Finset.Icc 1 N)
    fun order j => (failedAt j (deliver frames order) state : ℚ)

/-- The release normal form survives averaging over any explicit
order sample, including free permutations and linear extensions. -/
theorem expectedRelease_normal_form {m N : ℕ}
    (orders : Finset (OccurrenceOrder m))
    (frames : Fin m → Supp) (state : Supp)
    (hN : ∀ occurrence, floor (frames occurrence) ≤ N) :
    expectedRelease orders frames state
        + expectedFrameFloors orders frames
      = expectedOverlap orders frames state
        + expectedFailCount orders N frames state := by
  unfold expectedRelease expectedFrameFloors expectedOverlap
    expectedFailCount
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro order _
  have hN' : ∀ frame ∈ deliver frames order, floor frame ≤ N := by
    rw [deliver, List.forall_mem_ofFn_iff]
    intro occurrence
    exact hN (order occurrence)
  exact_mod_cast release_normal_form (deliver frames order) state hN'

/-- A permutation-invariant natural statistic has constant finite expectation. -/
theorem expect_perm_invariant {m : ℕ} {g : List Supp → ℕ}
    {orders : Finset (OccurrenceOrder m)} (horders : orders.Nonempty)
    (frames : Fin m → Supp)
    (invariant : ∀ {left right : List Supp}, left.Perm right → g left = g right) :
    (𝔼 order ∈ orders, (g (deliver frames order) : ℚ)) =
      g (List.ofFn frames) := by
  calc
    (𝔼 order ∈ orders, (g (deliver frames order) : ℚ)) =
        𝔼 _order ∈ orders, (g (List.ofFn frames) : ℚ) := by
      apply Finset.expect_congr rfl
      intro order _
      exact_mod_cast invariant (deliver_perm frames order)
    _ = g (List.ofFn frames) := Finset.expect_const horders _

/-- Over a nonempty order sample, expected overlap is the
order-invariant overlap mass. -/
theorem expectedOverlap_eq_constant {m : ℕ}
    {orders : Finset (OccurrenceOrder m)} (horders : orders.Nonempty)
    (frames : Fin m → Supp) (state : Supp) :
    expectedOverlap orders frames state =
      overlapSum (List.ofFn frames) state := by
  unfold expectedOverlap
  exact expect_perm_invariant
    (g := fun delivered => overlapSum delivered state)
    horders frames fun permutation => overlapSum_invariant permutation state

/-- Over a nonempty order sample, expected frame floors are their
order-invariant sum. -/
theorem expectedFrameFloors_eq_constant {m : ℕ}
    {orders : Finset (OccurrenceOrder m)} (horders : orders.Nonempty)
    (frames : Fin m → Supp) :
    expectedFrameFloors orders frames =
      ((List.ofFn frames).map floor).sum := by
  unfold expectedFrameFloors
  exact expect_perm_invariant
    (g := fun delivered => (delivered.map floor).sum)
    horders frames fun permutation => (permutation.map floor).sum_eq

/-- Exact expected release over any nonempty order sample. The
additive form is valid in `ℚ` without truncated subtraction. -/
theorem expectedRelease_exact {m N : ℕ}
    {orders : Finset (OccurrenceOrder m)} (horders : orders.Nonempty)
    (frames : Fin m → Supp) (state : Supp)
    (hN : ∀ occurrence, floor (frames occurrence) ≤ N) :
    expectedRelease orders frames state
        + ((List.ofFn frames).map floor).sum
      = overlapSum (List.ofFn frames) state
        + expectedFailCount orders N frames state := by
  rw [← expectedFrameFloors_eq_constant horders,
    ← expectedOverlap_eq_constant horders]
  exact expectedRelease_normal_form orders frames state hN

/-- The free-order expected-release theorem. -/
theorem free_expectedRelease_exact {m N : ℕ}
    (frames : Fin m → Supp) (state : Supp)
    (hN : ∀ occurrence, floor (frames occurrence) ≤ N) :
    expectedRelease (allOrders m) frames state
        + ((List.ofFn frames).map floor).sum
      = overlapSum (List.ofFn frames) state
        + expectedFailCount (allOrders m) N frames state :=
  expectedRelease_exact (allOrders_nonempty m) frames state hN

/-- The same exact theorem for uniform linear extensions whenever
the causal relation admits one. -/
theorem linearExtension_expectedRelease_exact {m N : ℕ}
    (precedes : Fin m → Fin m → Prop) [DecidableRel precedes]
    (hext : (linearExtensions precedes).Nonempty)
    (frames : Fin m → Supp) (state : Supp)
    (hN : ∀ occurrence, floor (frames occurrence) ≤ N) :
    expectedRelease (linearExtensions precedes) frames state
        + ((List.ofFn frames).map floor).sum
      = overlapSum (List.ofFn frames) state
        + expectedFailCount (linearExtensions precedes) N frames state :=
  expectedRelease_exact hext frames state hN

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.Amortization.Counting.designated_eq_empty_of_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.designated_eq_empty_of_disjoint

/-- info: 'MinervaOrder.Amortization.Counting.respects_augmentEarliest_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.respects_augmentEarliest_iff

/-- info: 'MinervaOrder.Amortization.Counting.linearExtensions_augmentEarliest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.linearExtensions_augmentEarliest

/-- info: 'MinervaOrder.Amortization.Counting.earliestExtensions_eq_biUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.earliestExtensions_eq_biUnion

/-- info: 'MinervaOrder.Amortization.Counting.card_earliestExtensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_earliestExtensions

/-- info: 'MinervaOrder.Amortization.Counting.precedenceRate_eq_augmentedCounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.precedenceRate_eq_augmentedCounts

/-- info: 'MinervaOrder.Amortization.Counting.deliver_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.deliver_perm

/-- info: 'MinervaOrder.Amortization.Counting.occurrenceRank_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.occurrenceRank_apply

/-- info: 'MinervaOrder.Amortization.Counting.allOrders_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.allOrders_nonempty

/-- info: 'MinervaOrder.Amortization.Counting.card_allOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_allOrders

/-- info: 'MinervaOrder.Amortization.Counting.linearExtensions_subset_allOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.linearExtensions_subset_allOrders

/-- info: 'MinervaOrder.Amortization.Counting.expectedFailureAt_eq_race' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedFailureAt_eq_race

/-- info: 'MinervaOrder.Amortization.Counting.expectedFailureAt_eq_failureRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedFailureAt_eq_failureRate

/-- info: 'MinervaOrder.Amortization.Counting.free_failureRate_denominator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.free_failureRate_denominator

/-- info: 'MinervaOrder.Amortization.Counting.expectedFailCount_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedFailCount_eq_sum

/-- info: 'MinervaOrder.Amortization.Counting.expectedRelease_normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedRelease_normal_form

/-- info: 'MinervaOrder.Amortization.Counting.expect_perm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expect_perm_invariant

/-- info: 'MinervaOrder.Amortization.Counting.expectedOverlap_eq_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedOverlap_eq_constant

/-- info: 'MinervaOrder.Amortization.Counting.expectedFrameFloors_eq_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedFrameFloors_eq_constant

/-- info: 'MinervaOrder.Amortization.Counting.expectedRelease_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.expectedRelease_exact

/-- info: 'MinervaOrder.Amortization.Counting.free_expectedRelease_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.free_expectedRelease_exact

/-- info: 'MinervaOrder.Amortization.Counting.linearExtension_expectedRelease_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.linearExtension_expectedRelease_exact

/-- info: 'MinervaOrder.Amortization.Counting.ArrivalRank.shift_before_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.ArrivalRank.shift_before_shift

/-- info: 'MinervaOrder.Amortization.Counting.ArrivalRank.zero_before_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.ArrivalRank.zero_before_shift

/-- info: 'MinervaOrder.Amortization.Counting.ArrivalRank.not_shift_before_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.ArrivalRank.not_shift_before_zero

/-- info: 'MinervaOrder.Amortization.Counting.failedAt_eq_blockerBeforeCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.failedAt_eq_blockerBeforeCoverage

end Counting

end Amortization

end MinervaOrder
