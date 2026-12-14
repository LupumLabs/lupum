/-
Inclusion-exclusion for the free failed-level race.

This module keeps finite-event algebra separate from prefix reconstruction.
Missed coordinates reduce to an earliest-contender event; label symmetry then
evaluates every intersection before Mathlib's inclusion-exclusion theorem is
specialized.
-/
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import MinervaOrder.AmortizationPrefixCounting

namespace MinervaOrder.Amortization.Counting

open FiniteSupport GradeAbstraction VectorShell
open scoped BigOperators

/-! ## Uniform finite events -/

/-- Exact probability under the uniform distribution on a finite type. -/
def uniformProbability {α : Type*} [Fintype α] (event : Finset α) : ℚ :=
  event.card / Fintype.card α

/-- Inclusion-exclusion for a finite intersection of event complements. -/
theorem uniformProbability_inf_compl {α ι : Type*}
    [Fintype α] [DecidableEq α] (indices : Finset ι)
    (events : ι → Finset α) :
    uniformProbability (indices.inf fun index => (events index)ᶜ) =
      ∑ selected ∈ indices.powerset,
        (-1 : ℚ) ^ selected.card *
          uniformProbability (selected.inf events) := by
  let weight : α → ℚ := fun _ => (Fintype.card α : ℚ)⁻¹
  have hie := Finset.inclusion_exclusion_sum_inf_compl
    (G := ℚ) indices events weight
  simpa [uniformProbability, weight, div_eq_mul_inv, mul_assoc] using hie

/-! ## Earliest-contender symmetry -/

/-- Relabel two occurrences without changing their delivery positions. -/
def swapOrder {m : ℕ} (left right : Fin m)
    (order : OccurrenceOrder m) : OccurrenceOrder m :=
  order.trans (Equiv.swap left right)

@[simp] theorem occurrenceRank_swapOrder {m : ℕ} (left right : Fin m)
    (order : OccurrenceOrder m) (occurrence : Fin m) :
    occurrenceRank (swapOrder left right order) occurrence =
      occurrenceRank order (Equiv.swap left right occurrence) := by
  simp [swapOrder, occurrenceRank]

private theorem mem_swap_of_mem {m : ℕ} {contenders : Finset (Fin m)}
    {left right occurrence : Fin m} (hleft : left ∈ contenders)
    (hright : right ∈ contenders) (hoccurrence : occurrence ∈ contenders) :
    Equiv.swap left right occurrence ∈ contenders := by
  by_cases hoccurrenceLeft : occurrence = left
  · subst occurrence
    simpa using hright
  · by_cases hoccurrenceRight : occurrence = right
    · subst occurrence
      simpa using hleft
    · rwa [Equiv.swap_apply_of_ne_of_ne hoccurrenceLeft hoccurrenceRight]

/-- Swapping two contender labels transports the corresponding earliest fiber. -/
theorem strictlyFirst_swapOrder_iff {m : ℕ} (order : OccurrenceOrder m)
    (contenders : Finset (Fin m)) {left right : Fin m}
    (hleft : left ∈ contenders) (hright : right ∈ contenders) :
    StrictlyFirst (swapOrder left right order) right contenders ↔
      StrictlyFirst order left contenders := by
  constructor
  · intro hfirst other hother hne
    let swapped := Equiv.swap left right other
    have hswapped : swapped ∈ contenders :=
      mem_swap_of_mem hleft hright hother
    have hswapped_ne : swapped ≠ right := by
      intro heq
      apply hne
      calc
        other = Equiv.swap left right swapped := by
          simp [swapped, Equiv.swap_apply_self]
        _ = Equiv.swap left right right := congrArg _ heq
        _ = left := Equiv.swap_apply_right _ _
    have hrank := hfirst hswapped hswapped_ne
    simpa [swapped] using hrank
  · intro hfirst other hother hne
    have hswapped : Equiv.swap left right other ∈ contenders :=
      mem_swap_of_mem hleft hright hother
    have hswapped_ne : Equiv.swap left right other ≠ left := by
      intro heq
      apply hne
      calc
        other = Equiv.swap left right (Equiv.swap left right other) := by
          simp [Equiv.swap_apply_self]
        _ = Equiv.swap left right left := congrArg _ heq
        _ = right := Equiv.swap_apply_left _ _
    simpa using hfirst hswapped hswapped_ne

private theorem swapOrder_involution {m : ℕ} (left right : Fin m)
    (order : OccurrenceOrder m) :
    swapOrder left right (swapOrder left right order) = order := by
  apply Equiv.ext
  intro occurrence
  simp [swapOrder, Equiv.swap_apply_self]

/-- The earliest fibers of any two contenders are equivalent. -/
def strictlyFirstOrderEquiv {m : ℕ} (contenders : Finset (Fin m))
    {left right : Fin m} (hleft : left ∈ contenders)
    (hright : right ∈ contenders) :
    { order : OccurrenceOrder m // StrictlyFirst order left contenders } ≃
      { order : OccurrenceOrder m // StrictlyFirst order right contenders } where
  toFun order :=
    ⟨swapOrder left right order,
      (strictlyFirst_swapOrder_iff order contenders hleft hright).2 order.2⟩
  invFun order :=
    ⟨swapOrder left right order,
      (strictlyFirst_swapOrder_iff
        (swapOrder left right order) contenders hleft hright).1 <| by
          simpa [swapOrder_involution] using order.2⟩
  left_inv order := Subtype.ext (swapOrder_involution left right order)
  right_inv order := Subtype.ext (swapOrder_involution left right order)

/-- Free orders with one fixed earliest contender. -/
def strictlyFirstOrders {m : ℕ} (contenders : Finset (Fin m))
    (first : Fin m) : Finset (OccurrenceOrder m) :=
  (allOrders m).filter fun order => StrictlyFirst order first contenders

theorem card_strictlyFirstOrders_eq {m : ℕ}
    (contenders : Finset (Fin m)) {left right : Fin m}
    (hleft : left ∈ contenders) (hright : right ∈ contenders) :
    (strictlyFirstOrders contenders left).card =
      (strictlyFirstOrders contenders right).card := by
  let leftEvent := strictlyFirstOrders contenders left
  let rightEvent := strictlyFirstOrders contenders right
  let eventEquiv : leftEvent ≃ rightEvent :=
    { toFun := fun order =>
        ⟨swapOrder left right order, by
          have hfirst := (Finset.mem_filter.mp order.2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (strictlyFirst_swapOrder_iff order contenders hleft hright).2
              hfirst⟩⟩
      invFun := fun order =>
        ⟨swapOrder left right order, by
          have hfirst := (Finset.mem_filter.mp order.2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (strictlyFirst_swapOrder_iff
              (swapOrder left right order) contenders hleft hright).1 <| by
                simpa [swapOrder_involution] using hfirst⟩⟩
      left_inv := fun order => Subtype.ext
        (swapOrder_involution left right order)
      right_inv := fun order => Subtype.ext
        (swapOrder_involution left right order) }
  have hcard := Fintype.card_congr eventEquiv
  simpa only [Fintype.card_coe] using hcard

/-- Free orders whose earliest contender belongs to the designated subset. -/
def earliestFromOrders {m : ℕ} (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    Finset (OccurrenceOrder m) :=
  (allOrders m).filter fun order => EarliestFrom order contenders designated

theorem card_earliestFromOrders {m : ℕ}
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders) :
    (earliestFromOrders contenders designated).card =
      ∑ first ∈ designated.1, (strictlyFirstOrders contenders first).card := by
  have heq : earliestFromOrders contenders designated =
      designated.1.biUnion fun first => strictlyFirstOrders contenders first := by
    ext order
    simp only [earliestFromOrders, strictlyFirstOrders, Finset.mem_filter,
      Finset.mem_biUnion, EarliestFrom]
    aesop
  rw [heq, Finset.card_biUnion]
  intro left hleft right hright hne
  change Disjoint (strictlyFirstOrders contenders left)
    (strictlyFirstOrders contenders right)
  rw [Finset.disjoint_left]
  intro order horderLeft horderRight
  have hfirstLeft := (Finset.mem_filter.mp horderLeft).2
  have hfirstRight := (Finset.mem_filter.mp horderRight).2
  exact (Nat.lt_asymm
    (hfirstLeft (designated.2 hright) hne.symm))
    (hfirstRight (designated.2 hleft) hne)

theorem earliestFromOrders_self {m : ℕ}
    (contenders : Finset (Fin m)) (hnonempty : contenders.Nonempty) :
    earliestFromOrders contenders ⟨contenders, Finset.Subset.rfl⟩ =
      allOrders m := by
  ext order
  constructor
  · intro _
    exact Finset.mem_univ order
  · intro _
    rw [earliestFromOrders, Finset.mem_filter]
    refine ⟨Finset.mem_univ order, ?_⟩
    obtain ⟨first, hfirst, hfirstMin⟩ := Finset.exists_min_image contenders
      (occurrenceRank order) hnonempty
    refine ⟨first, hfirst, ?_⟩
    intro other hother hne
    exact lt_of_le_of_ne (hfirstMin other hother) fun heq =>
      hne (occurrenceRank_injective order heq.symm)

/-- Earliest designation has the exact cross-multiplied free-order count. -/
theorem card_earliestFromOrders_mul_card {m : ℕ}
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders)
    (hnonempty : designated.1.Nonempty) :
    (earliestFromOrders contenders designated).card * contenders.card =
      (allOrders m).card * designated.1.card := by
  let anchor := hnonempty.choose
  have hanchor : anchor ∈ designated.1 := hnonempty.choose_spec
  have hanchorContender : anchor ∈ contenders := designated.2 hanchor
  let fiberCard := (strictlyFirstOrders contenders anchor).card
  have hfiber : ∀ first ∈ contenders,
      (strictlyFirstOrders contenders first).card = fiberCard := by
    intro first hfirst
    exact card_strictlyFirstOrders_eq contenders hfirst hanchorContender
  have hdesignated : (earliestFromOrders contenders designated).card =
      designated.1.card * fiberCard := by
    rw [card_earliestFromOrders]
    calc
      ∑ first ∈ designated.1, (strictlyFirstOrders contenders first).card =
          ∑ _first ∈ designated.1, fiberCard := by
        apply Finset.sum_congr rfl
        intro first hfirst
        exact hfiber first (designated.2 hfirst)
      _ = designated.1.card * fiberCard := by simp
  have hcontendersNonempty : contenders.Nonempty :=
    ⟨anchor, hanchorContender⟩
  have hall : (allOrders m).card = contenders.card * fiberCard := by
    rw [← earliestFromOrders_self contenders hcontendersNonempty,
      card_earliestFromOrders]
    calc
      ∑ first ∈ contenders, (strictlyFirstOrders contenders first).card =
          ∑ _first ∈ contenders, fiberCard := by
        apply Finset.sum_congr rfl
        exact hfiber
      _ = contenders.card * fiberCard := by simp
  rw [hdesignated, hall]
  ac_rfl

theorem uniformProbability_earliestFromOrders {m : ℕ}
    (contenders : Finset (Fin m))
    (designated : DesignatedContenders contenders)
    (hnonempty : designated.1.Nonempty) :
    uniformProbability (earliestFromOrders contenders designated) =
      (designated.1.card : ℚ) / contenders.card := by
  have hcount := card_earliestFromOrders_mul_card
    contenders designated hnonempty
  have horders : (allOrders m).card = Fintype.card (OccurrenceOrder m) := by
    simp [allOrders]
  have hcontenders : contenders.card ≠ 0 := by
    exact Finset.card_ne_zero.mpr
      ⟨hnonempty.choose, designated.2 hnonempty.choose_spec⟩
  rw [uniformProbability, ← horders]
  have hordersQ : ((allOrders m).card : ℚ) ≠ 0 := by
    exact_mod_cast (allOrders_nonempty m).card_pos.ne'
  have hcontendersQ : (contenders.card : ℚ) ≠ 0 := by
    exact_mod_cast hcontenders
  apply (div_eq_div_iff hordersQ hcontendersQ).2
  have hcountQ :
      ((earliestFromOrders contenders designated).card : ℚ) * contenders.card =
        (allOrders m).card * designated.1.card := by
    exact_mod_cast hcount
  simpa [mul_comm] using hcountQ

/-! ## Missed coordinates -/

/-- Coordinates through `j` that are absent from the initial state. -/
def missingCoordinates (j : ℕ) (state : Supp) : Finset ℕ :=
  Finset.Icc 1 j \ state

/-- Helper occurrences capable of supplying one coordinate. -/
def capableHelpers {m : ℕ} (partition : PrefixPartition m)
    (frames : Fin m → Supp) (coordinate : ℕ) : Finset (Fin m) :=
  partition.helpers.filter fun occurrence => coordinate ∈ frames occurrence

/-- Helpers capable of supplying at least one selected coordinate. -/
def capableHelpersFor {m : ℕ} (partition : PrefixPartition m)
    (frames : Fin m → Supp) (coordinates : Finset ℕ) : Finset (Fin m) :=
  coordinates.biUnion fun coordinate =>
    capableHelpers partition frames coordinate

theorem capableHelpersFor_subset_helpers {m : ℕ}
    (partition : PrefixPartition m) (frames : Fin m → Supp)
    (coordinates : Finset ℕ) :
    capableHelpersFor partition frames coordinates ⊆ partition.helpers := by
  intro occurrence hoccurrence
  obtain ⟨coordinate, _, hcapable⟩ := Finset.mem_biUnion.mp hoccurrence
  exact (Finset.mem_filter.mp hcapable).1

/-- A coordinate is missed when no capable helper precedes every blocker. -/
def Missed {m : ℕ} (partition : PrefixPartition m)
    (frames : Fin m → Supp) (coordinate : ℕ)
    (order : OccurrenceOrder m) : Prop :=
  Disjoint (helpersBeforeEveryBlocker partition order)
    (capableHelpers partition frames coordinate)

instance {m : ℕ} (partition : PrefixPartition m)
    (frames : Fin m → Supp) (coordinate : ℕ)
    (order : OccurrenceOrder m) :
    Decidable (Missed partition frames coordinate order) := by
  unfold Missed
  infer_instance

/-- Coverage is exactly the absence of a missed initially absent coordinate. -/
theorem coversAt_iff_no_missed {m : ℕ}
    (partition : PrefixPartition m) (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) (order : OccurrenceOrder m) :
    CoversAt j frames state (helpersBeforeEveryBlocker partition order) ↔
      ∀ coordinate ∈ missingCoordinates j state,
        ¬ Missed partition frames coordinate order := by
  constructor
  · intro hcoverage coordinate hmissing hmissed
    have hcoordinatePrefix : coordinate ∈ Finset.Icc 1 j :=
      (Finset.mem_sdiff.mp hmissing).1
    have hcoordinateCovered : coordinate ∈
        state ∪ joinedFrames frames
          (helpersBeforeEveryBlocker partition order) := by
      apply (floor_subset _)
      exact Finset.Icc_subset_Icc_right hcoverage hcoordinatePrefix
    have hcoordinateNotState : coordinate ∉ state :=
      (Finset.mem_sdiff.mp hmissing).2
    have hjoined : coordinate ∈ joinedFrames frames
        (helpersBeforeEveryBlocker partition order) := by
      simpa [hcoordinateNotState] using hcoordinateCovered
    obtain ⟨occurrence, hbefore, hframe⟩ :=
      Finset.mem_biUnion.mp hjoined
    have hcapable : occurrence ∈ capableHelpers partition frames coordinate :=
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hbefore).1, hframe⟩
    exact Finset.disjoint_left.mp hmissed hbefore hcapable
  · intro hnone
    apply le_floor
    intro coordinate hcoordinatePrefix
    by_cases hstate : coordinate ∈ state
    · exact Finset.mem_union_left _ hstate
    · have hmissing : coordinate ∈ missingCoordinates j state :=
        Finset.mem_sdiff.mpr ⟨hcoordinatePrefix, hstate⟩
      have hnotDisjoint := hnone coordinate hmissing
      obtain ⟨occurrence, hbefore, hcapable⟩ :=
        Finset.not_disjoint_iff.mp hnotDisjoint
      have hframe : coordinate ∈ frames occurrence :=
        (Finset.mem_filter.mp hcapable).2
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨occurrence, hbefore, hframe⟩

theorem all_missed_iff_disjoint_capableHelpersFor {m : ℕ}
    (partition : PrefixPartition m) (frames : Fin m → Supp)
    (coordinates : Finset ℕ) (order : OccurrenceOrder m) :
    (∀ coordinate ∈ coordinates,
        Missed partition frames coordinate order) ↔
      Disjoint (helpersBeforeEveryBlocker partition order)
        (capableHelpersFor partition frames coordinates) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hall occurrence hbefore hcapable
    obtain ⟨coordinate, hcoordinate, hoccurrence⟩ :=
      Finset.mem_biUnion.mp hcapable
    exact Finset.disjoint_left.mp (hall coordinate hcoordinate)
      hbefore hoccurrence
  · intro hdisjoint coordinate hcoordinate
    unfold Missed
    rw [Finset.disjoint_left]
    intro occurrence hbefore hcapable
    exact hdisjoint hbefore
      (Finset.mem_biUnion.mpr ⟨coordinate, hcoordinate, hcapable⟩)

/-- The blocker set designated inside blockers plus selected helpers. -/
def blockersDesignated {m : ℕ} (partition : EligiblePrefixPartition m)
    (selected : Finset (Fin m)) :
    DesignatedContenders (partition.toPrefixPartition.blockers ∪ selected) :=
  ⟨partition.toPrefixPartition.blockers, Finset.subset_union_left⟩

/-- No selected helper precedes the first blocker exactly when a blocker is
earliest among the blockers and selected helpers. -/
theorem disjoint_preBlocker_iff_earliestFrom {m : ℕ}
    (partition : EligiblePrefixPartition m) (selected : Finset (Fin m))
    (hselected : selected ⊆ partition.toPrefixPartition.helpers)
    (order : OccurrenceOrder m) :
    Disjoint (helpersBeforeEveryBlocker partition.toPrefixPartition order)
        selected ↔
      EarliestFrom order
        (partition.toPrefixPartition.blockers ∪ selected)
        (blockersDesignated partition selected) := by
  constructor
  · intro hdisjoint
    obtain ⟨first, hfirst, hfirstMin⟩ := Finset.exists_min_image
      partition.toPrefixPartition.blockers (occurrenceRank order)
      partition.blockers_nonempty
    refine ⟨first, hfirst, ?_⟩
    intro other hother hne
    rcases Finset.mem_union.mp hother with hotherBlocker | hotherSelected
    · exact lt_of_le_of_ne (hfirstMin other hotherBlocker) fun heq =>
        hne (occurrenceRank_injective order heq.symm)
    · by_contra hnotBefore
      have hotherLe : occurrenceRank order other ≤ occurrenceRank order first :=
        Nat.le_of_not_gt hnotBefore
      have hotherNe : other ≠ first := by
        intro heq
        subst other
        exact Finset.disjoint_left.mp
          (partition.toPrefixPartition.disjoint.mono hselected Finset.Subset.rfl)
          hotherSelected hfirst
      have hotherLt : occurrenceRank order other < occurrenceRank order first :=
        lt_of_le_of_ne hotherLe fun heq =>
          hotherNe (occurrenceRank_injective order heq)
      have hbefore : other ∈ helpersBeforeEveryBlocker
          partition.toPrefixPartition order := by
        rw [helpersBeforeEveryBlocker, Finset.mem_filter]
        refine ⟨hselected hotherSelected, ?_⟩
        intro blocker hblocker
        exact hotherLt.trans_le (hfirstMin blocker hblocker)
      exact Finset.disjoint_left.mp hdisjoint hbefore hotherSelected
  · rintro ⟨first, hfirst, hstrict⟩
    rw [Finset.disjoint_left]
    intro occurrence hbefore hselectedOccurrence
    have hoccurrenceNe : occurrence ≠ first := by
      intro heq
      subst occurrence
      exact Finset.disjoint_left.mp
        (partition.toPrefixPartition.disjoint.mono hselected Finset.Subset.rfl)
        hselectedOccurrence hfirst
    have hfirstBefore : occurrenceRank order first <
        occurrenceRank order occurrence :=
      hstrict (Finset.mem_union_right _ hselectedOccurrence) hoccurrenceNe
    have hoccurrenceBefore : occurrenceRank order occurrence <
        occurrenceRank order first :=
      (Finset.mem_filter.mp hbefore).2 first hfirst
    exact (Nat.lt_asymm hfirstBefore hoccurrenceBefore)

/-- Intersections of missed-coordinate events are earliest-blocker events. -/
theorem all_missed_iff_earliest_blocker {m : ℕ}
    (partition : EligiblePrefixPartition m) (frames : Fin m → Supp)
    (coordinates : Finset ℕ) (order : OccurrenceOrder m) :
    (∀ coordinate ∈ coordinates,
        Missed partition.toPrefixPartition frames coordinate order) ↔
      EarliestFrom order
        (partition.toPrefixPartition.blockers ∪
          capableHelpersFor partition.toPrefixPartition frames coordinates)
        (blockersDesignated partition
          (capableHelpersFor partition.toPrefixPartition frames coordinates)) := by
  rw [all_missed_iff_disjoint_capableHelpersFor]
  exact disjoint_preBlocker_iff_earliestFrom partition _
    (capableHelpersFor_subset_helpers partition.toPrefixPartition frames coordinates)
    order

/-! ## Failed-level inclusion-exclusion -/

/-- Free orders that miss one coordinate before the first blocker. -/
def missedOrders {m : ℕ} (partition : EligiblePrefixPartition m)
    (frames : Fin m → Supp) (coordinate : ℕ) :
    Finset (OccurrenceOrder m) :=
  Finset.univ.filter fun order =>
    Missed partition.toPrefixPartition frames coordinate order

/-- Free orders that miss every selected coordinate. -/
def allMissedOrders {m : ℕ} (partition : EligiblePrefixPartition m)
    (frames : Fin m → Supp) (coordinates : Finset ℕ) :
    Finset (OccurrenceOrder m) :=
  coordinates.inf fun coordinate => missedOrders partition frames coordinate

/-- Free orders whose earliest relevant occurrence is a blocker. -/
def blockerEarliestOrders {m : ℕ} (partition : EligiblePrefixPartition m)
    (selected : Finset (Fin m)) : Finset (OccurrenceOrder m) :=
  earliestFromOrders (partition.toPrefixPartition.blockers ∪ selected)
    (blockersDesignated partition selected)

theorem allMissedOrders_eq_blockerEarliestOrders {m : ℕ}
    (partition : EligiblePrefixPartition m) (frames : Fin m → Supp)
    (coordinates : Finset ℕ) :
    allMissedOrders partition frames coordinates =
      blockerEarliestOrders partition
        (capableHelpersFor partition.toPrefixPartition frames coordinates) := by
  ext order
  simp only [allMissedOrders, missedOrders, blockerEarliestOrders,
    Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and,
    earliestFromOrders, allOrders]
  exact all_missed_iff_earliest_blocker partition frames coordinates order

/-- Every missed-coordinate intersection has the earliest-blocker ratio. -/
theorem uniformProbability_allMissedOrders {m : ℕ}
    (partition : EligiblePrefixPartition m) (frames : Fin m → Supp)
    (coordinates : Finset ℕ) :
    uniformProbability (allMissedOrders partition frames coordinates) =
      (partition.toPrefixPartition.blockers.card : ℚ) /
        (partition.toPrefixPartition.blockers.card +
          (capableHelpersFor partition.toPrefixPartition
            frames coordinates).card) := by
  rw [allMissedOrders_eq_blockerEarliestOrders]
  let selected :=
    capableHelpersFor partition.toPrefixPartition frames coordinates
  have hselected : selected ⊆ partition.toPrefixPartition.helpers :=
    capableHelpersFor_subset_helpers partition.toPrefixPartition frames coordinates
  have hdisjoint : Disjoint partition.toPrefixPartition.blockers selected :=
    (partition.toPrefixPartition.disjoint.mono
      hselected Finset.Subset.rfl).symm
  have hprobability := uniformProbability_earliestFromOrders
    (partition.toPrefixPartition.blockers ∪ selected)
    (blockersDesignated partition selected)
    partition.blockers_nonempty
  simpa [blockerEarliestOrders, blockersDesignated, selected,
    Finset.card_union_of_disjoint hdisjoint] using hprobability

/-- Level coverage is the intersection of the complements of all initially
missing-coordinate events. -/
theorem coveredPreBlockerOrders_eq_inf_compl_missedOrders {m : ℕ}
    (partition : EligiblePrefixPartition m) (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    coveredPreBlockerOrders partition (CoversAt j frames state) =
      (missingCoordinates j state).inf fun coordinate =>
        (missedOrders partition frames coordinate)ᶜ := by
  ext order
  simp only [coveredPreBlockerOrders, missedOrders, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_inf, Finset.mem_compl]
  exact coversAt_iff_no_missed partition.toPrefixPartition
    j frames state order

/-- Exact free-order success probability by missed-coordinate
inclusion-exclusion. -/
theorem uniformProbability_coveredPreBlockerOrders_inclusionExclusion
    {m : ℕ} (partition : EligiblePrefixPartition m) (j : ℕ)
    (frames : Fin m → Supp) (state : Supp) :
    uniformProbability
        (coveredPreBlockerOrders partition (CoversAt j frames state)) =
      ∑ coordinates ∈ (missingCoordinates j state).powerset,
        (-1 : ℚ) ^ coordinates.card *
          (partition.toPrefixPartition.blockers.card : ℚ) /
            (partition.toPrefixPartition.blockers.card +
              (capableHelpersFor partition.toPrefixPartition
                frames coordinates).card) := by
  rw [coveredPreBlockerOrders_eq_inf_compl_missedOrders]
  rw [uniformProbability_inf_compl]
  apply Finset.sum_congr rfl
  intro coordinates _
  change (-1 : ℚ) ^ coordinates.card *
      uniformProbability (allMissedOrders partition frames coordinates) = _
  rw [uniformProbability_allMissedOrders]
  ring

private theorem uniformProbability_compl {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (event : Finset α) :
    uniformProbability eventᶜ = 1 - uniformProbability event := by
  have hle : event.card ≤ Fintype.card α := Finset.card_le_univ event
  have hcard : (eventᶜ).card = Fintype.card α - event.card :=
    Finset.card_compl event
  have htotal : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [uniformProbability, uniformProbability, hcard]
  push_cast [hle]
  field_simp

theorem failureOrders_eq_compl_coveredPreBlockerOrders {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    failureOrders (allOrders m) j frames state =
      (coveredPreBlockerOrders
        (eligibleLevelPrefixPartition j frames hblocker)
        (CoversAt j frames state))ᶜ := by
  rw [← failedLevelPrefixOrders_eq_failureOrders j frames state hblocker]
  ext order
  simp [failedLevelPrefixOrders, coveredPreBlockerOrders]

/-- The exact free failure rate is one minus the success
inclusion-exclusion sum. -/
theorem free_failureRate_inclusionExclusion {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    failureRate (allOrders m) j frames state =
      1 - ∑ coordinates ∈ (missingCoordinates j state).powerset,
        (-1 : ℚ) ^ coordinates.card *
          ((levelPrefixPartition j frames).blockers.card : ℚ) /
            ((levelPrefixPartition j frames).blockers.card +
              (capableHelpersFor (levelPrefixPartition j frames)
                frames coordinates).card) := by
  let partition := eligibleLevelPrefixPartition j frames hblocker
  have hfailureProbability :
      failureRate (allOrders m) j frames state =
        uniformProbability (failureOrders (allOrders m) j frames state) := by
    simp [failureRate, uniformProbability, allOrders]
  rw [hfailureProbability,
    failureOrders_eq_compl_coveredPreBlockerOrders j frames state hblocker,
    uniformProbability_compl,
    uniformProbability_coveredPreBlockerOrders_inclusionExclusion]
  simp [eligibleLevelPrefixPartition]

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.Amortization.Counting.uniformProbability_inf_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformProbability_inf_compl

/-- info: 'MinervaOrder.Amortization.Counting.occurrenceRank_swapOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms occurrenceRank_swapOrder

/-- info: 'MinervaOrder.Amortization.Counting.strictlyFirst_swapOrder_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms strictlyFirst_swapOrder_iff

/-- info: 'MinervaOrder.Amortization.Counting.card_strictlyFirstOrders_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_strictlyFirstOrders_eq

/-- info: 'MinervaOrder.Amortization.Counting.card_earliestFromOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_earliestFromOrders

/-- info: 'MinervaOrder.Amortization.Counting.earliestFromOrders_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms earliestFromOrders_self

/-- info: 'MinervaOrder.Amortization.Counting.card_earliestFromOrders_mul_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_earliestFromOrders_mul_card

/-- info: 'MinervaOrder.Amortization.Counting.uniformProbability_earliestFromOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformProbability_earliestFromOrders

/-- info: 'MinervaOrder.Amortization.Counting.capableHelpersFor_subset_helpers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms capableHelpersFor_subset_helpers

/-- info: 'MinervaOrder.Amortization.Counting.coversAt_iff_no_missed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversAt_iff_no_missed

/-- info: 'MinervaOrder.Amortization.Counting.all_missed_iff_disjoint_capableHelpersFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms all_missed_iff_disjoint_capableHelpersFor

/-- info: 'MinervaOrder.Amortization.Counting.disjoint_preBlocker_iff_earliestFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_preBlocker_iff_earliestFrom

/-- info: 'MinervaOrder.Amortization.Counting.all_missed_iff_earliest_blocker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms all_missed_iff_earliest_blocker

/-- info: 'MinervaOrder.Amortization.Counting.allMissedOrders_eq_blockerEarliestOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms allMissedOrders_eq_blockerEarliestOrders

/-- info: 'MinervaOrder.Amortization.Counting.uniformProbability_allMissedOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformProbability_allMissedOrders

/-- info: 'MinervaOrder.Amortization.Counting.coveredPreBlockerOrders_eq_inf_compl_missedOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms coveredPreBlockerOrders_eq_inf_compl_missedOrders

/-- info: 'MinervaOrder.Amortization.Counting.uniformProbability_coveredPreBlockerOrders_inclusionExclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniformProbability_coveredPreBlockerOrders_inclusionExclusion

/-- info: 'MinervaOrder.Amortization.Counting.failureOrders_eq_compl_coveredPreBlockerOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms failureOrders_eq_compl_coveredPreBlockerOrders

/-- info: 'MinervaOrder.Amortization.Counting.free_failureRate_inclusionExclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms free_failureRate_inclusionExclusion

end MinervaOrder.Amortization.Counting
