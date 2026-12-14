import MinervaOrder.FiniteSupport
import Pure.Frame

/-!
Station-tagged finite supports for whole-frame semantic algebra.

The carrier preserves station identity through binary operations. Floor and
excess remain station-local observations. This module does not construct a
canonical frame or claim correspondence with a source operation.
-/
namespace pure

open scoped BigOperators

/-- A finite whole-frame denotation with station identity in every key. -/
structure FrameSupport where
  dots : Finset (Nat × Nat)
deriving DecidableEq

namespace FrameSupport

/-- The empty whole-frame denotation. -/
def empty : FrameSupport :=
  ⟨∅⟩

/-- Embed a canonical frame into the semantic carrier. -/
def ofFrame (frame : CanonicalFrame) : FrameSupport :=
  ⟨frame.taggedDots⟩

/-- Semantic frame merge. -/
def merge (left right : FrameSupport) : FrameSupport :=
  ⟨left.dots ∪ right.dots⟩

/-- Semantic frame intersection. -/
def intersection (left right : FrameSupport) : FrameSupport :=
  ⟨left.dots ∩ right.dots⟩

/-- Remove one station-tagged dot. -/
def erase (support : FrameSupport) (dot : Nat × Nat) : FrameSupport :=
  ⟨support.dots.erase dot⟩

/-- The finite support at one station. Missing stations project to empty. -/
def atStation (support : FrameSupport) (station : Nat) :
    MinervaOrder.FiniteSupport.Support :=
  (support.dots.filter fun taggedDot => taggedDot.1 = station).image Prod.snd

/-- Whole-frame denotation cardinality. -/
def card (support : FrameSupport) : Nat :=
  support.dots.card

/-- The station-local gap-free floor. -/
def floorAt (support : FrameSupport) (station : Nat) : Nat :=
  MinervaOrder.FiniteSupport.floor (support.atStation station)

/-- The station-local excess. -/
def excessAt (support : FrameSupport) (station : Nat) : Nat :=
  MinervaOrder.FiniteSupport.excess (support.atStation station)

/-- Residual-component count at one station. -/
def runCountAt (support : FrameSupport) (station : Nat) : Nat :=
  (MinervaOrder.FiniteSupport.exceptionStarts
    (support.atStation station)).card

/-- Identities whose station fibers are nonempty. -/
def stationSupport (support : FrameSupport) : Finset Nat :=
  support.dots.image Prod.fst

/-- Number of represented stations. -/
def stationCount (support : FrameSupport) : Nat :=
  support.stationSupport.card

/-- Sum of station-local excesses. -/
def totalExcess (support : FrameSupport) : Nat :=
  ∑ station ∈ support.stationSupport, support.excessAt station

/-- Sum of station-local residual-component counts. -/
def totalRuns (support : FrameSupport) : Nat :=
  ∑ station ∈ support.stationSupport, support.runCountAt station

@[ext]
theorem ext {left right : FrameSupport} (equalDots : left.dots = right.dots) :
    left = right := by
  cases left
  cases right
  simp_all

@[simp]
theorem empty_dots : empty.dots = ∅ := rfl

@[simp]
theorem ofFrame_dots (frame : CanonicalFrame) :
    (ofFrame frame).dots = frame.taggedDots := rfl

@[simp]
theorem merge_dots (left right : FrameSupport) :
    (merge left right).dots = left.dots ∪ right.dots := rfl

@[simp]
theorem intersection_dots (left right : FrameSupport) :
    (intersection left right).dots = left.dots ∩ right.dots := rfl

@[simp]
theorem erase_dots (support : FrameSupport) (dot : Nat × Nat) :
    (erase support dot).dots = support.dots.erase dot := rfl

@[simp]
theorem mem_atStation_iff {support : FrameSupport} {station dot : Nat} :
    dot ∈ support.atStation station ↔ (station, dot) ∈ support.dots := by
  simp only [atStation, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨sourceStation, sourceDot⟩, ⟨member, stationEq⟩, dotEq⟩
    simp only at stationEq dotEq
    subst sourceStation
    subst sourceDot
    exact member
  · intro member
    exact ⟨(station, dot), ⟨member, rfl⟩, rfl⟩

@[simp]
theorem atStation_empty (station : Nat) :
    empty.atStation station = ∅ := by
  ext dot
  simp

@[simp]
theorem stationSupport_empty : empty.stationSupport = ∅ := by
  simp [stationSupport]

@[simp]
theorem stationCount_empty : empty.stationCount = 0 := by
  simp [stationCount]

@[simp]
theorem totalExcess_empty : empty.totalExcess = 0 := by
  simp [totalExcess]

@[simp]
theorem totalRuns_empty : empty.totalRuns = 0 := by
  simp [totalRuns]

@[simp]
theorem atStation_merge (left right : FrameSupport) (station : Nat) :
    (merge left right).atStation station =
      left.atStation station ∪ right.atStation station := by
  ext dot
  simp

@[simp]
theorem stationSupport_merge (left right : FrameSupport) :
    (merge left right).stationSupport =
      left.stationSupport ∪ right.stationSupport := by
  simp [stationSupport, Finset.image_union]

/-- Semantic merge cannot create more station identities than its inputs carry. -/
theorem stationCount_merge_le (left right : FrameSupport) :
    (merge left right).stationCount ≤
      left.stationCount + right.stationCount := by
  rw [stationCount, stationSupport_merge, stationCount, stationCount]
  exact Finset.card_union_le left.stationSupport right.stationSupport

@[simp]
theorem atStation_intersection (left right : FrameSupport) (station : Nat) :
    (intersection left right).atStation station =
      left.atStation station ∩ right.atStation station := by
  ext dot
  simp

/-- A station outside the support has the canonical empty fiber. -/
theorem atStation_eq_empty_of_not_mem_stationSupport
    (support : FrameSupport) {station : Nat}
    (absent : station ∉ support.stationSupport) :
    support.atStation station = ∅ := by
  ext dot
  rw [mem_atStation_iff]
  constructor
  · intro member
    exfalso
    apply absent
    exact Finset.mem_image.mpr ⟨(station, dot), member, rfl⟩
  · simp

/-- A missing station contributes no excess to aggregate folds. -/
theorem excessAt_eq_zero_of_not_mem_stationSupport
    (support : FrameSupport) {station : Nat}
    (absent : station ∉ support.stationSupport) :
    support.excessAt station = 0 := by
  rw [excessAt, atStation_eq_empty_of_not_mem_stationSupport support absent]
  rfl

/-- A missing station contributes no runs to aggregate folds. -/
theorem runCountAt_eq_zero_of_not_mem_stationSupport
    (support : FrameSupport) {station : Nat}
    (absent : station ∉ support.stationSupport) :
    support.runCountAt station = 0 := by
  rw [runCountAt, atStation_eq_empty_of_not_mem_stationSupport support absent]
  rfl

@[simp]
theorem atStation_erase (support : FrameSupport) (taggedDot : Nat × Nat)
    (station : Nat) :
    (erase support taggedDot).atStation station =
      if taggedDot.1 = station then
        (support.atStation station).erase taggedDot.2
      else support.atStation station := by
  rcases taggedDot with ⟨target, counter⟩
  ext dot
  by_cases selected : target = station
  · subst station
    simp [mem_atStation_iff]
  · rw [if_neg selected, mem_atStation_iff, mem_atStation_iff]
    simp only [erase_dots, Finset.mem_erase]
    constructor
    · exact fun erased => erased.2
    · intro member
      refine ⟨?_, member⟩
      intro equalPair
      exact selected (congrArg Prod.fst equalPair).symm

@[simp]
theorem mem_atStation_ofFrame_iff {frame : CanonicalFrame}
    {station dot : Nat} :
    dot ∈ (ofFrame frame).atStation station ↔
      ∃ row ∈ frame.rows,
        station = row.station.val ∧ dot ∈ row.row.dots := by
  rw [mem_atStation_iff, ofFrame_dots, CanonicalFrame.mem_taggedDots_iff]

@[simp]
theorem stationSupport_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).stationSupport =
      (frame.rows.map fun row => row.station.val).toFinset := by
  ext station
  simp only [stationSupport, ofFrame_dots, Finset.mem_image,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨sourceStation, dot⟩, member, stationEq⟩
    rw [CanonicalFrame.mem_taggedDots_iff] at member
    obtain ⟨row, rowMember, sourceEq, _⟩ := member
    exact ⟨row, rowMember, sourceEq.symm.trans stationEq⟩
  · rintro ⟨row, rowMember, stationEq⟩
    obtain ⟨dot, dotMember⟩ :=
      row.dots_nonempty (frame.inhabited row rowMember)
    refine ⟨(row.station.val, dot), ?_, stationEq⟩
    rw [CanonicalFrame.mem_taggedDots_iff]
    exact ⟨row, rowMember, rfl, dotMember⟩

@[simp]
theorem stationCount_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).stationCount = frame.rows.length := by
  rw [stationCount, stationSupport_ofFrame,
    List.toFinset_card_of_nodup frame.station_values_nodup]
  simp

/-- Station projection recovers the unique stored row denotation. -/
theorem atStation_ofFrame (frame : CanonicalFrame)
    {row : CanonicalStationRow} (rowMember : row ∈ frame.rows) :
    (ofFrame frame).atStation row.station.val = row.row.dots := by
  ext dot
  rw [mem_atStation_ofFrame_iff]
  constructor
  · rintro ⟨other, otherMember, stationEq, dotMember⟩
    have same := frame.row_eq_of_mem_of_station_eq
      rowMember otherMember stationEq
    simpa [same] using dotMember
  · intro dotMember
    exact ⟨row, rowMember, rfl, dotMember⟩

/-- Canonical-frame cardinality agrees with the semantic carrier. -/
theorem card_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).card =
      (frame.rows.map fun row => row.row.dots.card).sum :=
  frame.taggedDots_card

/-- Tagged merge and intersection satisfy exact cardinality exchange. -/
theorem card_merge_add_card_intersection (left right : FrameSupport) :
    (merge left right).card + (intersection left right).card =
      left.card + right.card :=
  Finset.card_union_add_card_inter left.dots right.dots

/-- Intersection takes the smaller floor at every station. -/
theorem floorAt_intersection (left right : FrameSupport) (station : Nat) :
    (intersection left right).floorAt station =
      min (left.floorAt station) (right.floorAt station) := by
  simpa [floorAt] using MinervaOrder.FiniteSupport.floor_inter
    (left.atStation station) (right.atStation station)

/-- Floor is supermodular independently at every station. -/
theorem floorAt_supermodular (left right : FrameSupport) (station : Nat) :
    left.floorAt station + right.floorAt station ≤
      (merge left right).floorAt station +
        (intersection left right).floorAt station := by
  simpa [floorAt] using MinervaOrder.FiniteSupport.floor_supermodular
    (left.atStation station) (right.atStation station)

/-- Excess is submodular independently at every station. -/
theorem excessAt_submodular (left right : FrameSupport) (station : Nat) :
    (merge left right).excessAt station +
        (intersection left right).excessAt station ≤
      left.excessAt station + right.excessAt station := by
  simpa [excessAt] using MinervaOrder.FiniteSupport.excess_submodular
    (left.atStation station) (right.atStation station)

/-- Station-local excess is subadditive under semantic merge. -/
theorem excessAt_merge_le (left right : FrameSupport) (station : Nat) :
    (merge left right).excessAt station ≤
      left.excessAt station + right.excessAt station := by
  have submodular := excessAt_submodular left right station
  omega

/-- Station-local residual run count is subadditive under semantic merge. -/
theorem runCountAt_merge_le (left right : FrameSupport) (station : Nat) :
    (merge left right).runCountAt station ≤
      left.runCountAt station + right.runCountAt station := by
  simpa [runCountAt] using
    MinervaOrder.FiniteSupport.exceptionStarts_union_card_le
      (left.atStation station) (right.atStation station)

/-- A station-local subadditive observation remains subadditive when summed. -/
theorem sumAt_merge_le (left right : FrameSupport)
    (value : FrameSupport → Nat → Nat)
    (zeroOfAbsent : ∀ support station,
      station ∉ support.stationSupport → value support station = 0)
    (pointwise : ∀ station,
      value (merge left right) station ≤
        value left station + value right station) :
    (∑ station ∈ (merge left right).stationSupport,
        value (merge left right) station) ≤
      (∑ station ∈ left.stationSupport, value left station) +
        ∑ station ∈ right.stationSupport, value right station := by
  rw [stationSupport_merge]
  calc
    ∑ station ∈ left.stationSupport ∪ right.stationSupport,
          value (merge left right) station ≤
        ∑ station ∈ left.stationSupport ∪ right.stationSupport,
          (value left station + value right station) := by
      exact Finset.sum_le_sum fun station _ => pointwise station
    _ = (∑ station ∈ left.stationSupport ∪ right.stationSupport,
          value left station) +
        ∑ station ∈ left.stationSupport ∪ right.stationSupport,
          value right station := Finset.sum_add_distrib
    _ = (∑ station ∈ left.stationSupport, value left station) +
        ∑ station ∈ right.stationSupport, value right station := by
      have leftExtended :
          (∑ station ∈ left.stationSupport, value left station) =
            ∑ station ∈ left.stationSupport ∪ right.stationSupport,
              value left station :=
        Finset.sum_subset Finset.subset_union_left fun station _ absent =>
          zeroOfAbsent left station absent
      have rightExtended :
          (∑ station ∈ right.stationSupport, value right station) =
            ∑ station ∈ left.stationSupport ∪ right.stationSupport,
              value right station :=
        Finset.sum_subset Finset.subset_union_right fun station _ absent =>
          zeroOfAbsent right station absent
      rw [← leftExtended, ← rightExtended]

/-- Summed station excess is subadditive under semantic merge. -/
theorem totalExcess_merge_le (left right : FrameSupport) :
    (merge left right).totalExcess ≤
      left.totalExcess + right.totalExcess := by
  simpa [totalExcess] using
    sumAt_merge_le left right
      (fun support => support.excessAt)
      (fun support _ absent =>
        excessAt_eq_zero_of_not_mem_stationSupport support absent)
      (excessAt_merge_le left right)

/-- Summed residual run count is subadditive under semantic merge. -/
theorem totalRuns_merge_le (left right : FrameSupport) :
    (merge left right).totalRuns ≤ left.totalRuns + right.totalRuns := by
  simpa [totalRuns] using
    sumAt_merge_le left right
      (fun support => support.runCountAt)
      (fun support _ absent =>
        runCountAt_eq_zero_of_not_mem_stationSupport support absent)
      (runCountAt_merge_le left right)

/-- Station-local merge and intersection retain the exact exchange balance. -/
theorem exchangeAt (left right : FrameSupport) (station : Nat) :
    (merge left right).excessAt station +
        (intersection left right).excessAt station +
          (merge left right).floorAt station =
      left.excessAt station + right.excessAt station +
        max (left.floorAt station) (right.floorAt station) := by
  simpa [excessAt, floorAt] using MinervaOrder.FiniteSupport.exchange_balance
    (left.atStation station) (right.atStation station)

end FrameSupport

end pure

/-! ## Axiom footprint -/

/-- info: 'pure.FrameSupport.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.ext

/-- info: 'pure.FrameSupport.ext_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.ext_iff

/-- info: 'pure.FrameSupport.empty_dots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.empty_dots

/-- info: 'pure.FrameSupport.ofFrame_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.ofFrame_dots

/-- info: 'pure.FrameSupport.merge_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.merge_dots

/-- info: 'pure.FrameSupport.intersection_dots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.intersection_dots

/-- info: 'pure.FrameSupport.erase_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.erase_dots

/-- info: 'pure.FrameSupport.mem_atStation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.mem_atStation_iff

/-- info: 'pure.FrameSupport.atStation_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.atStation_empty

/-- info: 'pure.FrameSupport.stationSupport_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationSupport_empty

/-- info: 'pure.FrameSupport.stationCount_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationCount_empty

/-- info: 'pure.FrameSupport.totalExcess_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalExcess_empty

/-- info: 'pure.FrameSupport.totalRuns_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalRuns_empty

/-- info: 'pure.FrameSupport.atStation_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.atStation_merge

/-- info: 'pure.FrameSupport.stationSupport_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationSupport_merge

/-- info: 'pure.FrameSupport.stationCount_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationCount_merge_le

/-- info: 'pure.FrameSupport.atStation_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.atStation_intersection

/-- info: 'pure.FrameSupport.atStation_eq_empty_of_not_mem_stationSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pure.FrameSupport.atStation_eq_empty_of_not_mem_stationSupport

/-- info: 'pure.FrameSupport.excessAt_eq_zero_of_not_mem_stationSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pure.FrameSupport.excessAt_eq_zero_of_not_mem_stationSupport

/-- info: 'pure.FrameSupport.runCountAt_eq_zero_of_not_mem_stationSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pure.FrameSupport.runCountAt_eq_zero_of_not_mem_stationSupport

/-- info: 'pure.FrameSupport.atStation_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.atStation_erase

/-- info: 'pure.FrameSupport.mem_atStation_ofFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.mem_atStation_ofFrame_iff

/-- info: 'pure.FrameSupport.stationSupport_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationSupport_ofFrame

/-- info: 'pure.FrameSupport.stationCount_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.stationCount_ofFrame

/-- info: 'pure.FrameSupport.atStation_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.atStation_ofFrame

/-- info: 'pure.FrameSupport.card_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.card_ofFrame

/-- info: 'pure.FrameSupport.card_merge_add_card_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.card_merge_add_card_intersection

/-- info: 'pure.FrameSupport.floorAt_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.floorAt_intersection

/-- info: 'pure.FrameSupport.floorAt_supermodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.floorAt_supermodular

/-- info: 'pure.FrameSupport.excessAt_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.excessAt_submodular

/-- info: 'pure.FrameSupport.excessAt_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.excessAt_merge_le

/-- info: 'pure.FrameSupport.runCountAt_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.runCountAt_merge_le

/-- info: 'pure.FrameSupport.sumAt_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.sumAt_merge_le

/-- info: 'pure.FrameSupport.totalExcess_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalExcess_merge_le

/-- info: 'pure.FrameSupport.totalRuns_merge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalRuns_merge_le

/-- info: 'pure.FrameSupport.exchangeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.exchangeAt
