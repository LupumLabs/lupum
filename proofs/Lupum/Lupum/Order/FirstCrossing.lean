import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.NNReal.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Bornology.Real

/-!
# First crossing of a guard reading

A guard reads a real value along a path `φ : T → X`. Contact is closed: the
first crossing `τ` is the least time with `g (φ τ) ≤ θ`. It is unique.

* Continuity on `[a, b]` with opposite signs gives a first crossing in `(a, b]`.
  Continuity from the left gives exact contact `g (φ τ) = θ`.
* Without continuity, an antitone reading has an up-set as its crossing set. A
  first crossing exists if and only if the infimum is attained.
* A bracket `(lo, hi]` with opposite signs contains every first crossing when
  the reading is antitone. `τ ≤ hi` needs no antitonicity. Any interior split
  keeps the bracket; the tick midpoint halves its width.
* For a finite guard family, the first contact is the least member contact.
  Ties at that time are resolved by a declared least index. A sole member with
  contact at `hi` is the first member to cross.

The examples module shows that an antitone step has no first crossing, and that
the least index with contact at `hi` need not cross first.
-/

namespace Lupum.Order

variable {T X : Type*}

section Basic
variable [LinearOrder T] (φ : T → X) (g : X → ℝ) (θ : ℝ)

/-- Closed contact: the reading is at or below `θ` at `τ` and above it strictly before. -/
def FirstCrossing (τ : T) : Prop := g (φ τ) ≤ θ ∧ ∀ t < τ, θ < g (φ t)

/-- Times at which the reading is at or below the threshold. -/
def CrossingSet : Set T := {t | g (φ t) ≤ θ}

variable {φ g θ}

theorem firstCrossing_iff_isLeast {τ : T} :
    FirstCrossing φ g θ τ ↔ IsLeast (CrossingSet φ g θ) τ := by
  constructor
  · rintro ⟨h, before⟩
    refine ⟨h, fun t ht => ?_⟩
    by_contra lt
    exact (not_le.mpr (before t (not_le.mp lt))) ht
  · rintro ⟨h, lower⟩
    exact ⟨h, fun t lt => not_le.mp fun ht => (not_le.mpr lt) (lower ht)⟩

theorem FirstCrossing.unique {τ τ' : T} (h : FirstCrossing φ g θ τ)
    (h' : FirstCrossing φ g θ τ') : τ = τ' :=
  (firstCrossing_iff_isLeast.mp h).unique (firstCrossing_iff_isLeast.mp h')

theorem crossingSet_isUpperSet (anti : Antitone (g ∘ φ)) : IsUpperSet (CrossingSet φ g θ) :=
  fun _ _ le h => (anti le).trans h

theorem FirstCrossing.le_of_crossed {τ t : T} (h : FirstCrossing φ g θ τ)
    (ht : g (φ t) ≤ θ) : τ ≤ t :=
  (firstCrossing_iff_isLeast.mp h).2 ht

theorem FirstCrossing.lt_of_above (anti : Antitone (g ∘ φ)) {τ t : T}
    (h : FirstCrossing φ g θ τ) (ht : θ < g (φ t)) : t < τ :=
  not_le.mp fun le => (not_le.mpr ht) ((anti le).trans h.1)

/-- A reading above the threshold clears every earlier time. -/
theorem above_before (anti : Antitone (g ∘ φ)) {s : T} (hs : θ < g (φ s)) :
    ∀ t ≤ s, θ < g (φ t) :=
  fun _ le => hs.trans_le (anti le)

/-- Sign evidence at two times. -/
structure CrossingBracket (φ : T → X) (g : X → ℝ) (θ : ℝ) (lo hi : T) : Prop where
  lt : lo < hi
  above : θ < g (φ lo)
  crossed : g (φ hi) ≤ θ

/-- The upper end bounds every first crossing, for any guard. -/
theorem CrossingBracket.le_hi {lo hi τ : T} (b : CrossingBracket φ g θ lo hi)
    (h : FirstCrossing φ g θ τ) : τ ≤ hi :=
  h.le_of_crossed b.crossed

theorem CrossingBracket.mem_Ioc (anti : Antitone (g ∘ φ)) {lo hi τ : T}
    (b : CrossingBracket φ g θ lo hi) (h : FirstCrossing φ g θ τ) : τ ∈ Set.Ioc lo hi :=
  ⟨h.lt_of_above anti b.above, b.le_hi h⟩

/-- Any interior point keeps a bracket; no antitonicity is needed. -/
theorem CrossingBracket.split {lo hi m : T} (b : CrossingBracket φ g θ lo hi)
    (hm : m ∈ Set.Ioo lo hi) :
    (θ < g (φ m) ∧ CrossingBracket φ g θ m hi) ∨
      (g (φ m) ≤ θ ∧ CrossingBracket φ g θ lo m) := by
  rcases lt_or_ge θ (g (φ m)) with above | crossed
  · exact Or.inl ⟨above, hm.2, above, b.crossed⟩
  · exact Or.inr ⟨crossed, hm.1, b.above, crossed⟩

/-- Opposite signs force strict order under a monotone reparametrization. -/
theorem CrossingBracket.comp_monotone {S : Type*} [LinearOrder S] {time : S → T}
    (mono : Monotone time) {lo hi : S} (b : CrossingBracket (φ ∘ time) g θ lo hi) :
    CrossingBracket φ g θ (time lo) (time hi) := by
  refine ⟨lt_of_le_of_ne (mono b.lt.le) fun eq => ?_, b.above, b.crossed⟩
  have h := b.crossed
  simp only [Function.comp, ← eq] at h
  exact (not_le.mpr b.above) h

/-- The tick midpoint is interior and leaves at most half the width, rounded up. -/
theorem bisect_width {lo hi : ℕ} (two : lo + 2 ≤ hi) :
    lo + (hi - lo) / 2 ∈ Set.Ioo lo hi ∧ hi - (lo + (hi - lo) / 2) ≤ (hi - lo + 1) / 2 ∧
      lo + (hi - lo) / 2 - lo ≤ (hi - lo) / 2 := by
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

end Basic

section Lateness
open scoped NNReal
variable {φ : ℝ≥0 → X} {g : X → ℝ} {θ : ℝ}

/-- An event committed at `hi` is late by less than the bracket width. -/
theorem CrossingBracket.lateness (anti : Antitone (g ∘ φ)) {lo hi τ : ℝ≥0}
    (b : CrossingBracket φ g θ lo hi) (h : FirstCrossing φ g θ τ) :
    τ ≤ hi ∧ (hi : ℝ) - τ < hi - lo := by
  obtain ⟨lt, le⟩ := b.mem_Ioc anti h
  refine ⟨le, ?_⟩
  have : (lo : ℝ) < τ := lt
  linarith
end Lateness

section Existence
variable [ConditionallyCompleteLinearOrder T] [TopologicalSpace T] [OrderTopology T]
variable {φ : T → X} {g : X → ℝ} {θ : ℝ}

/-- Continuity alone gives a first contact; antitonicity is not needed here. -/
theorem exists_firstCrossing_Ioc {a b : T} (hab : a ≤ b)
    (cont : ContinuousOn (g ∘ φ) (Set.Icc a b)) (start : θ < g (φ a))
    (stop : g (φ b) ≤ θ) (before : ∀ t < a, θ < g (φ t)) :
    ∃ τ ∈ Set.Ioc a b, FirstCrossing φ g θ τ := by
  set s := Set.Icc a b ∩ (g ∘ φ) ⁻¹' Set.Iic θ with hs
  have closed : IsClosed s := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ne : s.Nonempty := ⟨b, ⟨hab, le_rfl⟩, stop⟩
  have bdd : BddBelow s := ⟨a, fun t ht => ht.1.1⟩
  have mem := closed.csInf_mem ne bdd
  set τ := sInf s
  have aτ : a < τ := lt_of_le_of_ne mem.1.1 fun eq => (not_le.mpr start) (eq ▸ mem.2)
  refine ⟨τ, ⟨aτ, mem.1.2⟩, mem.2, fun t lt => ?_⟩
  rcases lt_or_ge t a with ta | at'
  · exact before t ta
  · by_contra hle
    have ht : t ∈ s := ⟨⟨at', (lt.trans_le mem.1.2).le⟩, not_lt.mp hle⟩
    exact (not_le.mpr lt) (csInf_le bdd ht)

/-- Continuity from the left gives exact contact at the first crossing. -/
theorem FirstCrossing.eq [DenselyOrdered T] {τ a : T} (h : FirstCrossing φ g θ τ) (ha : a < τ)
    (cont : ContinuousOn (g ∘ φ) (Set.Icc a τ)) : g (φ τ) = θ := by
  obtain ⟨c, hc, eq⟩ := intermediate_value_Icc' ha.le cont
    (show θ ∈ Set.Icc ((g ∘ φ) τ) ((g ∘ φ) a) from ⟨h.1, (h.2 a ha).le⟩)
  have : τ ≤ c := h.le_of_crossed (le_of_eq eq)
  have : c = τ := le_antisymm hc.2 this
  subst this
  exact eq
end Existence

section Start
open scoped NNReal
variable {φ : ℝ≥0 → X} {g : X → ℝ} {θ : ℝ}

/-- From time zero: continuity on `[0, T]` and opposite signs give a first crossing. -/
theorem exists_firstCrossing {T : ℝ≥0} (cont : ContinuousOn (g ∘ φ) (Set.Icc 0 T))
    (start : θ < g (φ 0)) (stop : g (φ T) ≤ θ) :
    ∃ τ ∈ Set.Ioc 0 T, FirstCrossing φ g θ τ :=
  exists_firstCrossing_Ioc zero_le cont start stop fun _ ht => absurd ht (not_lt.mpr zero_le)

/-- With antitonicity the crossing set on `[0, T]` is the interval `[τ, T]`. -/
theorem crossingSet_inter_Icc (anti : Antitone (g ∘ φ)) {T τ : ℝ≥0}
    (h : FirstCrossing φ g θ τ) :
    CrossingSet φ g θ ∩ Set.Icc 0 T = Set.Icc τ T := by
  ext t
  constructor
  · rintro ⟨ht, -, le⟩
    exact ⟨h.le_of_crossed ht, le⟩
  · rintro ⟨le, le'⟩
    exact ⟨(anti le).trans h.1, zero_le, le'⟩
end Start

section Antitone
variable [ConditionallyCompleteLinearOrder T]
variable {φ : T → X} {g : X → ℝ} {θ : ℝ}

/-- An antitone crossing set contains every time after its infimum. -/
theorem Ioi_sInf_subset (anti : Antitone (g ∘ φ)) (ne : (CrossingSet φ g θ).Nonempty) :
    Set.Ioi (sInf (CrossingSet φ g θ)) ⊆ CrossingSet φ g θ := by
  intro t ht
  obtain ⟨c, hc, lt⟩ := exists_lt_of_csInf_lt ne ht
  exact crossingSet_isUpperSet anti lt.le hc

theorem firstCrossing_sInf_iff (bdd : BddBelow (CrossingSet φ g θ)) :
    FirstCrossing φ g θ (sInf (CrossingSet φ g θ)) ↔ g (φ (sInf (CrossingSet φ g θ))) ≤ θ := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun t lt => not_le.mp fun ht => ?_⟩⟩
  exact (not_le.mpr lt) (csInf_le bdd ht)

/-- A first crossing exists if and only if the crossing infimum is attained. -/
theorem exists_firstCrossing_iff (bdd : BddBelow (CrossingSet φ g θ)) :
    (∃ τ, FirstCrossing φ g θ τ) ↔ sInf (CrossingSet φ g θ) ∈ CrossingSet φ g θ := by
  constructor
  · rintro ⟨τ, h⟩
    have := (firstCrossing_iff_isLeast.mp h).csInf_eq
    rw [this]; exact h.1
  · intro h
    exact ⟨_, (firstCrossing_sInf_iff bdd).mpr h⟩

/-- A bracket holds the crossing infimum; it need not hold a first crossing. -/
theorem CrossingBracket.sInf_mem_Icc (anti : Antitone (g ∘ φ)) {lo hi : T}
    (b : CrossingBracket φ g θ lo hi) : sInf (CrossingSet φ g θ) ∈ Set.Icc lo hi := by
  have ne : (CrossingSet φ g θ).Nonempty := ⟨hi, b.crossed⟩
  refine ⟨le_csInf ne fun t ht => ?_, csInf_le ⟨lo, fun t ht => ?_⟩ b.crossed⟩
  · exact le_of_lt (not_le.mp fun le => (not_le.mpr (b.above.trans_le (anti le))) ht)
  · exact le_of_lt (not_le.mp fun le => (not_le.mpr (b.above.trans_le (anti le))) ht)
end Antitone

section Family
variable [LinearOrder T] {ι : Type*}
variable {φ : T → X} {g : ι → X → ℝ} {θ : ι → ℝ} {s : Finset ι}

/-- The family has crossed when some member has crossed. -/
def CrossingSetAny (φ : T → X) (g : ι → X → ℝ) (θ : ι → ℝ) (s : Finset ι) : Set T :=
  {t | ∃ i ∈ s, g i (φ t) ≤ θ i}

theorem isLeast_crossingSetAny_iff {τ : T} :
    IsLeast (CrossingSetAny φ g θ s) τ ↔
      (∃ i ∈ s, g i (φ τ) ≤ θ i) ∧ ∀ t < τ, ∀ i ∈ s, θ i < g i (φ t) := by
  constructor
  · rintro ⟨h, lower⟩
    exact ⟨h, fun t lt i hi => not_le.mp fun le => (not_le.mpr lt) (lower ⟨i, hi, le⟩)⟩
  · rintro ⟨h, before⟩
    refine ⟨h, fun t ⟨i, hi, le⟩ => not_lt.mp fun lt => (not_le.mpr (before t lt i hi)) le⟩

/-- The family's first contact is the least member contact. -/
theorem isLeast_crossingSetAny_inf' (hs : s.Nonempty) (τ : ι → T)
    (h : ∀ i ∈ s, FirstCrossing φ (g i) (θ i) (τ i)) :
    IsLeast (CrossingSetAny φ g θ s) (s.inf' hs τ) := by
  obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_inf' hs τ
  refine isLeast_crossingSetAny_iff.mpr ⟨⟨j, hj, eq ▸ (h j hj).1⟩, fun t lt i hi => ?_⟩
  exact (h i hi).2 t (lt.trans_le (Finset.inf'_le τ hi))

/-- For a common zero threshold the family reading is the least member reading. -/
theorem firstCrossing_inf'_iff (hs : s.Nonempty) {τ : T} :
    FirstCrossing φ (fun x => s.inf' hs (g · x)) 0 τ ↔ IsLeast (CrossingSetAny φ g 0 s) τ := by
  rw [isLeast_crossingSetAny_iff]
  simp only [FirstCrossing, Finset.inf'_le_iff, Finset.lt_inf'_iff, Pi.zero_apply]

variable [LinearOrder ι] in
open Classical in
/-- Declared index priority among members at the family contact. -/
noncomputable def selected {τ : T} (h : IsLeast (CrossingSetAny φ g θ s) τ) : ι :=
  (s.filter fun i => g i (φ τ) ≤ θ i).min' (by
    obtain ⟨i, hi, le⟩ := h.1
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, le⟩⟩)

/-- The selected member crosses first and has the least index with contact. -/
theorem selected_spec [LinearOrder ι] {τ : T} (h : IsLeast (CrossingSetAny φ g θ s) τ) :
    selected h ∈ s ∧ FirstCrossing φ (g (selected h)) (θ (selected h)) τ ∧
      ∀ j ∈ s, g j (φ τ) ≤ θ j → selected h ≤ j := by
  classical
  have mem := Finset.min'_mem (s.filter fun i => g i (φ τ) ≤ θ i) (by
    obtain ⟨i, hi, le⟩ := h.1
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, le⟩⟩)
  rw [Finset.mem_filter] at mem
  refine ⟨mem.1, ⟨mem.2, fun t lt => (isLeast_crossingSetAny_iff.mp h).2 t lt _ mem.1⟩,
    fun j hj le => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, le⟩)⟩

/-- Sign evidence for a guard family at two times. -/
structure CrossingBracketAny (φ : T → X) (g : ι → X → ℝ) (θ : ι → ℝ) (s : Finset ι)
    (lo hi : T) : Prop where
  lt : lo < hi
  above : ∀ i ∈ s, θ i < g i (φ lo)
  crossed : ∃ i ∈ s, g i (φ hi) ≤ θ i

theorem CrossingBracketAny.mem_Ioc (anti : ∀ i ∈ s, Antitone (g i ∘ φ)) {lo hi τ : T}
    (b : CrossingBracketAny φ g θ s lo hi) (h : IsLeast (CrossingSetAny φ g θ s) τ) :
    τ ∈ Set.Ioc lo hi := by
  refine ⟨not_le.mp fun le => ?_, h.2 b.crossed⟩
  obtain ⟨i, hi, cross⟩ := h.1
  exact (not_le.mpr ((b.above i hi).trans_le (anti i hi le))) cross

/-- Every member crossed at `hi` has its own first crossing in the bracket. -/
theorem CrossingBracketAny.member_mem_Ioc (anti : ∀ i ∈ s, Antitone (g i ∘ φ))
    {lo hi τ : T} (b : CrossingBracketAny φ g θ s lo hi) {i : ι} (hi_mem : i ∈ s)
    (cross : g i (φ hi) ≤ θ i) (h : FirstCrossing φ (g i) (θ i) τ) : τ ∈ Set.Ioc lo hi :=
  CrossingBracket.mem_Ioc (anti i hi_mem) ⟨b.lt, b.above i hi_mem, cross⟩ h

/-- A sole member with contact at `hi` crosses first, and alone, at the family contact. -/
theorem CrossingBracketAny.sole_first (anti : ∀ i ∈ s, Antitone (g i ∘ φ)) {lo hi τ : T}
    (b : CrossingBracketAny φ g θ s lo hi) {i : ι} (mem : i ∈ s)
    (others : ∀ j ∈ s, j ≠ i → θ j < g j (φ hi)) (h : IsLeast (CrossingSetAny φ g θ s) τ) :
    FirstCrossing φ (g i) (θ i) τ ∧ ∀ j ∈ s, g j (φ τ) ≤ θ j → j = i := by
  have only : ∀ j ∈ s, g j (φ τ) ≤ θ j → j = i := fun j hj cross =>
    by_contra fun ne => (not_le.mpr ((others j hj ne).trans_le (anti j hj (h.2 b.crossed)))) cross
  obtain ⟨j, hj, cross⟩ := h.1
  obtain rfl := only j hj cross
  exact ⟨⟨cross, fun t lt => (isLeast_crossingSetAny_iff.mp h).2 t lt _ mem⟩, only⟩

/-- A member above its threshold at `hi` is clear at every earlier time. -/
theorem clear_of_above {i : ι} (anti : Antitone (g i ∘ φ)) {hi : T} (h : θ i < g i (φ hi)) :
    ∀ t ≤ hi, θ i < g i (φ t) := above_before anti h
end Family

end Lupum.Order

/-- info: 'Lupum.Order.firstCrossing_iff_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.firstCrossing_iff_isLeast

/-- info: 'Lupum.Order.FirstCrossing.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossing.unique

/-- info: 'Lupum.Order.crossingSet_isUpperSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.crossingSet_isUpperSet

/-- info: 'Lupum.Order.FirstCrossing.le_of_crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossing.le_of_crossed

/-- info: 'Lupum.Order.FirstCrossing.lt_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossing.lt_of_above

/-- info: 'Lupum.Order.above_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.above_before

/-- info: 'Lupum.Order.CrossingBracket.le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.le_hi

/-- info: 'Lupum.Order.CrossingBracket.mem_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.mem_Ioc

/-- info: 'Lupum.Order.CrossingBracket.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.split

/-- info: 'Lupum.Order.CrossingBracket.comp_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.comp_monotone

/-- info: 'Lupum.Order.bisect_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.bisect_width

/-- info: 'Lupum.Order.CrossingBracket.lateness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.lateness

/-- info: 'Lupum.Order.exists_firstCrossing_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.exists_firstCrossing_Ioc

/-- info: 'Lupum.Order.FirstCrossing.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossing.eq

/-- info: 'Lupum.Order.exists_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.exists_firstCrossing

/-- info: 'Lupum.Order.crossingSet_inter_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.crossingSet_inter_Icc

/-- info: 'Lupum.Order.Ioi_sInf_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Ioi_sInf_subset

/-- info: 'Lupum.Order.firstCrossing_sInf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.firstCrossing_sInf_iff

/-- info: 'Lupum.Order.exists_firstCrossing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.exists_firstCrossing_iff

/-- info: 'Lupum.Order.CrossingBracket.sInf_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracket.sInf_mem_Icc

/-- info: 'Lupum.Order.isLeast_crossingSetAny_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.isLeast_crossingSetAny_iff

/-- info: 'Lupum.Order.isLeast_crossingSetAny_inf'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.isLeast_crossingSetAny_inf'

/-- info: 'Lupum.Order.firstCrossing_inf'_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.firstCrossing_inf'_iff

/-- info: 'Lupum.Order.selected_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.selected_spec

/-- info: 'Lupum.Order.CrossingBracketAny.mem_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracketAny.mem_Ioc

/-- info: 'Lupum.Order.CrossingBracketAny.member_mem_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracketAny.member_mem_Ioc

/-- info: 'Lupum.Order.CrossingBracketAny.sole_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.CrossingBracketAny.sole_first

/-- info: 'Lupum.Order.clear_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.clear_of_above
