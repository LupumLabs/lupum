import MinervaOrder.SignedEnvelope
import Mathlib.Data.Finset.Sort

/-!
# Normalized threshold cells

Positive cuts are the starts of cells; zero is the implicit first start. The
cap is a cut whenever positive, so the last cell is exactly the cap, including
height zero. Ordinals count cuts at or below a value. No `height + 1` sentinel
is stored, and normalization never enumerates the concrete coordinate range.
-/

namespace MinervaOrder.Threshold

/-- Validated positive cell starts, with the cap represented explicitly. -/
structure Partition (height : ℕ) where
  cuts : Finset ℕ
  positive : ∀ t ∈ cuts, 0 < t
  bounded : ∀ t ∈ cuts, t ≤ height
  cap : 0 < height → height ∈ cuts

namespace Partition

variable {h : ℕ}

/-- Discard trivial cuts and insert the positive cap; `boundaries` supplies sorting. -/
def ofCuts (h : ℕ) (raw : Finset ℕ) : Partition h where
  cuts := (insert h raw).filter (fun t => 0 < t ∧ t ≤ h)
  positive _ ht := (Finset.mem_filter.mp ht).2.1
  bounded _ ht := (Finset.mem_filter.mp ht).2.2
  cap hh := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hh, le_rfl⟩

/-- Normalize raw declarations, including unsorted lists and duplicates. -/
def normalize (h : ℕ) (raw : List ℕ) : Partition h := ofCuts h raw.toFinset

@[simp] theorem mem_normalize (raw : List ℕ) (t : ℕ) :
    t ∈ (normalize h raw).cuts ↔ (t = h ∨ t ∈ raw) ∧ 0 < t ∧ t ≤ h := by
  simp [normalize, ofCuts]

/-- Abstract height: one step per positive cut. -/
def size (C : Partition h) : ℕ := C.cuts.card

/-- The unique ordinal of the cell containing a concrete value. -/
def index (C : Partition h) (x : ℕ) : ℕ := (C.cuts.filter (· ≤ x)).card

theorem index_le (C : Partition h) (x : ℕ) : C.index x ≤ C.size :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem index_mono (C : Partition h) : Monotone C.index := by
  intro x y hxy
  exact Finset.card_le_card (fun _ ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hxy⟩)

@[simp] theorem index_zero (C : Partition h) : C.index 0 = 0 := by
  simp only [index, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hle
  exact (Nat.not_lt_of_ge hle) (C.positive t ht)

@[simp] theorem index_cap (C : Partition h) : C.index h = C.size := by
  unfold index size
  rw [Finset.filter_eq_self.mpr C.bounded]

/-- A cut separating two values strictly separates their cell ordinals. -/
theorem index_lt_of_cut (C : Partition h) {x y t : ℕ}
    (ht : t ∈ C.cuts) (hxt : x < t) (hty : t ≤ y) : C.index x < C.index y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨(fun _ hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans (Nat.le_of_lt (hxt.trans_le hty))⟩), ?_⟩
  intro heq
  have hm : t ∈ C.cuts.filter (· ≤ y) := Finset.mem_filter.mpr ⟨ht, hty⟩
  rw [← heq] at hm
  exact Nat.not_le_of_lt hxt (Finset.mem_filter.mp hm).2

/-- Every declared threshold has constant truth within a cell. -/
theorem threshold_iff (C : Partition h) {t : ℕ} (ht : t ∈ C.cuts) (x : ℕ) :
    t ≤ x ↔ C.index t ≤ C.index x := by
  refine ⟨fun hx => C.index_mono hx, fun hx => ?_⟩
  by_contra hn
  exact Nat.not_le_of_lt (C.index_lt_of_cut ht (Nat.lt_of_not_ge hn) le_rfl) hx

theorem threshold_const (C : Partition h) {x y t : ℕ}
    (heq : C.index x = C.index y) (ht : t ∈ C.cuts) : t ≤ x ↔ t ≤ y := by
  rw [C.threshold_iff ht, C.threshold_iff ht, heq]

/-- The terminal cell is precisely the singleton cap, also at height zero. -/
theorem index_eq_size_iff (C : Partition h) {x : ℕ} (hx : x ≤ h) :
    C.index x = C.size ↔ x = h := by
  refine ⟨fun heq => ?_, fun heq => heq ▸ C.index_cap⟩
  by_contra hn
  have hxh : x < h := lt_of_le_of_ne hx hn
  have hlt := C.index_lt_of_cut (C.cap (Nat.zero_lt_of_lt hxh)) hxh le_rfl
  rw [heq, C.index_cap] at hlt
  exact Nat.lt_irrefl _ hlt

theorem index_lt_size_iff (C : Partition h) {x : ℕ} (hx : x ≤ h) :
    C.index x < C.size ↔ x < h := by
  have := C.index_le x
  have := C.index_eq_size_iff hx
  omega

private theorem above_nonempty (C : Partition h) {x : ℕ} (hx : x < h) :
    (C.cuts.filter (x < ·)).Nonempty :=
  ⟨h, Finset.mem_filter.mpr ⟨C.cap (Nat.zero_lt_of_lt hx), hx⟩⟩

/-- The next actual cut, without a conceptual sentinel beyond the cap. -/
def next (C : Partition h) (x : ℕ) (hx : x < h) : ℕ :=
  (C.cuts.filter (x < ·)).min' (C.above_nonempty hx)

theorem next_mem (C : Partition h) {x : ℕ} (hx : x < h) : C.next x hx ∈ C.cuts :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem lt_next (C : Partition h) {x : ℕ} (hx : x < h) : x < C.next x hx :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem next_le_cap (C : Partition h) {x : ℕ} (hx : x < h) : C.next x hx ≤ h :=
  C.bounded _ (C.next_mem hx)

theorem next_le (C : Partition h) {x t : ℕ} (hx : x < h)
    (ht : t ∈ C.cuts) (hxt : x < t) : C.next x hx ≤ t :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht, hxt⟩)

/-- All sources before the next boundary stay in the same cell. -/
theorem index_before_next (C : Partition h) {x y : ℕ} (hx : x < h)
    (hxy : x ≤ y) (hy : y < C.next x hx) : C.index y = C.index x := by
  unfold index
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, hty⟩
    refine ⟨ht, ?_⟩
    by_contra hn
    have := C.next_le hx ht (Nat.lt_of_not_ge hn)
    omega
  · rintro ⟨ht, htx⟩
    exact ⟨ht, htx.trans hxy⟩

/-- Crossing the next boundary advances exactly one ordinal. -/
theorem index_next (C : Partition h) {x : ℕ} (hx : x < h) :
    C.index (C.next x hx) = C.index x + 1 := by
  have heq : C.cuts.filter (· ≤ C.next x hx) =
      insert (C.next x hx) (C.cuts.filter (· ≤ x)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht, hle⟩
      by_cases htx : t ≤ x
      · exact Or.inr ⟨ht, htx⟩
      · exact Or.inl (le_antisymm hle (C.next_le hx ht (Nat.lt_of_not_ge htx)))
    · rintro (rfl | ⟨ht, htx⟩)
      · exact ⟨C.next_mem hx, le_rfl⟩
      · exact ⟨ht, htx.trans (Nat.le_of_lt (C.lt_next hx))⟩
  unfold index
  rw [heq, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, not_and]
  exact fun _ => Nat.not_le_of_lt (C.lt_next hx)

/-- A unit increment either stutters or crosses exactly one boundary. -/
theorem index_succ (C : Partition h) (x : ℕ) :
    C.index (x + 1) = C.index x ∨ C.index (x + 1) = C.index x + 1 := by
  by_cases hm : x + 1 ∈ C.cuts
  · right
    have heq : C.cuts.filter (· ≤ x + 1) = insert (x + 1) (C.cuts.filter (· ≤ x)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ht, hle⟩
        by_cases he : t = x + 1
        · exact Or.inl he
        · exact Or.inr ⟨ht, by omega⟩
      · rintro (rfl | ⟨ht, hle⟩)
        · exact ⟨hm, le_rfl⟩
        · exact ⟨ht, by omega⟩
    unfold index
    rw [heq, Finset.card_insert_of_notMem (by simp)]
  · left
    unfold index
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hle⟩
      exact ⟨ht, by have : t ≠ x + 1 := fun he => hm (he ▸ ht); omega⟩
    · rintro ⟨ht, hle⟩
      exact ⟨ht, by omega⟩

/-- Coverage and uniqueness, stated using the canonical ordinal map. -/
theorem exists_unique_cell (C : Partition h) (x : ℕ) :
    ∃! k : Fin (C.size + 1), k.val = C.index x := by
  exact ⟨⟨C.index x, Nat.lt_succ_of_le (C.index_le x)⟩, rfl,
    fun _ hk => Fin.ext hk⟩

/-- The whole cell above a value ends exactly before its next boundary. -/
theorem same_cell_iff (C : Partition h) {x y : ℕ} (hx : x < h) (hxy : x ≤ y) :
    C.index y = C.index x ↔ y < C.next x hx := by
  refine ⟨fun heq => ?_, C.index_before_next hx hxy⟩
  by_contra hn
  have hle := C.index_mono (Nat.le_of_not_gt hn)
  rw [C.index_next, heq] at hle
  omega

/-- A canonical, strictly ordered enumeration of every cell start. -/
def boundaries (C : Partition h) : List ℕ := (insert 0 C.cuts).sort

theorem boundaries_sorted (C : Partition h) : C.boundaries.SortedLT :=
  Finset.sortedLT_sort _

/-- Every ordinal is inhabited by a lawful concrete value. -/
theorem index_surjective (C : Partition h) (k : ℕ) (hk : k ≤ C.size) :
    ∃ x, x ≤ h ∧ C.index x = k := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, C.index_zero⟩
  | succ k ih =>
    obtain ⟨x, hx, heq⟩ := ih (by omega)
    have hlt : x < h := (C.index_lt_size_iff hx).mp (by omega)
    exact ⟨C.next x hlt, C.next_le_cap hlt, by rw [C.index_next, heq]⟩

end Partition
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Partition.mem_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.mem_normalize

/-- info: 'MinervaOrder.Threshold.Partition.index_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_le

/-- info: 'MinervaOrder.Threshold.Partition.index_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_mono

/-- info: 'MinervaOrder.Threshold.Partition.index_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_zero

/-- info: 'MinervaOrder.Threshold.Partition.index_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_cap

/-- info: 'MinervaOrder.Threshold.Partition.index_lt_of_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_lt_of_cut

/-- info: 'MinervaOrder.Threshold.Partition.threshold_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.threshold_iff

/-- info: 'MinervaOrder.Threshold.Partition.threshold_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.threshold_const

/-- info: 'MinervaOrder.Threshold.Partition.index_eq_size_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_eq_size_iff

/-- info: 'MinervaOrder.Threshold.Partition.index_lt_size_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_lt_size_iff

/-- info: 'MinervaOrder.Threshold.Partition.next_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.next_mem

/-- info: 'MinervaOrder.Threshold.Partition.lt_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.lt_next

/-- info: 'MinervaOrder.Threshold.Partition.next_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.next_le_cap

/-- info: 'MinervaOrder.Threshold.Partition.next_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.next_le

/-- info: 'MinervaOrder.Threshold.Partition.index_before_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_before_next

/-- info: 'MinervaOrder.Threshold.Partition.index_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_next

/-- info: 'MinervaOrder.Threshold.Partition.index_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_succ

/-- info: 'MinervaOrder.Threshold.Partition.exists_unique_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.exists_unique_cell

/-- info: 'MinervaOrder.Threshold.Partition.same_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.same_cell_iff

/-- info: 'MinervaOrder.Threshold.Partition.boundaries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.boundaries_sorted

/-- info: 'MinervaOrder.Threshold.Partition.index_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Partition.index_surjective
