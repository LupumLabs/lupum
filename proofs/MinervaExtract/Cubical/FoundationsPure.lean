import Cubical.Model
import Mathlib.Combinatorics.Colex

/-! # Foundations of the cube kernel: the model

Pure facts about `Cubical.Model`, no generated code.

* Mixed radix on ℕ-indexed digits: `radixProd e n` (the product of the radices `e j + 1`
  below place `n`) and `radixSum e y n` (the value of the first `n` digits of `y`).
  `size_eq_radixProd`, `pos_eq_radixSum` and `pos_vert` translate `size` and `pos`.
* `pos`: `pos_lt_size` (in the box, below `size`), `pos_injOn` (injective on the box),
  `pos_le_pos`, `pos_lt_pos` (monotone for the componentwise order, strictly off the
  diagonal, with no box hypothesis), `digitsOf` (the digit recursion of `digits`):
  `digitsOf_inBox`, `pos_digitsOf`, `pos_digitsOf_of_lt`, `digitsOf_pos`.
* `down` and `up`: `down_le`, `down_ne`, `pos_down_lt` (the bottom of a nonempty cube has a
  smaller cell), `inBox_down`, `le_up`, `inBox_of_inBox_up`.
* Masks: `mem_axes` (membership is `Nat.testBit`), `axes_zero`, `axes_and`, `axes_or`,
  `mem_axes_xor`, `axes_single`, `axes_pair`, `axes_xor_single`, `axes_injOn`,
  `axes_surj`, `axes_bijOn`, `existsUnique_axes`, `and_eq_self_iff` and
  `and_eq_right_iff` (submask), `card_axes` (cardinality is `ones`, the number of set
  bits), `testBit_and_pred` (`m &&& (m - 1)` clears the lowest set bit), `ones_and_pred`
  (so it has one set bit fewer), `lt_two_pow_iff_testBit` and `testBit_eq_false_of_lt`
  (below `2 ^ K` means no bit at `K` or above).
* Set bits: `bitsOf`, `mem_bitsOf`, `ones` (`(bitsOf n).card`), `ones_zero`, `ones_pos`,
  `ones_le`.
-/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## Mixed radix arithmetic -/

/-- The product of the radices `e j + 1` of the places below `n`. -/
def radixProd (e : ℕ → ℕ) (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, (e j + 1)

/-- The value of the first `n` digits of `y` in mixed radix `e + 1`, place 0 least
significant. -/
def radixSum (e y : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, y j * radixProd e j

@[simp] theorem radixProd_zero (e : ℕ → ℕ) : radixProd e 0 = 1 := by simp [radixProd]

theorem radixProd_succ (e : ℕ → ℕ) (n : ℕ) :
    radixProd e (n + 1) = radixProd e n * (e n + 1) := by
  simp [radixProd, Finset.prod_range_succ]

theorem radixProd_pos (e : ℕ → ℕ) (n : ℕ) : 0 < radixProd e n :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem radixProd_mono (e : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : radixProd e n ≤ radixProd e m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [radixProd_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- A radix divides into every later product: `e n + 1 ≤ radixProd e (n + 1)`. -/
theorem radix_le_radixProd (e : ℕ → ℕ) (n : ℕ) : e n + 1 ≤ radixProd e (n + 1) := by
  rw [radixProd_succ]
  exact Nat.le_mul_of_pos_left _ (radixProd_pos e n)

@[simp] theorem radixSum_zero (e y : ℕ → ℕ) : radixSum e y 0 = 0 := by simp [radixSum]

theorem radixSum_succ (e y : ℕ → ℕ) (n : ℕ) :
    radixSum e y (n + 1) = radixSum e y n + y n * radixProd e n := by
  simp [radixSum, Finset.sum_range_succ]

theorem radixSum_congr (e : ℕ → ℕ) {y z : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, y j = z j) :
    radixSum e y n = radixSum e z n :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

/-- Digits within their radices have a value below the product of the radices. -/
theorem radixSum_lt (e y : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, y j ≤ e j) :
    radixSum e y n < radixProd e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [radixSum_succ, radixProd_succ]
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h n (by omega)
    calc radixSum e y n + y n * radixProd e n < radixProd e n + y n * radixProd e n := by omega
      _ = (y n + 1) * radixProd e n := by ring
      _ ≤ (e n + 1) * radixProd e n := Nat.mul_le_mul_right _ (by omega)
      _ = radixProd e n * (e n + 1) := by ring

/-- Digits within their radices are determined by their value. -/
theorem radixSum_inj (e y z : ℕ → ℕ) (n : ℕ) (hy : ∀ j < n, y j ≤ e j)
    (hz : ∀ j < n, z j ≤ e j) (h : radixSum e y n = radixSum e z n) : ∀ j < n, y j = z j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [radixSum_succ, radixSum_succ] at h
    have hly := radixSum_lt e y n fun j hj => hy j (by omega)
    have hlz := radixSum_lt e z n fun j hj => hz j (by omega)
    have hp := radixProd_pos e n
    have hdy : (radixSum e y n + y n * radixProd e n) / radixProd e n = y n := by
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hly, zero_add]
    have hdz : (radixSum e z n + z n * radixProd e n) / radixProd e n = z n := by
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlz, zero_add]
    have hyn : y n = z n := by rw [← hdy, ← hdz, h]
    have hrest : radixSum e y n = radixSum e z n := by rw [hyn] at h; omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih (fun j hj => hy j (by omega)) (fun j hj => hz j (by omega)) hrest j hj
    · exact hyn

theorem radixSum_le_of_le (e : ℕ → ℕ) {y z : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, y j ≤ z j) :
    radixSum e y n ≤ radixSum e z n :=
  Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h j (Finset.mem_range.mp hj))

theorem radixSum_lt_of_le (e : ℕ → ℕ) {y z : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, y j ≤ z j)
    (hlt : ∃ j < n, y j < z j) : radixSum e y n < radixSum e z n := by
  obtain ⟨j, hj, hyz⟩ := hlt
  exact Finset.sum_lt_sum (fun j hj => Nat.mul_le_mul_right _ (h j (Finset.mem_range.mp hj)))
    ⟨j, Finset.mem_range.mpr hj, Nat.mul_lt_mul_of_pos_right hyz (radixProd_pos e j)⟩

/-- The digit recursion: digit `j` of `c` is `c / radixProd e j % (e j + 1)`, and the first
`n` digits have value `c % radixProd e n`. -/
theorem radixSum_digits (e : ℕ → ℕ) (c n : ℕ) :
    radixSum e (fun j => c / radixProd e j % (e j + 1)) n = c % radixProd e n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [radixSum_succ, ih, radixProd_succ, Nat.mod_mul]
    ring

/-! ## The model in mixed radix terms -/

/-- Coordinate `j` of an array as a natural number (0 past the end). -/
def coord {K : Usize} (v : Array Usize K) (j : ℕ) : ℕ := (v.val[j]!).val

theorem vert_apply {K : Usize} (v : Array Usize K) (i : Fin K.val) :
    vert v i = coord v i.val := rfl

/-- A vector on the axes, extended by 0 to all of ℕ. -/
def extN {K : Usize} (x : Fin K.val → ℕ) (j : ℕ) : ℕ :=
  if h : j < K.val then x ⟨j, h⟩ else 0

@[simp] theorem extN_val {K : Usize} (x : Fin K.val → ℕ) (i : Fin K.val) :
    extN x i.val = x i := by
  simp [extN, i.isLt]

theorem size_eq_radixProd {K : Usize} (extent : Array Usize K) :
    size extent = radixProd (coord extent) K.val := by
  unfold size radixProd
  exact Fin.prod_univ_eq_prod_range (fun j => coord extent j + 1) K.val

/-- The stride of axis `i` in `pos` is `radixProd` at `i`. -/
theorem stride_eq {K : Usize} (extent : Array Usize K) (i : Fin K.val) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin K.val => j < i), (vert extent j + 1) =
      radixProd (coord extent) i.val := by
  have hmap : (Finset.univ.filter (fun j : Fin K.val => j < i)).map Fin.valEmbedding =
      Finset.range i.val := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  unfold radixProd
  rw [← hmap, Finset.prod_map]
  rfl

theorem pos_eq_radixSum {K : Usize} (extent : Array Usize K) (x : Fin K.val → ℕ) :
    pos extent x = radixSum (coord extent) (extN x) K.val := by
  unfold pos radixSum
  rw [← Fin.sum_univ_eq_sum_range (fun j => extN x j * radixProd (coord extent) j) K.val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stride_eq, extN_val]

theorem pos_vert {K : Usize} (extent v : Array Usize K) :
    pos extent (vert v) = radixSum (coord extent) (coord v) K.val := by
  rw [pos_eq_radixSum]
  exact radixSum_congr _ fun j hj => by simp [extN, hj, vert, coord]

theorem inBox_iff {K : Usize} (extent : Array Usize K) (x : Fin K.val → ℕ) :
    InBox extent x ↔ ∀ j < K.val, extN x j ≤ coord extent j := by
  constructor
  · intro h j hj
    simp only [extN, hj, _root_.dite_true]
    exact h ⟨j, hj⟩
  · intro h i
    have := h i.val i.isLt
    rw [extN_val] at this
    exact this

theorem inBox_vert_iff {K : Usize} (extent v : Array Usize K) :
    InBox extent (vert v) ↔ ∀ j < K.val, coord v j ≤ coord extent j := by
  rw [inBox_iff]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  simp [extN, hj, vert, coord]

/-! ## `pos` -/

/-- A vector in the box has a cell below `size`. -/
theorem pos_lt_size {K : Usize} {extent : Array Usize K} {x : Fin K.val → ℕ}
    (hx : InBox extent x) : pos extent x < size extent := by
  rw [pos_eq_radixSum, size_eq_radixProd]
  exact radixSum_lt _ _ _ ((inBox_iff extent x).mp hx)

/-- `pos` is injective on the box. -/
theorem pos_injOn {K : Usize} {extent : Array Usize K} {x y : Fin K.val → ℕ}
    (hx : InBox extent x) (hy : InBox extent y) (h : pos extent x = pos extent y) : x = y := by
  rw [pos_eq_radixSum, pos_eq_radixSum] at h
  have := radixSum_inj _ _ _ _ ((inBox_iff extent x).mp hx) ((inBox_iff extent y).mp hy) h
  funext i
  simpa using this i.val i.isLt

/-- `pos` is monotone for the componentwise order. -/
theorem pos_le_pos {K : Usize} (extent : Array Usize K) {x t : Fin K.val → ℕ}
    (hle : ∀ i, x i ≤ t i) : pos extent x ≤ pos extent t := by
  rw [pos_eq_radixSum, pos_eq_radixSum]
  apply radixSum_le_of_le
  intro j hj
  simpa [extN, hj] using hle ⟨j, hj⟩

/-- A vector below `t` componentwise and distinct from `t` has a smaller cell (no box
hypothesis: every stride is positive). -/
theorem pos_lt_pos {K : Usize} (extent : Array Usize K) {x t : Fin K.val → ℕ}
    (hle : ∀ i, x i ≤ t i) (hne : x ≠ t) : pos extent x < pos extent t := by
  rw [pos_eq_radixSum, pos_eq_radixSum]
  apply radixSum_lt_of_le
  · intro j hj
    simpa [extN, hj] using hle ⟨j, hj⟩
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ t i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact ⟨i.val, i.isLt, by simpa using lt_of_le_of_ne (hle i) hi⟩

/-- The digits of a cell index, axis 0 first: what the generated `digits` computes. -/
def digitsOf {K : Usize} (extent : Array Usize K) (c : ℕ) : Fin K.val → ℕ :=
  fun i => c / radixProd (coord extent) i.val % (vert extent i + 1)

theorem digitsOf_inBox {K : Usize} (extent : Array Usize K) (c : ℕ) :
    InBox extent (digitsOf extent c) :=
  fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

theorem pos_digitsOf {K : Usize} (extent : Array Usize K) (c : ℕ) :
    pos extent (digitsOf extent c) = c % size extent := by
  rw [pos_eq_radixSum, size_eq_radixProd, ← radixSum_digits]
  exact radixSum_congr _ fun j hj => by simp [extN, hj, digitsOf, vert, coord]

/-- The digit recursion inverts `pos` below `size`. -/
theorem pos_digitsOf_of_lt {K : Usize} {extent : Array Usize K} {c : ℕ} (h : c < size extent) :
    pos extent (digitsOf extent c) = c := by
  rw [pos_digitsOf, Nat.mod_eq_of_lt h]

/-- The digit recursion inverts `pos` on the box. -/
theorem digitsOf_pos {K : Usize} {extent : Array Usize K} {x : Fin K.val → ℕ}
    (hx : InBox extent x) : digitsOf extent (pos extent x) = x :=
  pos_injOn (digitsOf_inBox extent _) hx (pos_digitsOf_of_lt (pos_lt_size hx))

/-! ## `down` and `up` against the box -/

theorem down_le {K : Usize} (t : Fin K.val → ℕ) (A : Finset (Fin K.val)) (i : Fin K.val) :
    down t A i ≤ t i := by
  unfold down
  split_ifs <;> omega

theorem down_ne {K : Usize} {t : Fin K.val → ℕ} {A : Finset (Fin K.val)}
    (hpos : ∀ i ∈ A, 0 < t i) (hA : A.Nonempty) : down t A ≠ t := by
  obtain ⟨i, hi⟩ := hA
  intro h
  have h1 := congrFun h i
  have h2 := hpos i hi
  simp only [down, hi, if_true] at h1
  omega

/-- The bottom of a nonempty cube below `t` has a smaller cell than `t`. -/
theorem pos_down_lt {K : Usize} (extent : Array Usize K) {t : Fin K.val → ℕ}
    {A : Finset (Fin K.val)} (hpos : ∀ i ∈ A, 0 < t i) (hA : A.Nonempty) :
    pos extent (down t A) < pos extent t :=
  pos_lt_pos extent (down_le t A) (down_ne hpos hA)

theorem inBox_down {K : Usize} {extent : Array Usize K} {t : Fin K.val → ℕ}
    (h : InBox extent t) (A : Finset (Fin K.val)) : InBox extent (down t A) :=
  fun i => (down_le t A i).trans (h i)

theorem le_up {K : Usize} (x : Fin K.val → ℕ) (A : Finset (Fin K.val)) (i : Fin K.val) :
    x i ≤ up x A i := by
  unfold up
  split_ifs <;> omega

/-- A vector with some `up` in the box is in the box. -/
theorem inBox_of_inBox_up {K : Usize} {extent : Array Usize K} {x : Fin K.val → ℕ}
    {A : Finset (Fin K.val)} (h : InBox extent (up x A)) : InBox extent x :=
  fun i => (le_up x A i).trans (h i)

/-! ## Set bits -/

/-- The set bits of `n`. -/
def bitsOf (n : ℕ) : Finset ℕ := (Finset.range n).filter fun j => n.testBit j = true

theorem mem_bitsOf {n j : ℕ} : j ∈ bitsOf n ↔ n.testBit j = true := by
  unfold bitsOf
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

/-- The number of set bits. -/
def ones (n : ℕ) : ℕ := (bitsOf n).card

@[simp] theorem ones_zero : ones 0 = 0 := by simp [ones, bitsOf]

theorem ones_pos {m : ℕ} (hm : m ≠ 0) : 0 < ones m := by
  have hex : ∃ k, m.testBit k = true := by
    by_contra h
    push Not at h
    exact hm (Nat.eq_of_testBit_eq fun j => by simpa using h j)
  obtain ⟨k, hk⟩ := hex
  exact Finset.card_pos.mpr ⟨k, mem_bitsOf.mpr hk⟩

theorem testBit_eq_false_of_lt {a n j : ℕ} (ha : a < 2 ^ n) (hj : n ≤ j) :
    a.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj))

theorem lt_two_pow_iff_testBit {a n : ℕ} : a < 2 ^ n ↔ ∀ j, a.testBit j = true → j < n := by
  constructor
  · intro ha j hj
    by_contra h
    push Not at h
    rw [testBit_eq_false_of_lt ha h] at hj
    exact Bool.false_ne_true hj
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_contra hb
    have := h j (by simpa using hb)
    omega

theorem ones_le {m n : ℕ} (h : m < 2 ^ n) : ones m ≤ n := by
  unfold ones
  calc (bitsOf m).card ≤ (Finset.range n).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_range.mpr (lt_two_pow_iff_testBit.mp h j (mem_bitsOf.mp hj))
    _ = n := Finset.card_range n

/-- `m &&& (m - 1)` clears the lowest set bit `k` of `m` and keeps the others. -/
theorem testBit_and_pred {m : ℕ} (hm : m ≠ 0) :
    ∃ k, m.testBit k = true ∧
      ∀ j, (m &&& (m - 1)).testBit j = (m.testBit j && decide (j ≠ k)) := by
  classical
  have hex : ∃ k, m.testBit k = true := by
    by_contra h
    push Not at h
    exact hm (Nat.eq_of_testBit_eq fun j => by simpa using h j)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set k := Nat.find hex with hkdef
  have hk : m.testBit k = true := Nat.find_spec hex
  have hlow : ∀ j < k, m.testBit j = false := fun j hj => by
    simpa using Nat.find_min hex hj
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm' : m = 2 ^ (k + 1) * (m >>> (k + 1)) + 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hj
    · rw [Nat.testBit_two_pow]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [hlow j hj]
        simp only [false_eq_decide_iff]
        omega
      · simp [hk]
    · rw [Nat.testBit_shiftRight]
      congr 1
      omega
  have hm1 : m - 1 = 2 ^ (k + 1) * (m >>> (k + 1)) + (2 ^ k - 1) := by omega
  have hb1 : ∀ j, (m - 1).testBit j = if j < k + 1 then decide (j < k) else m.testBit j := by
    intro j
    rw [hm1, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
    split_ifs with hj
    · rfl
    · rw [Nat.testBit_shiftRight]
      congr 1
      omega
  intro j
  rw [Nat.testBit_land, hb1]
  split_ifs with hj
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · simp [hlow j hj]
    · simp
  · have : j ≠ k := by omega
    simp [this]

/-- `m &&& (m - 1)` has one set bit fewer than `m`, for `m ≠ 0`. -/
theorem ones_and_pred {m : ℕ} (hm : m ≠ 0) : ones (m &&& (m - 1)) + 1 = ones m := by
  classical
  obtain ⟨k, hk, hbits⟩ := testBit_and_pred hm
  have hset : bitsOf (m &&& (m - 1)) = (bitsOf m).erase k := by
    ext j
    simp only [mem_bitsOf, hbits, Finset.mem_erase, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  unfold ones
  rw [hset, Finset.card_erase_of_mem (mem_bitsOf.mpr hk)]
  have : 0 < (bitsOf m).card := Finset.card_pos.mpr ⟨k, mem_bitsOf.mpr hk⟩
  omega

/-! ## Masks -/

theorem mem_axes {K : Usize} {a : U32} {i : Fin K.val} :
    i ∈ axes K a ↔ a.val.testBit i.val = true := by
  simp [axes]

@[simp] theorem axes_zero (K : Usize) : axes K 0#u32 = ∅ := by
  ext i
  simp [axes]

theorem axes_and (K : Usize) (a b : U32) : axes K (a &&& b) = axes K a ∩ axes K b := by
  ext i
  simp [axes, UScalar.val_and]

theorem axes_or (K : Usize) (a b : U32) : axes K (a ||| b) = axes K a ∪ axes K b := by
  ext i
  simp [axes, UScalar.val_or]

theorem mem_axes_xor {K : Usize} {a b : U32} {i : Fin K.val} :
    i ∈ axes K (a ^^^ b) ↔ (a.val.testBit i.val ^^ b.val.testBit i.val) = true := by
  simp [axes, UScalar.val_xor, Nat.testBit_xor]

/-- The mask `2 ^ i` names the single axis `i`. -/
theorem axes_single {K : Usize} {m : U32} {i : Fin K.val} (hm : m.val = 2 ^ i.val) :
    axes K m = {i} := by
  ext j
  simp only [axes, hm, Nat.testBit_two_pow, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
  exact eq_comm

/-- The mask `2 ^ i ||| 2 ^ j` names the axes `i` and `j`. -/
theorem axes_pair {K : Usize} {m n : U32} {i j : Fin K.val} (hm : m.val = 2 ^ i.val)
    (hn : n.val = 2 ^ j.val) : axes K (m ||| n) = {i, j} := by
  rw [axes_or, axes_single hm, axes_single hn]
  rfl

/-- Removing axis `i` from a mask that has it: `a ^^^ 2 ^ i`. -/
theorem axes_xor_single {K : Usize} {a m : U32} {i : Fin K.val} (hm : m.val = 2 ^ i.val)
    (hi : i ∈ axes K a) : axes K (a ^^^ m) = (axes K a).erase i := by
  rw [mem_axes] at hi
  have hb : ∀ k : ℕ, m.val.testBit k = decide (i.val = k) := by
    intro k
    rw [hm, Nat.testBit_two_pow]
  ext j
  rw [mem_axes_xor, hb, Finset.mem_erase, mem_axes]
  by_cases hji : j = i
  · subst hji
    simp [hi]
  · have : ¬ i.val = j.val := fun h => hji (Fin.ext h.symm)
    simp [this, hji]

/-- A mask below `2 ^ K` is determined by its axes. -/
theorem axes_injOn {K : Usize} {a b : U32} (ha : a.val < 2 ^ K.val) (hb : b.val < 2 ^ K.val)
    (h : axes K a = axes K b) : a = b := by
  rw [UScalar.eq_equiv]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < K.val
  · have := congrArg (fun s => (⟨j, hj⟩ : Fin K.val) ∈ s) h
    simp only [mem_axes, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  · rw [testBit_eq_false_of_lt ha (by omega), testBit_eq_false_of_lt hb (by omega)]

/-- With at most 32 axes, every set of axes is the set of a mask below `2 ^ K`. -/
theorem axes_surj {K : Usize} (hK : K.val ≤ 32) (S : Finset (Fin K.val)) :
    ∃ a : U32, a.val < 2 ^ K.val ∧ axes K a = S := by
  classical
  set s := S.map Fin.valEmbedding
  have hs : ∀ k ∈ s, k < K.val := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact i.isLt
  have hlt : ∑ k ∈ s, 2 ^ k < 2 ^ K.val := Nat.geomSum_lt (le_refl 2) hs
  have h32 : ∑ k ∈ s, 2 ^ k < 2 ^ UScalarTy.U32.numBits := by
    have : 2 ^ K.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hK
    simp only [UScalarTy.U32_numBits_eq]
    omega
  refine ⟨UScalar.ofNatCore (∑ k ∈ s, 2 ^ k) h32, hlt, ?_⟩
  ext i
  rw [mem_axes]
  change (∑ k ∈ s, 2 ^ k).testBit i.val = true ↔ i ∈ S
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp [s, Fin.val_inj]

/-- With at most 32 axes, `axes K` is a bijection from the masks below `2 ^ K` onto all sets
of axes. -/
theorem axes_bijOn {K : Usize} (hK : K.val ≤ 32) :
    Set.BijOn (axes K) {a : U32 | a.val < 2 ^ K.val} Set.univ :=
  ⟨fun _ _ => Set.mem_univ _, fun _ ha _ hb h => axes_injOn ha hb h,
    fun S _ => by
      obtain ⟨a, ha, h⟩ := axes_surj hK S
      exact ⟨a, ha, h⟩⟩

theorem existsUnique_axes {K : Usize} (hK : K.val ≤ 32) (S : Finset (Fin K.val)) :
    ∃! a : U32, a.val < 2 ^ K.val ∧ axes K a = S := by
  obtain ⟨a, ha, h⟩ := axes_surj hK S
  exact ⟨a, ⟨ha, h⟩, fun b ⟨hb, h'⟩ => axes_injOn hb ha (h'.trans h.symm)⟩

/-- `b` is a submask of `a` (the Rust test `b & a == b`) iff its axes are among those of
`a`, for `b` below `2 ^ K`. -/
theorem and_eq_self_iff {K : Usize} {a b : U32} (hb : b.val < 2 ^ K.val) :
    b &&& a = b ↔ axes K b ⊆ axes K a := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  constructor
  · intro h i hi
    rw [mem_axes] at hi ⊢
    have := congrArg (fun n => n.testBit i.val) h
    simp only [Nat.testBit_land, hi, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    by_cases hj : j < K.val
    · have := @h ⟨j, hj⟩
      simp only [mem_axes] at this
      cases hbj : b.val.testBit j <;> simp_all
    · rw [testBit_eq_false_of_lt hb (by omega)]
      simp

theorem and_eq_right_iff {K : Usize} {a b : U32} (hb : b.val < 2 ^ K.val) :
    a &&& b = b ↔ axes K b ⊆ axes K a := by
  rw [← and_eq_self_iff hb, UScalar.eq_equiv, UScalar.eq_equiv, UScalar.val_and,
    UScalar.val_and, Nat.land_comm]

/-- A mask below `2 ^ K` has as many axes as set bits. -/
theorem card_axes {K : Usize} {a : U32} (ha : a.val < 2 ^ K.val) :
    (axes K a).card = ones a.val := by
  classical
  have hmap : (axes K a).map Fin.valEmbedding = bitsOf a.val := by
    ext j
    simp only [Finset.mem_map, mem_axes, Fin.valEmbedding_apply, mem_bitsOf]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨⟨j, lt_two_pow_iff_testBit.mp ha j hj⟩, hj, rfl⟩
  unfold ones
  rw [← hmap, Finset.card_map]

end cubical

/-- info: 'cubical.radixProd_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixProd_zero

/-- info: 'cubical.radixProd_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixProd_succ

/-- info: 'cubical.radixProd_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixProd_pos

/-- info: 'cubical.radixProd_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixProd_mono

/-- info: 'cubical.radix_le_radixProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radix_le_radixProd

/-- info: 'cubical.radixSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_zero

/-- info: 'cubical.radixSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_succ

/-- info: 'cubical.radixSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_congr

/-- info: 'cubical.radixSum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_lt

/-- info: 'cubical.radixSum_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_inj

/-- info: 'cubical.radixSum_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_le_of_le

/-- info: 'cubical.radixSum_lt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_lt_of_le

/-- info: 'cubical.radixSum_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_digits

/-- info: 'cubical.vert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.vert_apply

/-- info: 'cubical.extN_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.extN_val

/-- info: 'cubical.size_eq_radixProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.size_eq_radixProd

/-- info: 'cubical.stride_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.stride_eq

/-- info: 'cubical.pos_eq_radixSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_eq_radixSum

/-- info: 'cubical.pos_vert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_vert

/-- info: 'cubical.inBox_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_iff

/-- info: 'cubical.inBox_vert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_vert_iff

/-- info: 'cubical.pos_lt_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_lt_size

/-- info: 'cubical.pos_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_injOn

/-- info: 'cubical.pos_le_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_le_pos

/-- info: 'cubical.pos_lt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_lt_pos

/-- info: 'cubical.digitsOf_inBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.digitsOf_inBox

/-- info: 'cubical.pos_digitsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_digitsOf

/-- info: 'cubical.pos_digitsOf_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_digitsOf_of_lt

/-- info: 'cubical.digitsOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.digitsOf_pos

/-- info: 'cubical.down_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.down_le

/-- info: 'cubical.down_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.down_ne

/-- info: 'cubical.pos_down_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_down_lt

/-- info: 'cubical.inBox_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_down

/-- info: 'cubical.le_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.le_up

/-- info: 'cubical.inBox_of_inBox_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_of_inBox_up

/-- info: 'cubical.mem_bitsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.mem_bitsOf

/-- info: 'cubical.ones_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.ones_zero

/-- info: 'cubical.ones_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.ones_pos

/-- info: 'cubical.testBit_eq_false_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.testBit_eq_false_of_lt

/-- info: 'cubical.lt_two_pow_iff_testBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.lt_two_pow_iff_testBit

/-- info: 'cubical.ones_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.ones_le

/-- info: 'cubical.testBit_and_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.testBit_and_pred

/-- info: 'cubical.ones_and_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.ones_and_pred

/-- info: 'cubical.mem_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.mem_axes

/-- info: 'cubical.axes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_zero

/-- info: 'cubical.axes_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_and

/-- info: 'cubical.axes_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_or

/-- info: 'cubical.mem_axes_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.mem_axes_xor

/-- info: 'cubical.axes_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_single

/-- info: 'cubical.axes_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_pair

/-- info: 'cubical.axes_xor_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_xor_single

/-- info: 'cubical.axes_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_injOn

/-- info: 'cubical.axes_surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_surj

/-- info: 'cubical.axes_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_bijOn

/-- info: 'cubical.existsUnique_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.existsUnique_axes

/-- info: 'cubical.and_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.and_eq_self_iff

/-- info: 'cubical.and_eq_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.and_eq_right_iff

/-- info: 'cubical.card_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.card_axes
