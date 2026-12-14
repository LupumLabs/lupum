import Minerva.Process.Cubes.StartCount
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Vector systems: the count recursions at the target and at the source are transposes

For any finite type of threads: `I2_of_J2`, the count recursion at the source (`J2`) at every
shift gives the count recursion at the target (`I2`); `J2_of_I2`, the converse.

Fix a target `T` and index two integer matrices by the box of vectors below `T`. `N s u` counts the
classes from `s` to `u` (one on the diagonal, zero unless `s ≤ u`); `C s u` is one on the diagonal
plus `(-1) ^ |A|` when `u = s + 1_A` for a nonempty `A` with a legal cube at `s`.

* At an illegal `s` both rows are unit rows (no run leaves `s`).
* At a legal `s ≤ u`, the entry `(s, u)` of `C * N` is the difference of the two sides of `J2`
  seen from `s` at `u - s` (`CN_row`), and the entry `(s, u)` of `N * C` is the difference of the
  two sides of `I2` seen from `s` at `u - s` (`NC_row`).
* Off `s ≤ u` both entries vanish.

So `J2` at every shift says `C * N = 1` on every box (`CN_one_iff`), `I2` at every shift says
`N * C = 1` on every box (`NC_one_iff`), and a one-sided inverse of a square matrix is two-sided.
The entry `(0, T)` gives the recursion at `T`.

Moebius inversion in a finite category: Leinster, The Euler characteristic of a category,
Documenta Mathematica 13 (2008), Definition 1.1 and the paragraph after it, p. 24 (either inverse
identity gives the other); existence, Corollary 1.5, p. 26. -/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ]

/-! ## Classes at the origin -/

omit [DecidableEq Θ] in
theorem legal_shift_zero {S : VSys Θ} {x : Θ → ℕ} : (S.shift x).legal 0 ↔ S.legal x := by
  show S.legal (x + 0) ↔ S.legal x
  rw [add_zero]

theorem eq_nil_of_vec_eq_zero {r : List Θ} (h : vec r = 0) : r = [] := by
  cases r with
  | nil => rfl
  | cons a r =>
    have := congrFun h a
    simp [vec] at this

/-- With an illegal origin there is no run, not even the empty one. -/
theorem classes_eq_zero {S : VSys Θ} (h : ¬ S.legal 0) (t : Θ → ℕ) : classes S t = 0 := by
  haveI : IsEmpty (RunsTo S t) := ⟨fun r => h (by
    have := r.2.1 [] ((List.mem_inits _ _).mpr List.nil_prefix)
    rwa [vec_nil] at this)⟩
  haveI : IsEmpty (Class S t) := ⟨fun c => by
    induction c using Quot.ind with
    | mk a => exact isEmptyElim a⟩
  exact Nat.card_of_isEmpty

/-- With a legal origin the empty run is the only run to `0`. -/
theorem classes_zero {S : VSys Θ} (h : S.legal 0) : classes S 0 = 1 := by
  have hr : IsRun S [] := fun u hu => by
    have : u = [] := by simpa using hu
    subst this
    rw [vec_nil]
    exact h
  have hsub : ∀ a b : RunsTo S 0, a = b := fun a b =>
    Subtype.ext ((eq_nil_of_vec_eq_zero a.2.2).trans (eq_nil_of_vec_eq_zero b.2.2).symm)
  haveI : Subsingleton (Class S 0) := ⟨fun x y => by
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => rw [hsub a b]⟩
  haveI : Nonempty (Class S 0) := ⟨Quot.mk _ ⟨[], hr, vec_nil⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem classes_shift_eq_zero {S : VSys Θ} {s : Θ → ℕ} (h : ¬ S.legal s) (t : Θ → ℕ) :
    classes (S.shift s) t = 0 :=
  classes_eq_zero (fun h' => h (legal_shift_zero.mp h')) t

theorem classes_shift_zero {S : VSys Θ} {s : Θ → ℕ} (h : S.legal s) :
    classes (S.shift s) 0 = 1 :=
  classes_zero (legal_shift_zero.mpr h)

/-! ## Vectors -/

theorem up_empty (x : Θ → ℕ) : up x ∅ = x := by
  funext i
  simp [up]

theorem le_up (x : Θ → ℕ) (A : Finset Θ) : x ≤ up x A := fun i => by
  simp only [up]
  split_ifs <;> omega

theorem down_le (t : Θ → ℕ) (A : Finset Θ) : down t A ≤ t := fun i => by
  simp only [down]
  split_ifs <;> omega

theorem add_up_zero (x : Θ → ℕ) (A : Finset Θ) : x + up 0 A = up x A := by
  rw [← up_add, add_zero]

omit [DecidableEq Θ] in
theorem sub_self_vec (x : Θ → ℕ) : x - x = 0 :=
  funext fun i => Nat.sub_self (x i)

theorem up_le_iff {s u : Θ → ℕ} {A : Finset Θ} (hsu : s ≤ u) :
    up s A ≤ u ↔ ∀ i ∈ A, s i < u i := by
  constructor
  · intro h i hi
    have : up s A i ≤ u i := h i
    simp only [up, if_pos hi] at this
    omega
  · intro h i
    simp only [up]
    split_ifs with hi
    · exact h i hi
    · exact hsu i

theorem sub_up (s u : Θ → ℕ) (A : Finset Θ) : u - up s A = down (u - s) A := by
  funext i
  simp only [up, down, Pi.sub_apply]
  split_ifs <;> omega

theorem down_sub (s u : Θ → ℕ) (A : Finset Θ) : down u A - s = down (u - s) A := by
  funext i
  simp only [down, Pi.sub_apply]
  split_ifs <;> omega

theorem add_down_sub {s u : Θ → ℕ} {B : Finset Θ} (hsu : s ≤ u) (h : ∀ i ∈ B, s i < u i) :
    s + down (u - s) B = down u B := by
  funext i
  simp only [down, Pi.add_apply, Pi.sub_apply]
  split_ifs with hi
  · have := h i hi
    omega
  · have : s i ≤ u i := hsu i
    omega

theorem down_up_sub {w : Θ → ℕ} {A B : Finset Θ} (hB : B ⊆ A) :
    down (up w A) B = up w (A \ B) := by
  funext i
  simp only [up, down, Finset.mem_sdiff]
  by_cases hiB : i ∈ B
  · simp [hB hiB, hiB]
  · by_cases hiA : i ∈ A <;> simp [hiA, hiB]

theorem up_down_sub {u : Θ → ℕ} {A D : Finset Θ} (hpos : ∀ i ∈ A, 0 < u i) (hD : D ⊆ A) :
    up (down u A) D = down u (A \ D) := by
  funext i
  simp only [up, down, Finset.mem_sdiff]
  by_cases hiD : i ∈ D
  · have hiA := hD hiD
    have := hpos i hiA
    simp only [hiA, hiD, if_true, not_true_eq_false, and_false, if_false]
    omega
  · by_cases hiA : i ∈ A <;> simp [hiA, hiD]

/-! ## Cubes seen from a vector -/

/-- `u` is the top of the legal cube at `s` in the nonempty directions `A`. -/
def CubeAt (S : VSys Θ) (s u : Θ → ℕ) (A : Finset Θ) : Prop :=
  A.Nonempty ∧ up s A = u ∧ ∀ B, B ⊆ A → S.legal (up s B)

/-- The cube at `w` up to `u` is the cube below `u` down to `w`. -/
theorem cubeAt_iff {S : VSys Θ} {w u : Θ → ℕ} {A : Finset Θ} :
    CubeAt S w u A ↔ (A.Nonempty ∧ Cube S u A) ∧ down u A = w := by
  constructor
  · rintro ⟨hne, rfl, hP⟩
    refine ⟨⟨hne, fun i hi => ?_, fun B hB => ?_⟩, ?_⟩
    · simp [up, hi]
    · rw [down_up_sub hB]
      exact hP _ Finset.sdiff_subset
    · rw [down_up_sub (Finset.Subset.refl A), Finset.sdiff_self, up_empty]
  · rintro ⟨⟨hne, hpos, hleg⟩, rfl⟩
    refine ⟨hne, ?_, fun B hB => ?_⟩
    · rw [up_down_sub hpos (Finset.Subset.refl A), Finset.sdiff_self, down_empty]
    · rw [up_down_sub hpos hB]
      exact hleg _ Finset.sdiff_subset

theorem shift_legal_up {S : VSys Θ} {s : Θ → ℕ} {B : Finset Θ} :
    (S.shift s).legal (up 0 B) ↔ S.legal (up s B) := by
  show S.legal (s + up 0 B) ↔ _
  rw [add_up_zero]

/-- A legal cube below `u - s` seen from `s` is a legal cube below `u` above `s`. -/
theorem cube_shift_iff {S : VSys Θ} {s u : Θ → ℕ} {A : Finset Θ} (hsu : s ≤ u) :
    Cube (S.shift s) (u - s) A ↔ Cube S u A ∧ s ≤ down u A := by
  constructor
  · rintro ⟨hpos, hleg⟩
    have hlt : ∀ i ∈ A, s i < u i := fun i hi => by
      have := hpos i hi
      simp only [Pi.sub_apply] at this
      omega
    refine ⟨⟨fun i hi => by have := hlt i hi; omega, fun B hB => ?_⟩, fun i => ?_⟩
    · rw [← add_down_sub hsu fun i hi => hlt i (hB hi)]
      exact hleg B hB
    · simp only [down]
      split_ifs with hi
      · have := hlt i hi
        omega
      · exact hsu i
  · rintro ⟨⟨hpos, hleg⟩, hle⟩
    have hlt : ∀ i ∈ A, s i < u i := fun i hi => by
      have h1 : s i ≤ down u A i := hle i
      have h2 := hpos i hi
      simp only [down, if_pos hi] at h1
      omega
    refine ⟨fun i hi => by simp only [Pi.sub_apply]; have := hlt i hi; omega, fun B hB => ?_⟩
    show S.legal (s + down (u - s) B)
    rw [add_down_sub hsu fun i hi => hlt i (hB hi)]
    exact hleg B hB

/-! ## The class matrix -/

open Classical in
/-- Classes from `s` to `u`, with one on the diagonal. -/
noncomputable def nm (S : VSys Θ) (s u : Θ → ℕ) : ℤ :=
  if s = u then 1 else if s ≤ u then (classes (S.shift s) (u - s) : ℤ) else 0

theorem nm_eq {S : VSys Θ} {s u : Θ → ℕ} (hs : S.legal s) (hsu : s ≤ u) :
    nm S s u = classes (S.shift s) (u - s) := by
  unfold nm
  split_ifs with h
  · subst h
    rw [sub_self_vec, classes_shift_zero hs, Nat.cast_one]
  · rfl

theorem nm_of_not_le {S : VSys Θ} {s u : Θ → ℕ} (h : ¬ s ≤ u) : nm S s u = 0 := by
  unfold nm
  rw [if_neg (fun e => h (le_of_eq e)), if_neg h]

open Classical in
theorem nm_of_illegal {S : VSys Θ} {s u : Θ → ℕ} (h : ¬ S.legal s) :
    nm S s u = if s = u then 1 else 0 := by
  unfold nm
  split_ifs <;> simp [classes_shift_eq_zero h]

/-! ## The two right sides -/

section Matrices

variable [Fintype Θ]

open Classical in
/-- The right side of `J2`. -/
noncomputable def j2Sum (S : VSys Θ) (t : Θ → ℕ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A =>
      A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < t i,
    (-1) ^ (A.card + 1) * (classes (S.shift (up 0 A)) (down t A) : ℤ)

open Classical in
/-- The right side of `I2`. -/
noncomputable def i2Sum (S : VSys Θ) (t : Θ → ℕ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S t A,
    (-1) ^ (A.card + 1) * (classes S (down t A) : ℤ)

open Classical in
theorem j2Sum_zero (S : VSys Θ) : j2Sum S 0 = 0 := by
  unfold j2Sum
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨⟨i, hi⟩, -, h⟩ := (Finset.mem_filter.mp hA).2
  exact absurd (h i hi) (lt_irrefl 0)

open Classical in
theorem i2Sum_zero (S : VSys Θ) : i2Sum S 0 = 0 := by
  unfold i2Sum
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨⟨i, hi⟩, h, -⟩ := (Finset.mem_filter.mp hA).2
  exact absurd (h i hi) (lt_irrefl 0)

open Classical in
theorem j2Sum_eq_zero {S : VSys Θ} (h : ¬ S.legal 0) (t : Θ → ℕ) : j2Sum S t = 0 := by
  unfold j2Sum
  refine Finset.sum_eq_zero fun A hA => ?_
  have := (Finset.mem_filter.mp hA).2.2.1 ∅ (Finset.empty_subset A)
  rw [up_empty] at this
  exact absurd this h

open Classical in
theorem i2Sum_eq_zero {S : VSys Θ} (h : ¬ S.legal 0) (t : Θ → ℕ) : i2Sum S t = 0 := by
  unfold i2Sum
  exact Finset.sum_eq_zero fun A _ => by rw [classes_eq_zero h, Nat.cast_zero, mul_zero]

/-! ## The box and the two matrices -/

/-- The vectors below `T`. -/
def boxBelow (T : Θ → ℕ) : Finset (Θ → ℕ) := Fintype.piFinset fun i => Finset.range (T i + 1)

theorem mem_boxBelow {T x : Θ → ℕ} : x ∈ boxBelow T ↔ x ≤ T := by
  simp only [boxBelow, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
  exact Iff.rfl

variable (S : VSys Θ)

open Classical in
/-- One on the diagonal, plus the signed legal cubes from `s` to `u`. -/
noncomputable def cm (s u : Θ → ℕ) : ℤ :=
  (if s = u then 1 else 0) +
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (CubeAt S s u), (-1) ^ A.card

/-- The class matrix on the box below `T`. -/
noncomputable def matN (T : Θ → ℕ) : Matrix (boxBelow T) (boxBelow T) ℤ :=
  Matrix.of fun s u => nm S s u

/-- The cube matrix on the box below `T`. -/
noncomputable def matC (T : Θ → ℕ) : Matrix (boxBelow T) (boxBelow T) ℤ :=
  Matrix.of fun s u => cm S s u

/-! ## Entries of the two products -/

open Classical in
/-- Row `s` of `C * N`: the cubes at `s`. -/
theorem CN_apply (T : Θ → ℕ) (s u : boxBelow T) :
    (matC S T * matN S T) s u = nm S s u +
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
          (fun A => A.Nonempty ∧ ∀ B, B ⊆ A → S.legal (up s B)),
        (if up (s : Θ → ℕ) A ∈ boxBelow T then (-1) ^ A.card * nm S (up s A) u else 0) := by
  rw [Matrix.mul_apply]
  simp only [matC, matN, Matrix.of_apply, cm, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul]
  congr 1
  · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _), if_pos rfl]
    intro w _ hw
    exact if_neg fun e : (s : Θ → ℕ) = w => hw (Subtype.ext e).symm
  · rw [Finset.sum_coe_sort (boxBelow T) (fun w => (∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
      (CubeAt S s w), (-1 : ℤ) ^ A.card) * nm S w u)]
    simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hQ : A.Nonempty ∧ ∀ B, B ⊆ A → S.legal (up s B)
    · rw [if_pos hQ]
      split_ifs with hm
      · have hc : CubeAt S s (up s A) A := ⟨hQ.1, rfl, hQ.2⟩
        rw [Finset.sum_eq_single_of_mem (up s A) hm, if_pos hc]
        intro w _ hw
        exact if_neg fun h : CubeAt S s w A => hw h.2.1.symm
      · refine Finset.sum_eq_zero fun w hw => ?_
        exact if_neg fun h : CubeAt S s w A => hm (h.2.1 ▸ hw)
    · rw [if_neg hQ]
      refine Finset.sum_eq_zero fun w _ => ?_
      exact if_neg fun h : CubeAt S s w A => hQ ⟨h.1, h.2.2⟩

open Classical in
/-- Column `u` of `N * C`: the cubes below `u`. -/
theorem NC_apply (T : Θ → ℕ) (s u : boxBelow T) :
    (matN S T * matC S T) s u = nm S s u +
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S u A),
        nm S s (down u A) * (-1) ^ A.card := by
  rw [Matrix.mul_apply]
  simp only [matC, matN, Matrix.of_apply, cm, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero]
  congr 1
  · rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _), if_pos rfl]
    intro w _ hw
    exact if_neg fun e : (w : Θ → ℕ) = u => hw (Subtype.ext e)
  · rw [Finset.sum_coe_sort (boxBelow T) (fun w => nm S s w * ∑ A ∈ (Finset.univ :
      Finset (Finset Θ)).filter (CubeAt S w u), (-1 : ℤ) ^ A.card)]
    simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hQ : A.Nonempty ∧ Cube S u A
    · rw [if_pos hQ]
      have hm : down (u : Θ → ℕ) A ∈ boxBelow T :=
        mem_boxBelow.mpr ((down_le _ A).trans (mem_boxBelow.mp u.2))
      have hc : CubeAt S (down u A) u A := cubeAt_iff.mpr ⟨hQ, rfl⟩
      rw [Finset.sum_eq_single_of_mem (down u A) hm, if_pos hc]
      intro w _ hw
      exact if_neg fun h : CubeAt S w u A => hw (cubeAt_iff.mp h).2.symm
    · rw [if_neg hQ]
      refine Finset.sum_eq_zero fun w _ => ?_
      exact if_neg fun h : CubeAt S w u A => hQ (cubeAt_iff.mp h).1

open Classical in
theorem CN_illegal (T : Θ → ℕ) (s u : boxBelow T) (hs : ¬ S.legal s) :
    (matC S T * matN S T) s u = (1 : Matrix (boxBelow T) (boxBelow T) ℤ) s u := by
  rw [CN_apply, nm_of_illegal hs, Finset.sum_eq_zero, add_zero, Matrix.one_apply]
  · by_cases h : s = u
    · rw [if_pos (congrArg Subtype.val h), if_pos h]
    · rw [if_neg fun e : (s : Θ → ℕ) = u => h (Subtype.ext e), if_neg h]
  · intro A hA
    have := (Finset.mem_filter.mp hA).2.2 ∅ (Finset.empty_subset _)
    rw [up_empty] at this
    exact absurd this hs

open Classical in
theorem NC_illegal (T : Θ → ℕ) (s u : boxBelow T) (hs : ¬ S.legal s) :
    (matN S T * matC S T) s u = (1 : Matrix (boxBelow T) (boxBelow T) ℤ) s u := by
  rw [NC_apply, nm_of_illegal hs, Finset.sum_eq_zero, add_zero, Matrix.one_apply]
  · by_cases h : s = u
    · rw [if_pos (congrArg Subtype.val h), if_pos h]
    · rw [if_neg fun e : (s : Θ → ℕ) = u => h (Subtype.ext e), if_neg h]
  · intro A hA
    have hc := (Finset.mem_filter.mp hA).2.2
    have hne : (s : Θ → ℕ) ≠ down u A := fun e => hs (e ▸ hc.2 A (Finset.Subset.refl A))
    rw [nm_of_illegal hs, if_neg hne, zero_mul]

open Classical in
theorem CN_not_le (T : Θ → ℕ) (s u : boxBelow T) (h : ¬ (s : Θ → ℕ) ≤ u) :
    (matC S T * matN S T) s u = 0 := by
  rw [CN_apply, nm_of_not_le h, zero_add]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hn : ¬ up (s : Θ → ℕ) A ≤ u := fun h' => h ((le_up _ A).trans h')
  split_ifs
  · rw [nm_of_not_le hn, mul_zero]
  · rfl

open Classical in
theorem NC_not_le (T : Θ → ℕ) (s u : boxBelow T) (h : ¬ (s : Θ → ℕ) ≤ u) :
    (matN S T * matC S T) s u = 0 := by
  rw [NC_apply, nm_of_not_le h, zero_add]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hn : ¬ (s : Θ → ℕ) ≤ down u A := fun h' => h (h'.trans (down_le _ A))
  rw [nm_of_not_le hn, zero_mul]

open Classical in
/-- At a legal `s ≤ u`, the entry of `C * N` is the difference of the two sides of `J2` seen from
`s` at `u - s`. -/
theorem CN_row (T : Θ → ℕ) (s u : boxBelow T) (hs : S.legal s) (hsu : (s : Θ → ℕ) ≤ u) :
    (matC S T * matN S T) s u =
      (classes (S.shift s) (u - s) : ℤ) - j2Sum (S.shift s) (u - s) := by
  rw [CN_apply, nm_eq hs hsu, sub_eq_add_neg]
  congr 1
  unfold j2Sum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hst : StartCube (S.shift s) A ↔ ∀ B, B ⊆ A → S.legal (up s B) :=
    forall_congr' fun B => imp_congr_right fun _ => shift_legal_up
  have hpos : (∀ i ∈ A, 0 < ((u : Θ → ℕ) - s) i) ↔ ∀ i ∈ A, (s : Θ → ℕ) i < (u : Θ → ℕ) i := by
    simp only [Pi.sub_apply]
    constructor <;> intro h i hi <;> have := h i hi <;> omega
  by_cases hQ : A.Nonempty ∧ ∀ B, B ⊆ A → S.legal (up s B)
  · rw [if_pos hQ]
    by_cases hlt : ∀ i ∈ A, (s : Θ → ℕ) i < (u : Θ → ℕ) i
    · have hle : up (s : Θ → ℕ) A ≤ u := (up_le_iff hsu).mpr hlt
      have hm : up (s : Θ → ℕ) A ∈ boxBelow T := mem_boxBelow.mpr (hle.trans (mem_boxBelow.mp u.2))
      have hJ : A.Nonempty ∧ StartCube (S.shift s) A ∧ ∀ i ∈ A, 0 < ((u : Θ → ℕ) - s) i :=
        ⟨hQ.1, hst.mpr hQ.2, hpos.mpr hlt⟩
      rw [if_pos hm, if_pos hJ, nm_eq (hQ.2 A (Finset.Subset.refl A)) hle, shift_shift,
        add_up_zero, sub_up]
      ring
    · have hJ : ¬ (A.Nonempty ∧ StartCube (S.shift s) A ∧ ∀ i ∈ A, 0 < ((u : Θ → ℕ) - s) i) :=
        fun h => hlt (hpos.mp h.2.2)
      have hn : ¬ up (s : Θ → ℕ) A ≤ u := fun h => hlt ((up_le_iff hsu).mp h)
      rw [if_neg hJ, nm_of_not_le hn, mul_zero, neg_zero]
      split_ifs <;> rfl
  · have hJ : ¬ (A.Nonempty ∧ StartCube (S.shift s) A ∧ ∀ i ∈ A, 0 < ((u : Θ → ℕ) - s) i) :=
      fun h => hQ ⟨h.1, hst.mp h.2.1⟩
    rw [if_neg hQ, if_neg hJ, neg_zero]

open Classical in
/-- At a legal `s ≤ u`, the entry of `N * C` is the difference of the two sides of `I2` seen from
`s` at `u - s`. -/
theorem NC_row (T : Θ → ℕ) (s u : boxBelow T) (hs : S.legal s) (hsu : (s : Θ → ℕ) ≤ u) :
    (matN S T * matC S T) s u =
      (classes (S.shift s) (u - s) : ℤ) - i2Sum (S.shift s) (u - s) := by
  rw [NC_apply, nm_eq hs hsu, sub_eq_add_neg]
  congr 1
  unfold i2Sum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : A.Nonempty
  · by_cases hc : Cube S u A
    · have hL : A.Nonempty ∧ Cube S u A := ⟨hA, hc⟩
      by_cases hle : (s : Θ → ℕ) ≤ down u A
      · have hR : A.Nonempty ∧ Cube (S.shift s) ((u : Θ → ℕ) - s) A :=
          ⟨hA, (cube_shift_iff hsu).mpr ⟨hc, hle⟩⟩
        rw [if_pos hL, if_pos hR, nm_eq hs hle, down_sub]
        ring
      · have hR : ¬ (A.Nonempty ∧ Cube (S.shift s) ((u : Θ → ℕ) - s) A) :=
          fun h => hle ((cube_shift_iff hsu).mp h.2).2
        rw [if_pos hL, if_neg hR, nm_of_not_le hle, zero_mul, neg_zero]
    · have hL : ¬ (A.Nonempty ∧ Cube S u A) := fun h => hc h.2
      have hR : ¬ (A.Nonempty ∧ Cube (S.shift s) ((u : Θ → ℕ) - s) A) :=
        fun h => hc ((cube_shift_iff hsu).mp h.2).1
      rw [if_neg hL, if_neg hR, neg_zero]
  · have hL : ¬ (A.Nonempty ∧ Cube S u A) := fun h => hA h.1
    have hR : ¬ (A.Nonempty ∧ Cube (S.shift s) ((u : Θ → ℕ) - s) A) := fun h => hA h.1
    rw [if_neg hL, if_neg hR, neg_zero]

/-! ## The recursions as matrix identities -/

/-- `J2` at every shift says `C * N = 1` on every box. -/
theorem CN_one_iff : (∀ x, J2 (S.shift x)) ↔ ∀ T, matC S T * matN S T = 1 := by
  constructor
  · intro h T
    ext s u
    by_cases hs : S.legal s
    · by_cases hsu : (s : Θ → ℕ) ≤ u
      · rw [CN_row S T s u hs hsu]
        by_cases he : s = u
        · subst he
          rw [Matrix.one_apply_eq, sub_self_vec, classes_shift_zero hs, j2Sum_zero]
          simp
        · have hne : (u : Θ → ℕ) - (s : Θ → ℕ) ≠ fun _ => 0 := fun e => he (Subtype.ext (funext fun i => by
            have h1 := congrFun e i
            have h2 : (s : Θ → ℕ) i ≤ (u : Θ → ℕ) i := hsu i
            simp only [Pi.sub_apply] at h1
            omega))
          have hJ : (classes (S.shift s) (u - s) : ℤ) = j2Sum (S.shift s) (u - s) := h s _ hne
          rw [hJ, sub_self, Matrix.one_apply_ne he]
      · rw [CN_not_le S T s u hsu,
          Matrix.one_apply_ne fun e => hsu (le_of_eq (congrArg Subtype.val e))]
    · exact CN_illegal S T s u hs
  · intro h x t ht
    show (classes (S.shift x) t : ℤ) = j2Sum (S.shift x) t
    by_cases hx : S.legal x
    · have hle : x ≤ x + t := fun i => Nat.le_add_right _ _
      have e : x + t - x = t := funext fun i => Nat.add_sub_cancel_left (x i) (t i)
      have := CN_row S (x + t) ⟨x, mem_boxBelow.mpr hle⟩ ⟨x + t, mem_boxBelow.mpr le_rfl⟩ hx hle
      rw [h, Matrix.one_apply_ne] at this
      · simp only [e] at this
        linarith
      · intro e'
        apply ht
        funext i
        have := congrFun (congrArg Subtype.val e') i
        simp only [Pi.add_apply] at this
        show t i = 0
        omega
    · rw [classes_shift_eq_zero hx, j2Sum_eq_zero (fun h' => hx (legal_shift_zero.mp h'))]
      simp

/-- `I2` at every shift says `N * C = 1` on every box. -/
theorem NC_one_iff : (∀ x, I2 (S.shift x)) ↔ ∀ T, matN S T * matC S T = 1 := by
  constructor
  · intro h T
    ext s u
    by_cases hs : S.legal s
    · by_cases hsu : (s : Θ → ℕ) ≤ u
      · rw [NC_row S T s u hs hsu]
        by_cases he : s = u
        · subst he
          rw [Matrix.one_apply_eq, sub_self_vec, classes_shift_zero hs, i2Sum_zero]
          simp
        · have hne : (u : Θ → ℕ) - (s : Θ → ℕ) ≠ fun _ => 0 := fun e => he (Subtype.ext (funext fun i => by
            have h1 := congrFun e i
            have h2 : (s : Θ → ℕ) i ≤ (u : Θ → ℕ) i := hsu i
            simp only [Pi.sub_apply] at h1
            omega))
          have hI : (classes (S.shift s) (u - s) : ℤ) = i2Sum (S.shift s) (u - s) := h s _ hne
          rw [hI, sub_self, Matrix.one_apply_ne he]
      · rw [NC_not_le S T s u hsu,
          Matrix.one_apply_ne fun e => hsu (le_of_eq (congrArg Subtype.val e))]
    · exact NC_illegal S T s u hs
  · intro h x t ht
    show (classes (S.shift x) t : ℤ) = i2Sum (S.shift x) t
    by_cases hx : S.legal x
    · have hle : x ≤ x + t := fun i => Nat.le_add_right _ _
      have e : x + t - x = t := funext fun i => Nat.add_sub_cancel_left (x i) (t i)
      have := NC_row S (x + t) ⟨x, mem_boxBelow.mpr hle⟩ ⟨x + t, mem_boxBelow.mpr le_rfl⟩ hx hle
      rw [h, Matrix.one_apply_ne] at this
      · simp only [e] at this
        linarith
      · intro e'
        apply ht
        funext i
        have := congrFun (congrArg Subtype.val e') i
        simp only [Pi.add_apply] at this
        show t i = 0
        omega
    · rw [classes_shift_eq_zero hx, i2Sum_eq_zero (fun h' => hx (legal_shift_zero.mp h'))]
      simp

end Matrices

/-! ## The two statements -/

variable (S : VSys Θ)

/-- The source recursion at every shift gives the target recursion. -/
theorem I2_of_J2 [Fintype Θ] (h : ∀ x, J2 (S.shift x)) : I2 S := by
  have hNC : ∀ T, matN S T * matC S T = 1 := fun T => mul_eq_one_comm.mp ((CN_one_iff S).mp h T)
  have := (NC_one_iff S).mpr hNC 0
  rwa [shift_zero_self] at this

/-- The target recursion at every shift gives the source recursion. -/
theorem J2_of_I2 [Fintype Θ] (h : ∀ x, I2 (S.shift x)) : J2 S := by
  have hCN : ∀ T, matC S T * matN S T = 1 := fun T => mul_eq_one_comm.mp ((NC_one_iff S).mp h T)
  have := (CN_one_iff S).mpr hCN 0
  rwa [shift_zero_self] at this

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.legal_shift_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_shift_zero

/-- info: 'Minerva.Process.Cubes.eq_nil_of_vec_eq_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eq_nil_of_vec_eq_zero

/-- info: 'Minerva.Process.Cubes.classes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_eq_zero

/-- info: 'Minerva.Process.Cubes.classes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_zero

/-- info: 'Minerva.Process.Cubes.classes_shift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_shift_eq_zero

/-- info: 'Minerva.Process.Cubes.classes_shift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_shift_zero

/-- info: 'Minerva.Process.Cubes.up_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_empty

/-- info: 'Minerva.Process.Cubes.le_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.le_up

/-- info: 'Minerva.Process.Cubes.down_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_le

/-- info: 'Minerva.Process.Cubes.add_up_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.add_up_zero

/-- info: 'Minerva.Process.Cubes.sub_self_vec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sub_self_vec

/-- info: 'Minerva.Process.Cubes.up_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_le_iff

/-- info: 'Minerva.Process.Cubes.sub_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sub_up

/-- info: 'Minerva.Process.Cubes.down_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_sub

/-- info: 'Minerva.Process.Cubes.add_down_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.add_down_sub

/-- info: 'Minerva.Process.Cubes.down_up_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_up_sub

/-- info: 'Minerva.Process.Cubes.up_down_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_down_sub

/-- info: 'Minerva.Process.Cubes.cubeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cubeAt_iff

/-- info: 'Minerva.Process.Cubes.shift_legal_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_legal_up

/-- info: 'Minerva.Process.Cubes.cube_shift_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cube_shift_iff

/-- info: 'Minerva.Process.Cubes.nm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.nm_eq

/-- info: 'Minerva.Process.Cubes.nm_of_not_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.nm_of_not_le

/-- info: 'Minerva.Process.Cubes.nm_of_illegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.nm_of_illegal

/-- info: 'Minerva.Process.Cubes.j2Sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.j2Sum_zero

/-- info: 'Minerva.Process.Cubes.i2Sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.i2Sum_zero

/-- info: 'Minerva.Process.Cubes.j2Sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.j2Sum_eq_zero

/-- info: 'Minerva.Process.Cubes.i2Sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.i2Sum_eq_zero

/-- info: 'Minerva.Process.Cubes.mem_boxBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.mem_boxBelow

/-- info: 'Minerva.Process.Cubes.CN_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.CN_apply

/-- info: 'Minerva.Process.Cubes.NC_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.NC_apply

/-- info: 'Minerva.Process.Cubes.CN_illegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.CN_illegal

/-- info: 'Minerva.Process.Cubes.NC_illegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.NC_illegal

/-- info: 'Minerva.Process.Cubes.CN_not_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.CN_not_le

/-- info: 'Minerva.Process.Cubes.NC_not_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.NC_not_le

/-- info: 'Minerva.Process.Cubes.CN_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.CN_row

/-- info: 'Minerva.Process.Cubes.NC_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.NC_row

/-- info: 'Minerva.Process.Cubes.CN_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.CN_one_iff

/-- info: 'Minerva.Process.Cubes.NC_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.NC_one_iff

/-- info: 'Minerva.Process.Cubes.I2_of_J2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_J2

/-- info: 'Minerva.Process.Cubes.J2_of_I2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_I2
