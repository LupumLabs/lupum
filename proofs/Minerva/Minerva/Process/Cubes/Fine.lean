import Minerva.Process.Cubes.ChordalAll
import Mathlib.Data.Finite.Sigma

/-! # Vector systems: the count class by class at the target, from the source

`I2Local_of_J2Local`: for any finite type of threads, if a first step cancels at every shift and
the source form class by class (`J2Local`) holds at every shift, then the target form class by
class holds (`I2Local`): the cubes that end a class, counted with their fibers, have Euler
characteristic one. It holds although a last step need not cancel (with three threads under the
top-filling axiom right cancellation fails, by finite search, not proved here: fibers reach 4),
so the proof of `Count` does not apply. With the top-filling axiom (`CubeAxiom`) and chordal pair
graphs (`Chordal`): `J2Local_of_chordal` and `I2Local_of_chordal`, for any finite type of
threads; with three threads, `I2Local_of_cubeAxiom_three`.

Fine transposition. Fix a run `r` and its vector `T`. Index two integer matrices by the classes of
runs from the origin to the vectors of the box below `T` (`FineIdx`, each with a representative
run `fineRep`). With a first step cancelling at every shift, two words `β`, `β'` with `λ β` and
`λ β'` in one class are in one class seen from the end of `λ`; so the number of classes `β` with
`λ β = κ` is one if `λ` is a prefix class of `κ` (`Below`) and zero otherwise: the matrix `Z`
(`fineZ`). `C = 1 + fineD` is the signed matrix of legal cubes: `fineD λ κ` sums `(-1) ^ |A|`
over the nonempty legal cubes `A` at the end of `λ` with `λ A` in the class `κ`.

* `C Z = 1` (`fine_CZ`). In the entry `(λ, κ)` with `λ γ = κ`, the cube `A` contributes exactly when
  `γ` begins with `A` (`below_append_iff_beginsWith`, cancellation), and `J2Local` seen from the end
  of `λ` makes the sum vanish unless `γ` is empty.
* `Z C = 1` (a one-sided inverse of a square matrix is two-sided).
* Row of the empty run, column of `r`: every class lies above the empty one, and the classes `μ`
  with `μ A = r` for a legal cube `A` below `T` are counted by `fiber S r A` (`fine_count`). The
  entry is `1 - ∑ (-1) ^ (|A| + 1) fiber S r A = 0`, which is `I2Local` at `r`.

Chordal pair graphs: `J2Local_of_start_chordal` of `ChordalCount`, with cancellation and start
squares from `ChordalStep` at every shift. Three threads: every pair graph on three letters is
chordal (`chordal_of_card_le_three`).

The inversion over classes was pointed out by a literature report (16 November 2026); the matrix
form and the proof are here. Moebius inversion in a finite category: Leinster, The Euler
characteristic of a category, Documenta Mathematica 13 (2008), Definition 1.1 and the paragraph
after it, p. 24 (either inverse identity gives the other); existence, Corollary 1.5, p. 26. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-! ## Prefix classes -/

section Prefix

variable {S : VSys Θ}

/-- The prefix relation passes to a flip related prefix. -/
theorem below_flips_left {l l' q : List Θ} (hq : IsRun S q) (h : Flips S l l')
    (hb : Below S l q) : Below S l' q := by
  obtain ⟨v, hv⟩ := hb
  exact ⟨v, (flips_symm (flips_append_right h (flips_isRun hq (flips_symm hv)))).trans hv⟩

theorem below_of_below_append {l m q : List Θ} (h : Below S (l ++ m) q) : Below S l q := by
  obtain ⟨v, hv⟩ := h
  exact ⟨m ++ v, by rw [← List.append_assoc]; exact hv⟩

/-- With `l γ` in the class of `q`, the class of `q` has the prefix `l` followed by a legal start
cube `A` iff `γ` begins with `A` seen from the end of `l`. -/
theorem below_append_iff_beginsWith (cancel : ∀ x, LeftCancel (S.shift x)) {l γ q : List Θ}
    {A : Finset Θ} (hl : IsRun S l) (hq : IsRun S q) (hγ : Flips S (l ++ γ) q)
    (hc : StartCube (S.shift (vec l)) A) :
    Below S (l ++ A.toList) q ↔ BeginsWith (S.shift (vec l)) γ A := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : Flips S (l ++ (A.toList ++ v)) (l ++ γ) := by
      rw [← List.append_assoc]
      exact hv.trans (flips_symm hγ)
    have h2 := flips_cancel_prefix cancel l 0 (u := A.toList ++ v) (v := γ)
      (by rw [shift_zero_self]; exact h1)
    rw [zero_add] at h2
    exact ⟨A.toList, v, Finset.nodup_toList A, Finset.toList_toFinset A, flips_symm h2⟩
  · rintro ⟨m, y, hm, hmA, hf⟩
    have hγr : IsRun (S.shift (vec l)) γ := (isRun_append_iff.mp (flips_isRun hq (flips_symm hγ))).2
    have hmy : IsRun (S.shift (vec l)) (m ++ y) := flips_isRun hγr hf
    have hp : m.Perm A.toList := List.perm_of_nodup_nodup_toFinset_eq hm (Finset.nodup_toList A)
      (by rw [Finset.toList_toFinset, hmA])
    have h3 := startCube_perm_flips hc hp hm
      (fun x hx => by rw [← hmA]; exact List.mem_toFinset.mpr hx) hmy
    have h4 := flips_append_left hl (hf.trans h3)
    exact ⟨y, by rw [List.append_assoc]; exact (flips_symm h4).trans hγ⟩

/-- A legal cube below `t` is a legal start cube seen from its foot. -/
theorem startCube_down {t : Θ → ℕ} {A : Finset Θ} (hA : A.Nonempty) (hc : Cube S t A) :
    StartCube (S.shift (down t A)) A :=
  fun B hB => shift_legal_up.mpr
    ((cubeAt_iff.mpr ⟨⟨hA, hc⟩, rfl⟩ : CubeAt S (down t A) t A).2.2 B hB)

end Prefix

/-! ## The classes below a target -/

section Index

variable [Fintype Θ]

/-- The classes of runs from the origin to the vectors of the box below `T`. -/
abbrev FineIdx (S : VSys Θ) (T : Θ → ℕ) : Type _ := Σ u : boxBelow T, Class S (u : Θ → ℕ)

noncomputable instance fineIdx_fintype (S : VSys Θ) (T : Θ → ℕ) : Fintype (FineIdx S T) :=
  Fintype.ofFinite _

noncomputable instance fineIdx_decEq (S : VSys Θ) (T : Θ → ℕ) : DecidableEq (FineIdx S T) :=
  Classical.decEq _

variable {S : VSys Θ} {T : Θ → ℕ}

/-- A representative run of a class. -/
noncomputable def fineRep (x : FineIdx S T) : List Θ := (Quot.out x.2).1

theorem fineRep_isRun (x : FineIdx S T) : IsRun S (fineRep x) := (Quot.out x.2).2.1

theorem vec_fineRep (x : FineIdx S T) : vec (fineRep x) = (x.1 : Θ → ℕ) := (Quot.out x.2).2.2

theorem vec_fineRep_le (x : FineIdx S T) : vec (fineRep x) ≤ T := by
  rw [vec_fineRep]
  exact mem_boxBelow.mp x.1.2

theorem fine_eq_iff {x y : FineIdx S T} : x = y ↔ Flips S (fineRep x) (fineRep y) := by
  constructor
  · rintro rfl
    exact ReflTransGen.refl
  · intro h
    obtain ⟨⟨u, hu⟩, c⟩ := x
    obtain ⟨⟨w, hw⟩, d⟩ := y
    have e : u = w := (Quot.out c).2.2.symm.trans ((flips_vec h).trans (Quot.out d).2.2)
    subst e
    have e2 : c = d := by
      rw [← Quot.out_eq c, ← Quot.out_eq d]
      exact mk_eq_iff.mpr h
    subst e2
    rfl

theorem exists_fineRep {l : List Θ} (hl : IsRun S l) (hT : vec l ≤ T) :
    ∃ x : FineIdx S T, Flips S (fineRep x) l :=
  ⟨⟨⟨vec l, mem_boxBelow.mpr hT⟩, Quot.mk _ ⟨l, hl, rfl⟩⟩,
    mk_eq_iff.mp (Quot.out_eq (Quot.mk _ ⟨l, hl, rfl⟩ : Class S (vec l)))⟩

end Index

/-! ## The two matrices -/

section Matrices

variable [Fintype Θ] (S : VSys Θ) (T : Θ → ℕ)

open Classical in
/-- One if the first class is a prefix class of the second. -/
noncomputable def fineZ : Matrix (FineIdx S T) (FineIdx S T) ℤ :=
  Matrix.of fun x y => if Below S (fineRep x) (fineRep y) then 1 else 0

open Classical in
/-- The signed nonempty legal cubes leading from the first class to the second. -/
noncomputable def fineD : Matrix (FineIdx S T) (FineIdx S T) ℤ :=
  Matrix.of fun x y => ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter Finset.Nonempty,
    if StartCube (S.shift (vec (fineRep x))) A ∧ Flips S (fineRep x ++ A.toList) (fineRep y)
    then (-1) ^ A.card else 0

variable {S T}

open Classical in
/-- Summing a column of `fineZ` over the classes of a word. -/
theorem sum_flips_fineZ {l : List Θ} (z : FineIdx S T) :
    (∑ y : FineIdx S T, if Flips S l (fineRep y) then fineZ S T y z else 0) =
      if Below S l (fineRep z) then 1 else 0 := by
  by_cases h : ∃ y : FineIdx S T, Flips S l (fineRep y)
  · obtain ⟨y0, hy0⟩ := h
    rw [Finset.sum_eq_single y0]
    · rw [if_pos hy0]
      simp only [fineZ, Matrix.of_apply]
      by_cases hb : Below S l (fineRep z)
      · rw [if_pos hb, if_pos (below_flips_left (fineRep_isRun z) hy0 hb)]
      · rw [if_neg hb, if_neg fun h => hb (below_flips_left (fineRep_isRun z) (flips_symm hy0) h)]
    · intro y _ hy
      rw [if_neg]
      intro hly
      exact hy (fine_eq_iff.mpr ((flips_symm hly).trans hy0))
    · intro h
      exact absurd (Finset.mem_univ y0) h
  · rw [Finset.sum_eq_zero fun y _ => if_neg fun hy => h ⟨y, hy⟩, if_neg]
    rintro ⟨v, hv⟩
    have hlv : IsRun S (l ++ v) := flips_isRun (fineRep_isRun z) (flips_symm hv)
    have hl : IsRun S l := isRun_of_prefix hlv (List.prefix_append l v)
    have hle : vec l ≤ T := by
      have h1 := vec_fineRep_le z
      rw [← flips_vec hv, vec_append] at h1
      intro i
      have h2 := h1 i
      simp only [Pi.add_apply] at h2
      show vec l i ≤ T i
      omega
    obtain ⟨y, hy⟩ := exists_fineRep hl hle
    exact h ⟨y, flips_symm hy⟩

open Classical in
theorem fineD_mul_apply (x z : FineIdx S T) :
    (fineD S T * fineZ S T) x z =
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter Finset.Nonempty,
        if StartCube (S.shift (vec (fineRep x))) A then
          (-1 : ℤ) ^ A.card * (if Below S (fineRep x ++ A.toList) (fineRep z) then 1 else 0)
        else 0 := by
  rw [Matrix.mul_apply]
  simp only [fineD, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : StartCube (S.shift (vec (fineRep x))) A
  · rw [if_pos hA, ← sum_flips_fineZ (l := fineRep x ++ A.toList) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hf : Flips S (fineRep x ++ A.toList) (fineRep y)
    · rw [if_pos ⟨hA, hf⟩, if_pos hf]
    · rw [if_neg fun h => hf h.2, if_neg hf, zero_mul, mul_zero]
  · rw [if_neg hA]
    exact Finset.sum_eq_zero fun y _ => by rw [if_neg fun h => hA h.1, zero_mul]

variable (S T)

open Classical in
/-- The source form at every shift, with first steps cancelling: `C Z = 1`. -/
theorem fine_CZ (cancel : ∀ x, LeftCancel (S.shift x)) (loc : ∀ x, J2Local (S.shift x)) :
    (1 + fineD S T) * fineZ S T = 1 := by
  ext x z
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, fineD_mul_apply, Matrix.one_apply]
  simp only [fineZ, Matrix.of_apply]
  have hx := fineRep_isRun x
  have hz := fineRep_isRun z
  by_cases hb : Below S (fineRep x) (fineRep z)
  · rw [if_pos hb]
    obtain ⟨γ, hγ⟩ := hb
    have e : ∀ A ∈ (Finset.univ : Finset (Finset Θ)).filter Finset.Nonempty,
        (if StartCube (S.shift (vec (fineRep x))) A then
          (-1 : ℤ) ^ A.card * (if Below S (fineRep x ++ A.toList) (fineRep z) then 1 else 0)
          else 0) =
        if StartCube (S.shift (vec (fineRep x))) A ∧ BeginsWith (S.shift (vec (fineRep x))) γ A
          then (-1 : ℤ) ^ A.card else 0 := by
      intro A _
      by_cases hc : StartCube (S.shift (vec (fineRep x))) A
      · rw [if_pos hc]
        by_cases hB : BeginsWith (S.shift (vec (fineRep x))) γ A
        · rw [if_pos ((below_append_iff_beginsWith cancel hx hz hγ hc).mpr hB), if_pos ⟨hc, hB⟩,
            mul_one]
        · rw [if_neg fun h => hB ((below_append_iff_beginsWith cancel hx hz hγ hc).mp h),
            if_neg fun h => hB h.2, mul_zero]
      · rw [if_neg hc, if_neg fun h => hc h.1]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.filter_filter]
    by_cases hγ0 : γ = []
    · subst hγ0
      have hxz : x = z := fine_eq_iff.mpr (by simpa using hγ)
      rw [if_pos hxz, Finset.sum_eq_zero, add_zero]
      intro A hA
      obtain ⟨⟨i, hi⟩, -, hB⟩ := (Finset.mem_filter.mp hA).2
      have := beginsWith_pos hB i hi
      simp [vec] at this
    · have hγr : IsRun (S.shift (vec (fineRep x))) γ :=
        (isRun_append_iff.mp (flips_isRun hz (flips_symm hγ))).2
      have hl := loc (vec (fineRep x)) γ hγr hγ0
      have hxz : x ≠ z := by
        intro e'
        subst e'
        apply hγ0
        apply eq_nil_of_vec_eq_zero
        have h1 := flips_vec hγ
        rw [vec_append] at h1
        funext i
        have h2 := congrFun h1 i
        simp only [Pi.add_apply] at h2
        show vec γ i = 0
        omega
      rw [if_neg hxz]
      simp only [pow_succ, mul_neg_one, Finset.sum_neg_distrib] at hl
      linarith
  · rw [if_neg hb, zero_add]
    have hxz : x ≠ z := by
      rintro rfl
      exact hb ⟨[], by rw [List.append_nil]⟩
    rw [if_neg hxz]
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs with hc hB
    · exact absurd (below_of_below_append hB) hb
    · rw [mul_zero]
    · rfl

variable {S T}

open Classical in
/-- The classes below a legal cube that reach the class of `r` are counted by its fiber. -/
theorem fine_count {r : List Θ} (hr : IsRun S r) {k : FineIdx S (vec r)}
    (hk : Flips S (fineRep k) r) {A : Finset Θ} (hA : A.Nonempty) :
    (∑ y : FineIdx S (vec r), if StartCube (S.shift (vec (fineRep y))) A ∧
        Flips S (fineRep y ++ A.toList) (fineRep k) then (1 : ℤ) else 0) =
      if Cube S (vec r) A then (fiber S r A : ℤ) else 0 := by
  rw [Finset.sum_boole]
  split_ifs with hc
  · have hfib : fiber S r A = Nat.card {c : Class S (down (vec r) A) //
        classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))} :=
      fiber_eq_card hc ⟨r, hr, rfl⟩
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hfib]
    congr 1
    have hmem : down (vec r) A ∈ boxBelow (vec r) := mem_boxBelow.mpr (down_le _ A)
    have hP : ∀ c : {c : Class S (down (vec r) A) //
        classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))},
        StartCube (S.shift (vec (fineRep (⟨⟨down (vec r) A, hmem⟩, c.1⟩ : FineIdx S (vec r))))) A ∧
        Flips S (fineRep (⟨⟨down (vec r) A, hmem⟩, c.1⟩ : FineIdx S (vec r)) ++ A.toList)
          (fineRep k) := by
      intro c
      refine ⟨?_, ?_⟩
      · rw [vec_fineRep]
        exact startCube_down hA hc
      · have h := c.2
        rw [← Quot.out_eq c.1] at h
        exact (mk_eq_iff.mp h).trans (flips_symm hk)
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨⟨⟨down (vec r) A, hmem⟩, c.1⟩, hP c⟩)
      ⟨?_, ?_⟩)
    · intro c c' h
      apply Subtype.ext
      have h1 := fine_eq_iff.mp (congrArg Subtype.val h)
      rw [← Quot.out_eq c.1, ← Quot.out_eq c'.1]
      exact mk_eq_iff.mpr h1
    · rintro ⟨⟨⟨u, hu⟩, c⟩, hs, hf⟩
      have hvu : u = down (vec r) A := by
        have h1 : vec ((Quot.out c).1 ++ A.toList) = vec r := (flips_vec hf).trans (flips_vec hk)
        exact (Quot.out c).2.2.symm.trans
          (vec_eq_down h1 (Finset.nodup_toList A) (Finset.toList_toFinset A))
      subst hvu
      refine ⟨⟨c, ?_⟩, rfl⟩
      rw [← Quot.out_eq c]
      exact mk_eq_iff.mpr (hf.trans hk)
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨hs, hf⟩
    apply hc
    have hw : vec (fineRep y) + up 0 A = vec r := by
      rw [← vec_toList A, ← vec_append]
      exact (flips_vec hf).trans (flips_vec hk)
    have hcub : CubeAt S (vec (fineRep y)) (vec r) A :=
      ⟨hA, (add_up_zero _ A).symm.trans hw, fun B hB => shift_legal_up.mp (hs B hB)⟩
    exact (cubeAt_iff.mp hcub).1.2

end Matrices

/-! ## The four statements -/

variable (S : VSys Θ)

open Classical in
/-- Fine transposition: the source form at every shift, with first steps cancelling, gives the
target form with multiplicities. -/
theorem I2Local_of_J2Local [Fintype Θ] (cancel : ∀ x, LeftCancel (S.shift x))
    (loc : ∀ x, J2Local (S.shift x)) : I2Local S := by
  intro r hr hne
  have hZC : fineZ S (vec r) * (1 + fineD S (vec r)) = 1 :=
    mul_eq_one_comm.mp (fine_CZ S (vec r) cancel loc)
  have h0 : IsRun S [] := isRun_of_prefix hr List.nil_prefix
  obtain ⟨e, he⟩ := exists_fineRep (T := vec r) h0 (by rw [vec_nil]; exact fun i => Nat.zero_le _)
  obtain ⟨k, hk⟩ := exists_fineRep (T := vec r) hr le_rfl
  have hek : e ≠ k := by
    intro h
    subst h
    apply hne
    apply eq_nil_of_vec_eq_zero
    rw [← flips_vec hk, flips_vec he, vec_nil]
  have hZe : ∀ y, fineZ S (vec r) e y = 1 := by
    intro y
    simp only [fineZ, Matrix.of_apply]
    rw [if_pos (below_flips_left (fineRep_isRun y) (flips_symm he) ⟨fineRep y, ReflTransGen.refl⟩)]
  have entry : (fineZ S (vec r) * (1 + fineD S (vec r))) e k =
      (1 : Matrix (FineIdx S (vec r)) (FineIdx S (vec r)) ℤ) e k := by
    rw [hZC]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.one_apply, if_neg hek,
    Matrix.mul_apply] at entry
  simp only [hZe, one_mul, fineD, Matrix.of_apply] at entry
  rw [Finset.sum_comm] at entry
  have hcnt : ∀ A ∈ (Finset.univ : Finset (Finset Θ)).filter Finset.Nonempty,
      (∑ y : FineIdx S (vec r), if StartCube (S.shift (vec (fineRep y))) A ∧
        Flips S (fineRep y ++ A.toList) (fineRep k) then (-1 : ℤ) ^ A.card else 0) =
      (-1 : ℤ) ^ A.card * (if Cube S (vec r) A then (fiber S r A : ℤ) else 0) := by
    intro A hA
    rw [← fine_count hr hk (Finset.mem_filter.mp hA).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_boole]
  rw [Finset.sum_congr rfl hcnt] at entry
  rw [Finset.sum_filter]
  calc _ = ∑ A : Finset Θ, -(if A.Nonempty then
          (-1 : ℤ) ^ A.card * (if Cube S (vec r) A then (fiber S r A : ℤ) else 0) else 0) :=
        Finset.sum_congr rfl fun A _ => by
          by_cases h1 : A.Nonempty <;> by_cases h2 : Cube S (vec r) A <;> simp [h1, h2, pow_succ]
    _ = 1 := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_filter]
        linarith

/-- Top-filling axiom and chordal pair graphs: the source form class by class. -/
theorem J2Local_of_chordal [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) :
    J2Local S :=
  J2Local_of_start_chordal S cube ch
    (fun x => leftCancel_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))
    (fun x => startsSquare_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))

/-- Top-filling axiom and chordal pair graphs: the target form class by class. -/
theorem I2Local_of_chordal [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) :
    I2Local S :=
  I2Local_of_J2Local S
    (fun x => leftCancel_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))
    (fun x => J2Local_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))

/-- Three threads and the top-filling axiom: the target form class by class. -/
theorem I2Local_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : I2Local S :=
  I2Local_of_chordal S h (chordal_of_card_le_three S (by simp))

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.below_flips_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.below_flips_left

/-- info: 'Minerva.Process.Cubes.below_of_below_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.below_of_below_append

/-- info: 'Minerva.Process.Cubes.below_append_iff_beginsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.below_append_iff_beginsWith

/-- info: 'Minerva.Process.Cubes.startCube_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startCube_down

/-- info: 'Minerva.Process.Cubes.fineRep_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fineRep_isRun

/-- info: 'Minerva.Process.Cubes.vec_fineRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_fineRep

/-- info: 'Minerva.Process.Cubes.vec_fineRep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_fineRep_le

/-- info: 'Minerva.Process.Cubes.fine_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fine_eq_iff

/-- info: 'Minerva.Process.Cubes.exists_fineRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_fineRep

/-- info: 'Minerva.Process.Cubes.sum_flips_fineZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sum_flips_fineZ

/-- info: 'Minerva.Process.Cubes.fineD_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fineD_mul_apply

/-- info: 'Minerva.Process.Cubes.fine_CZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fine_CZ

/-- info: 'Minerva.Process.Cubes.fine_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fine_count

/-- info: 'Minerva.Process.Cubes.I2Local_of_J2Local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2Local_of_J2Local

/-- info: 'Minerva.Process.Cubes.J2Local_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2Local_of_chordal

/-- info: 'Minerva.Process.Cubes.I2Local_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2Local_of_chordal

/-- info: 'Minerva.Process.Cubes.I2Local_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2Local_of_cubeAxiom_three
