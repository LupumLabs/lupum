import Minerva.Process.Deadlock.RunClasses
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Int.Defs
import Minerva.Process.Deadlock.RunCountMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Permutation

/-!
# Counting runs up to exchange

## The question

`RunClasses` tells when two runs of a system with pairwise conflicts are joined by exchanges.
How many classes of runs reach a vector `t`? Is there a recursion over the vectors just below
`t`, with no enumeration of runs?

## What the module owns

* `RunsTo S t`, `classes S t`: the runs to `t`, and the number of their classes under `Flip`.
* `down t A`: the vector `t` with the threads of `A` one step back.
* `Cube S t A`: the threads of `A` have stepped and every vector between `down t A` and `t` is
  legal.
* `classes_zero`, `classes_of_not_legal`: one class at a legal origin, none at an illegal vector.
* `classes_rec`: for `t ≠ 0`, the number of classes at `t` is the alternating sum, over the
  nonempty sets `A` with a legal cube below `t`, of the numbers of classes at `down t A`.

## Non-claims

No complexity class is stated. The recursion is the Euler characteristic recursion of directed
topology read as a count; no topology is used or claimed. It is proved for pairwise conflicts
only. A semaphore of capacity two breaks the recursion, and nothing is claimed for it: the hollow
cube, three threads that each take and release one semaphore of capacity two, has one class at
`(2, 2, 2)` and recursion value 0.

## Citations

The published endpoint inversion for trace actions: S. Abbes, Discrete Event Dynamic Systems 29
(2019), arXiv 1505.05536v4, Theorem 5.10. `classes_rec` is reached from it through occurrence
letters (a hand argument packet). Hand argument for this module: intake of
15 November 2026, section 4, I2. Steps 1 to 3 are in `RunCountEnd`, the word level of step 4 in
`RunCountMap`. The hollow cube and the reading of Abbes: intake of 16 November 2026. The
intakes and the packet are research notes outside the repository.
-/

namespace Minerva.Process.Deadlock.RunClasses

variable {Θ : Type*} [DecidableEq Θ]

/-- The runs to `t`. -/
def RunsTo (S : Sys Θ) (t : Θ → ℕ) : Type _ :=
  {r : List Θ // IsRun S r ∧ vec r = t}

/-- The number of classes of runs to `t` under flips. -/
noncomputable def classes (S : Sys Θ) (t : Θ → ℕ) : ℕ :=
  Nat.card (Quot fun a b : RunsTo S t => Flip S a.1 b.1)

/-- The vector `t` with the threads of `A` one step back. -/
def down (t : Θ → ℕ) (A : Finset Θ) : Θ → ℕ :=
  fun i => if i ∈ A then t i - 1 else t i

/-- The threads of `A` have stepped, and every vector of the cube from `down t A` to `t` is
legal. -/
def Cube (S : Sys Θ) (t : Θ → ℕ) (A : Finset Θ) : Prop :=
  (∀ i ∈ A, 0 < t i) ∧ ∀ B, B ⊆ A → Legal S (down t B)

section

open Relation

variable {S : Sys Θ} {t : Θ → ℕ}

/-- The classes of runs to `t`. -/
private abbrev Cl (S : Sys Θ) (t : Θ → ℕ) : Type _ :=
  Quot fun a b : RunsTo S t => Flip S a.1 b.1

private theorem perm_of_vec {r r' : List Θ} (h : vec r = vec r') : r.Perm r' :=
  List.perm_iff_count.mpr fun a => congrFun h a

private theorem isRun_of_prefix {z r : List Θ} (hr : IsRun S r) (h : z <+: r) : IsRun S z :=
  isRun_iff.mpr fun u hu => isRun_iff.mp hr u (hu.trans h)

/-- Two runs to `t` are in one class iff a path of flips joins them. -/
private theorem mk_eq_iff {a b : RunsTo S t} :
    (Quot.mk _ a : Cl S t) = Quot.mk _ b ↔ ReflTransGen (Flip S) a.1 b.1 := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y hxy => exact ReflTransGen.single hxy
    | refl => exact ReflTransGen.refl
    | symm x y _ ih => exact flips_symm ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨b, hb⟩ := b
    change ReflTransGen (Flip S) a.1 b at h
    induction h with
    | refl => rfl
    | @tail c d _ hf ih =>
      have hc : IsRun S c ∧ vec c = t := by
        refine ⟨?_, (vec_perm (flip_perm hf)).trans hb.2⟩
        obtain ⟨u, w, i, j, -, h1, -⟩ := hf
        exact h1
      exact (ih hc).trans (Quot.sound (r := fun a b : RunsTo S t => Flip S a.1 b.1)
        (a := ⟨c, hc⟩) (b := ⟨d, hb⟩) hf)

private theorem finite_runsTo (t : Θ → ℕ) : Finite (RunsTo S t) := by
  by_cases h : Nonempty (RunsTo S t)
  · obtain ⟨r₀⟩ := h
    refine Finite.of_injective (β := {l // l ∈ r₀.1.permutations.toFinset})
      (fun r => ⟨r.1, List.mem_toFinset.mpr (List.mem_permutations.mpr
        (perm_of_vec (r.2.2.trans r₀.2.2.symm)))⟩) ?_
    intro a b hab
    exact Subtype.ext (congrArg (fun x : {l // l ∈ r₀.1.permutations.toFinset} => x.1) hab)
  · haveI := not_nonempty_iff.mp h
    infer_instance

/-- `c` contains a run ending with `i`. -/
private def EndsWith (c : Cl S t) (i : Θ) : Prop :=
  ∃ a : RunsTo S t, Quot.mk _ a = c ∧ ∃ x, a.1 = x ++ [i]

private theorem endsWith_mk {a : RunsTo S t} {i : Θ} :
    EndsWith (Quot.mk _ a : Cl S t) i ↔ ∃ y, ReflTransGen (Flip S) a.1 (y ++ [i]) := by
  constructor
  · rintro ⟨b, hb, x, hx⟩
    exact ⟨x, hx ▸ flips_symm (mk_eq_iff.mp hb)⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨y ++ [i], isRun_of_flips a.2.1 hy, (vec_perm (flips_perm hy)).symm.trans a.2.2⟩,
      mk_eq_iff.mpr (flips_symm hy), y, rfl⟩

private theorem vec_up {A : Finset Θ} (hc : Cube S t A) {z : List Θ} (hz : vec z = down t A) :
    vec (z ++ A.toList) = t := by
  funext i
  have h := congrFun hz i
  simp only [vec, down, List.count_append] at h ⊢
  by_cases hi : i ∈ A
  · rw [List.count_eq_one_of_mem (Finset.nodup_toList A) (Finset.mem_toList.mpr hi)]
    rw [if_pos hi] at h
    have := hc.1 i hi
    omega
  · rw [List.count_eq_zero_of_not_mem (l := A.toList) (by simpa using hi)]
    rw [if_neg hi] at h
    omega

/-- A run to `down t A` followed by the threads of `A`. -/
private noncomputable def upRun {A : Finset Θ} (hc : Cube S t A) (z : RunsTo S (down t A)) :
    RunsTo S t :=
  ⟨z.1 ++ A.toList, cube_isRun hc.1 hc.2 z.2.1 z.2.2 (Finset.nodup_toList A)
    (fun _ => Finset.mem_toList.mp), vec_up hc z.2.2⟩

private theorem flip_append {z z' l : List Θ} (h : Flip S z z') (h1 : IsRun S (z ++ l))
    (h2 : IsRun S (z' ++ l)) : Flip S (z ++ l) (z' ++ l) := by
  obtain ⟨u, w, i, j, hij, -, -⟩ := h
  have := Flip.mk (S := S) u (w ++ l) i j hij (by simpa using h1) (by simpa using h2)
  simpa using this

/-- Appending the threads of `A` on classes. -/
private noncomputable def up {A : Finset Θ} (hc : Cube S t A) : Cl S (down t A) → Cl S t :=
  Quot.lift (fun z => Quot.mk _ (upRun hc z)) fun a b h =>
    Quot.sound (flip_append h (upRun hc a).2.1 (upRun hc b).2.1)

private theorem up_injective {A : Finset Θ} (hc : Cube S t A) : Function.Injective (up hc) := by
  intro x y hxy
  induction x using Quot.ind with | mk a =>
  induction y using Quot.ind with | mk b =>
  have h : ReflTransGen (Flip S) (a.1 ++ A.toList) (b.1 ++ A.toList) := mk_eq_iff.mp hxy
  have hv : vec a.1 = vec b.1 := a.2.2.trans b.2.2.symm
  exact mk_eq_iff.mpr (flips_of_sameSides a.2.1 b.2.1 (perm_of_vec hv)
    (sameSides_of_append hv (sameSides_of_flips h)))

private theorem up_endsWith {A : Finset Θ} (hc : Cube S t A) (x : Cl S (down t A)) {i : Θ}
    (hi : i ∈ A) : EndsWith (up hc x) i := by
  induction x using Quot.ind with | mk z =>
  exact endsWith_mk.mpr (ends_of_cube hc.1 hc.2 z.2.1 z.2.2 (Finset.nodup_toList A)
    (fun _ => Finset.mem_toList.mp) (Finset.mem_toList.mpr hi))

private theorem up_surj {A : Finset Θ} (hc : Cube S t A) (c : Cl S t)
    (h : ∀ i ∈ A, EndsWith c i) : ∃ x, up hc x = c := by
  induction c using Quot.ind with | mk a =>
  obtain ⟨z, hz⟩ := exists_flips_suffix a.2.1 (Finset.nodup_toList A)
    fun j hj => endsWith_mk.mp (h j (Finset.mem_toList.mp hj))
  have hr := isRun_of_flips a.2.1 hz
  have hv : vec (z ++ A.toList) = t := (vec_perm (flips_perm hz)).symm.trans a.2.2
  have hzd : vec z = down t A :=
    vec_eq_down hv (Finset.nodup_toList A) fun _ => Finset.mem_toList
  exact ⟨Quot.mk _ ⟨z, isRun_of_prefix hr (List.prefix_append _ _), hzd⟩,
    mk_eq_iff.mpr (flips_symm hz)⟩

/-- Step 4: over a legal cube, the classes at `down t A` are the classes at `t` in which every
thread of `A` ends some run. -/
private theorem classes_down {A : Finset Θ} (hc : Cube S t A) :
    classes S (down t A) = Nat.card {c : Cl S t // ∀ i ∈ A, EndsWith c i} :=
  Nat.card_eq_of_bijective (fun x => ⟨up hc x, fun _ hi => up_endsWith hc x hi⟩)
    ⟨fun _ _ h => up_injective hc (congrArg Subtype.val h), fun ⟨c, h⟩ =>
      let ⟨x, hx⟩ := up_surj hc c h
      ⟨x, Subtype.ext hx⟩⟩

/-- Step 5: the alternating sum over the nonempty subsets of a nonempty set is one. -/
private theorem alt_sum [Fintype Θ] {M : Finset Θ} (hM : M.Nonempty) :
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ A ⊆ M),
      (-1 : ℤ) ^ (A.card + 1) = 1 := by
  have e : (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ A ⊆ M) =
      M.powerset.erase ∅ := by
    ext A
    simp [Finset.nonempty_iff_ne_empty]
  rw [e]
  have h1 := Finset.add_sum_erase M.powerset (fun A => (-1 : ℤ) ^ (A.card + 1))
    (Finset.empty_mem_powerset M)
  have h2 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hM
  simp only [pow_succ, mul_neg_one, Finset.sum_neg_distrib, h2, neg_zero, Finset.card_empty,
    pow_zero] at h1 ⊢
  linarith

end

variable (S : Sys Θ)

theorem classes_zero (h : Legal S fun _ => 0) : classes S (fun _ => 0) = 1 := by
  have hnil : ∀ r : RunsTo S (fun _ => 0), r.1 = [] := by
    rintro ⟨r, -, hv⟩
    cases r with
    | nil => rfl
    | cons a r =>
      have := congrFun hv a
      simp [vec] at this
  have hv : vec ([] : List Θ) = fun _ => 0 := funext fun _ => List.count_nil
  have hr : IsRun S ([] : List Θ) := isRun_iff.mpr fun u hu => by
    rw [List.prefix_nil.mp hu, hv]
    exact h
  haveI : Nonempty (Cl S fun _ => 0) := ⟨Quot.mk _ ⟨[], hr, hv⟩⟩
  haveI : Subsingleton (Cl S fun _ => 0) := ⟨fun x y => by
    induction x using Quot.ind with | mk a =>
    induction y using Quot.ind with | mk b =>
    exact congrArg _ (Subtype.ext ((hnil a).trans (hnil b).symm))⟩
  exact Nat.card_unique

theorem classes_of_not_legal {t : Θ → ℕ} (h : ¬Legal S t) : classes S t = 0 := by
  haveI : IsEmpty (RunsTo S t) :=
    ⟨fun r => h (r.2.2 ▸ isRun_iff.mp r.2.1 r.1 (List.prefix_refl _))⟩
  haveI : IsEmpty (Cl S t) := ⟨fun c => by
    induction c using Quot.ind with | mk r => exact isEmptyElim r⟩
  exact Nat.card_of_isEmpty

open Classical in
/-- The number of classes at `t ≠ 0` is the alternating sum over the legal cubes below `t`. -/
theorem classes_rec [Fintype Θ] {t : Θ → ℕ} (ht : t ≠ fun _ => 0) :
    (classes S t : ℤ) =
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S t A,
        (-1) ^ (A.card + 1) * (classes S (down t A) : ℤ) := by
  haveI : Finite (RunsTo S t) := finite_runsTo t
  haveI : Finite (Cl S t) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  letI : Fintype (Cl S t) := Fintype.ofFinite _
  -- step 1: the last steps of the runs of a class
  let M : Cl S t → Finset Θ := fun c => Finset.univ.filter (EndsWith c)
  have hsub : ∀ c A, A ⊆ M c ↔ ∀ i ∈ A, EndsWith c i := by
    intro c A
    simp [M, Finset.subset_iff]
  have hM : ∀ c, (M c).Nonempty := by
    intro c
    induction c using Quot.ind with | mk a =>
    rcases List.eq_nil_or_concat a.1 with h0 | ⟨x, i, hx⟩
    · exact absurd (a.2.2.symm.trans (by rw [h0]; exact funext fun _ => List.count_nil)) ht
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, x, ?_⟩⟩
      rw [hx, List.concat_eq_append]
  -- steps 2 and 3: a set of last steps spans a legal cube
  have hcube : ∀ c A, A ⊆ M c → Cube S t A := by
    intro c A hA
    induction c using Quot.ind with | mk a =>
    exact cube_of_ends a.2.1 a.2.2 fun j hj => endsWith_mk.mp ((hsub _ A).mp hA j hj)
  -- step 4
  have hdown : ∀ A, Cube S t A →
      (classes S (down t A) : ℤ) = ((Finset.univ.filter fun c => A ⊆ M c).card : ℤ) := by
    intro A hA
    rw [classes_down hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext c
    simp [hsub]
  -- step 5
  calc (classes S t : ℤ) = ∑ _c : Cl S t, (1 : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
        simp [classes]
    _ = ∑ c : Cl S t, ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
          (fun A => A.Nonempty ∧ Cube S t A),
          if A ⊆ M c then (-1 : ℤ) ^ (A.card + 1) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter]
        refine (alt_sum (hM c)).symm.trans (Finset.sum_congr ?_ fun _ _ => rfl)
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨⟨h.1, hcube c A h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    _ = ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S t A),
          ∑ c : Cl S t, if A ⊆ M c then (-1 : ℤ) ^ (A.card + 1) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [hdown A (Finset.mem_filter.mp hA).2.2, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]

end Minerva.Process.Deadlock.RunClasses

/-- info: 'Minerva.Process.Deadlock.RunClasses.classes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.classes_zero

/-- info: 'Minerva.Process.Deadlock.RunClasses.classes_of_not_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.classes_of_not_legal

/-- info: 'Minerva.Process.Deadlock.RunClasses.classes_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.classes_rec
