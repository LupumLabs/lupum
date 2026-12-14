import Minerva.Process.Cubes.StartCount
import Minerva.Process.Cubes.Chordal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.LinearCombination

/-!
# Run algebras under the forward cube axiom: the Koszul complexes are contractible over `ℤ`

## The question

Statement T: if a legal set satisfies Droste's forward cube axiom at every legal point,
then for legal `x` and `u ≠ 0` the Koszul complex `K(x, x + u)` is exact over `ℤ`. This module
proves T by the direct simplex route, with an explicit integer contraction, and the word-level
form of the dual.

## What the module owns

* F7 and P3. `firstCube_of_forward`: under `ForwardCube`, every set of first letters of a class
  spans a legal start cube that begins the class. `begins_iff_first_of_forward`: the start
  complex is the full simplex on the first letters. `J2Local_of_forward`: its Euler
  characteristic is one.
* P4. `tail_unique`, `flips_of_tail`: a class has one tail after any order of a legal start
  cube that begins it.
* The simplex over `ℤ`. `sgn A a`, `(-1) ^ (j - 1)` for the `j`-th smallest `a ∈ A`. `sbd`: the
  augmented boundary on chains `β × Finset α →₀ ℤ`, one simplex for each label `k : β` (a single
  simplex is `β = Unit`; chains supported in `F.powerset` are `faces fun _ => F`). `scon v`: the
  cone on the vertex `v k`. `sbd_sbd`; `sbd_scon` (`∂ h + h ∂ = id` on faces above their cone
  vertex), `simplex_contract`, `simplex_exact`.
* `K(0, t)`. A cell `KCell` is `(A, d)`: a legal start cube `A`, `t` positive on `A`, a class `d`
  from `1_A` to `t`, in position `|A|`. `KCell.face` deletes `a ∈ A` and prepends `a` to the tail
  (`consClass`, prepending on classes); `kbd` is the differential, `kbd_kbd`. `KCell.comp` is the
  composite `q(0, A) d`. P5: `KCell.comp_face`, `kbd_mem_summand`, `kbd_filter` (the complex is
  the direct sum of the subcomplexes of the classes). P6: `kbd_key` (no axiom: a cell to its
  composite and cube is a chain map to the simplices labelled by the classes); under the axiom
  `key_injective` (P4) and `range_key` (F7): the summand of a class `κ` is the augmented
  simplex on `firsts κ`. T: `koszul_contractible` (an integer homotopy, the cone on the least
  first letter), `koszul_exact`, and `koszul_exact_at` for every legal base `x`, where
  `K(x, x + u)` is `KCell (S.shift x) u` and `u ≠ 0`.
* The dual `D`. `LegalCube`, `invCount`, the structure constants `dcoef`, `dprod`, the product
  `dmul` on chains over all pairs of a point and a direction set, `dmul_assoc`, the units
  `dmul_unit_left`, `dmul_unit_right`. `D` is the submodule `dLegal` of chains on legal cubes
  (`single_mem_dLegal_iff`); `dmul` vanishes off legal cubes, so every product lies in `D`
  (`dmul_mem_dLegal`), and the vertex `ω(x, ∅)` lies in `D` iff `x` is legal
  (`vertex_mem_dLegal_iff`). Words: `winv`, the sign of the sorting permutation;
  `omegaWord x w`, a word read in `D` (`omegaWord_mem_dLegal`); it is multiplicative
  (`omegaWord_append`), kills the dual relations (`omegaWord_square`, `omegaWord_pair_zero`,
  `omegaWord_sflip`, `omegaWord_bad`), and the word values span `D` (`span_omegaWord`, from
  `omegaWord_sort`); an ordering of a legal cube does not vanish (`omegaWord_ne_zero`). In the
  dual itself, with `SFlip` for `ij = -ji` on a legal square and
  `BadPair` for an adjacent pair that is not one: a run that is not an ordering of a legal start
  cube reaches a bad pair (`dual_word_zero`), and an ordering `w` of one equals
  `(-1) ^ winv w` times the increasing order (`dual_word_sign`). So, word by word, the run
  letters under the dual relations, multiplied chronologically, give `D`.

## Changes to the statements

* Chains are finitely supported (`→₀ ℤ`), not functions; on a finite basis the two agree.
* T is proved from `ForwardCube S` alone (the axiom at points reached from the base), weaker than
  the axiom at every legal point; `koszul_exact_at` takes the latter and shifts.

## Not formalized: what Mathlib lacks

Mathlib has no category algebra of a finite category (only monoid algebras), no path algebra of a
quiver with relations, no graded algebras over a semisimple `A_0` with their Koszul complexes,
no quadratic dual, and no Koszulity. So the rest is prose, cited and not proved here. Over `ℤ`
say integral linear resolution, never Koszul over `ℤ`: the complexes `K(x, -)` assemble into a
linear projective resolution of each vertex module, and that assembly is not
formalized. Koszul over every field follows only from a cited result: Theorem 2.6.1 of
Beilinson, Ginzburg and Soergel (JAMS 9 (1996)), Koszul iff every Koszul complex is exact, which
also needs the presentation of `A(L)` by legal squares and the identification of `K(x, t)` with
their Koszul complex; or Definition 2.14 of Gan and Li (arXiv:1411.5308v4), by vertex
resolutions, with finitely many directions. For finitely many legal points, with left duals and
chronological products, the quadratic dual is `A^! = D^op`, the opposite of the signed cube
algebra `D`, and the left Ext algebra is `D` (BGS Theorem 2.10.1). With infinitely many legal
points `D` has finite support and the Ext algebra of the sum of the vertex simples does not, so
no such identification is claimed.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

section First

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-- An order of a legal start cube that begins a class can be put in front of the class. -/
theorem flips_order_of_begins {r : List Θ} {A : Finset Θ} (hr : IsRun S r) (hc : StartCube S A)
    (hb : BeginsWith S r A) {l : List Θ} (hl : l.Nodup) (hlA : l.toFinset = A) :
    ∃ y, Flips S r (l ++ y) := by
  obtain ⟨l', y, hl', hlA', hf⟩ := hb
  have hp : l'.Perm l := List.perm_of_nodup_nodup_toFinset_eq hl' hl (hlA'.trans hlA.symm)
  refine ⟨y, hf.trans (startCube_perm_flips hc hp hl' (fun x hx => ?_) (flips_isRun hr hf))⟩
  rw [← hlA']
  exact List.mem_toFinset.mpr hx

/-- F7: under the forward cube axiom, any finite set of first letters of the class of `r` spans
a legal cube at the origin, and the class begins with it. -/
theorem firstCube_of_forward (h : ForwardCube S) {r : List Θ} (hr : IsRun S r) (A : Finset Θ)
    (hA : ∀ a ∈ A, ∃ y, Flips S r (a :: y)) : StartCube S A ∧ BeginsWith S r A := by
  induction A using Finset.strongInduction with
  | H A ih =>
  by_cases hpair : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hpair
    have sub : ∀ x ∈ A, StartCube S (A.erase x) ∧ BeginsWith S r (A.erase x) := fun x hx =>
      ih _ (Finset.erase_ssubset hx) fun y hy => hA y (Finset.mem_of_mem_erase hy)
    set T := (A.erase a).erase b with hT
    have haT : a ∉ T := by simp [hT]
    have hbT : b ∉ T := by simp [hT]
    have hnd : ∀ c, c ∉ T → (T.toList ++ [c]).Nodup := fun c hc => by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList T, List.nodup_singleton c, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact fun e => hc (e ▸ Finset.mem_toList.mp hx)
    have hfa : (T.toList ++ [a]).toFinset = A.erase b := by
      ext x
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_toList,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, hT,
        Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h1, h3⟩
        · exact ⟨hab, ha⟩
      · rintro ⟨h1, h2⟩
        by_cases hxa : x = a
        · exact Or.inr hxa
        · exact Or.inl ⟨h1, hxa, h2⟩
    have hfb : (T.toList ++ [b]).toFinset = A.erase a := by
      ext x
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_toList,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, hT,
        Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h2, h3⟩
        · exact ⟨hab.symm, hb⟩
      · rintro ⟨h1, h2⟩
        by_cases hxb : x = b
        · exact Or.inr hxb
        · exact Or.inl ⟨hxb, h1, h2⟩
    obtain ⟨ya, hya⟩ := flips_order_of_begins hr (sub b hb).1 (sub b hb).2 (hnd a haT) hfa
    obtain ⟨yb, hyb⟩ := flips_order_of_begins hr (sub a ha).1 (sub a ha).2 (hnd b hbT) hfb
    obtain ⟨hrun, -, w, hw⟩ := diamond_of_forward h hab hr ⟨ya, flips_symm hya⟩
      ⟨yb, flips_symm hyb⟩
    have hnd2 : (T.toList ++ [a, b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList T, by simp [hab], ?_⟩
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun e => haT (e ▸ Finset.mem_toList.mp hx)
      · exact fun e => hbT (e ▸ Finset.mem_toList.mp hx)
    have hfA : (T.toList ++ [a, b]).toFinset = A := by
      ext x
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_toList,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton, hT, Finset.mem_erase]
      constructor
      · rintro (⟨-, -, h3⟩ | rfl | rfl)
        · exact h3
        · exact ha
        · exact hb
      · intro hx
        by_cases hxa : x = a
        · exact Or.inr (Or.inl hxa)
        · by_cases hxb : x = b
          · exact Or.inr (Or.inr hxb)
          · exact Or.inl ⟨hxb, hxa, hx⟩
    refine ⟨startCube_of_erase ?_ fun x hx => (sub x hx).1,
      ⟨T.toList ++ [a, b], w, hnd2, hfA, flips_symm hw⟩⟩
    rw [up_zero_eq_vec hnd2 hfA]
    exact isRun_legal hrun
  · push Not at hpair
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · refine ⟨fun B hB => ?_, ⟨[], r, List.nodup_nil, rfl, ReflTransGen.refl⟩⟩
      rw [Finset.subset_empty.mp hB]
      exact legal_up_empty hr
    · have hA1 : A = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun b hb => hpair b hb a ha⟩
      subst hA1
      exact (begins_single_iff hr).mpr (hA a (Finset.mem_singleton_self a))

/-- P3: the start complex of every class is the full simplex on its first letters. -/
theorem begins_iff_first_of_forward (h : ForwardCube S) {r : List Θ} (hr : IsRun S r)
    (A : Finset Θ) :
    (StartCube S A ∧ BeginsWith S r A) ↔ ∀ a ∈ A, ∃ y, Flips S r (a :: y) :=
  ⟨fun hb _ ha => (begins_single_iff hr).mp
      (begins_mono hr hb (Finset.singleton_subset_iff.mpr ha)),
    firstCube_of_forward h hr A⟩

/-- P4: under the forward cube axiom a class has one tail after each order of a legal start
cube that begins it. -/
theorem tail_unique (h : ForwardCube S) {A : Finset Θ} (hc : StartCube S A)
    {l₁ l₂ y₁ y₂ : List Θ} (h₁ : l₁.Nodup) (e₁ : l₁.toFinset = A) (h₂ : l₂.Nodup)
    (e₂ : l₂.toFinset = A) (hr : IsRun S (l₁ ++ y₁)) (hf : Flips S (l₁ ++ y₁) (l₂ ++ y₂)) :
    Flips (S.shift (up 0 A)) y₁ y₂ := by
  have hp : l₂.Perm l₁ := List.perm_of_nodup_nodup_toFinset_eq h₂ h₁ (e₂.trans e₁.symm)
  have h2 := startCube_perm_flips (y := y₂) hc hp h₂
    (fun x hx => by rw [← e₂]; exact List.mem_toFinset.mpr hx) (flips_isRun hr hf)
  have := flips_cancel_left h hr (hf.trans h2)
  rwa [vec_eq_up_zero h₁, e₁] at this

/-- Conversely, flips of tails give flips of the runs, for any two orders of the cube. -/
theorem flips_of_tail {A : Finset Θ} (hc : StartCube S A) {l₁ l₂ y₁ y₂ : List Θ}
    (h₁ : l₁.Nodup) (e₁ : l₁.toFinset = A) (h₂ : l₂.Nodup) (e₂ : l₂.toFinset = A)
    (hr : IsRun (S.shift (up 0 A)) y₁) (hf : Flips (S.shift (up 0 A)) y₁ y₂) :
    Flips S (l₁ ++ y₁) (l₂ ++ y₂) := by
  have hl₁ : IsRun S l₁ := isRun_of_startCube hc h₁ fun x hx => by
    rw [← e₁]; exact List.mem_toFinset.mpr hx
  have hv : vec l₁ = up 0 A := by rw [vec_eq_up_zero h₁, e₁]
  have h1 : Flips S (l₁ ++ y₁) (l₁ ++ y₂) := flips_append_left hl₁ (by rw [hv]; exact hf)
  have hr2 : IsRun S (l₁ ++ y₂) := isRun_append_iff.mpr ⟨hl₁, by
    rw [hv]; exact flips_isRun hr hf⟩
  exact h1.trans (startCube_perm_flips hc
    (List.perm_of_nodup_nodup_toFinset_eq h₁ h₂ (e₁.trans e₂.symm)) h₁
    (fun x hx => by rw [← e₁]; exact List.mem_toFinset.mpr hx) hr2)

open Classical in
/-- Hence the class by class source form, with no lattice and no Möbius function. -/
theorem J2Local_of_forward [Fintype Θ] (h : ForwardCube S) : J2Local S := by
  intro r hr hne
  set F := (Finset.univ : Finset Θ).filter fun a => ∃ y, Flips S r (a :: y)
  have e : (Finset.univ : Finset (Finset Θ)).filter
      (fun A => A.Nonempty ∧ StartCube S A ∧ BeginsWith S r A) = F.powerset.erase ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset, begins_iff_first_of_forward h hr, F, ← Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2 a ha⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a ha => (Finset.mem_filter.mp (h2 ha)).2⟩
  have hF : F.Nonempty := by
    obtain ⟨a, y, rfl⟩ : ∃ a y, r = a :: y := List.exists_cons_of_ne_nil hne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, ReflTransGen.refl⟩⟩
  rw [e]
  have hs := Finset.sum_powerset_neg_one_pow_card_of_nonempty hF
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset F)] at hs
  simp only [Finset.card_empty, pow_zero] at hs
  have : ∑ A ∈ F.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1) =
      -∑ A ∈ F.powerset.erase ∅, (-1 : ℤ) ^ A.card := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [this]
  linarith

end First

section Simplex

variable {α β : Type*} [LinearOrder α]

/-- The sign of deleting `a` from a face `A ∋ a`: `(-1) ^ (j - 1)` when `a` is the `j`-th smallest
element of `A`, that is `(-1)` to the number of elements of `A` below `a`. -/
def sgn (A : Finset α) (a : α) : ℤ := (-1) ^ (A.filter (· < a)).card

theorem sgn_erase_self (A : Finset α) (a : α) : sgn (A.erase a) a = sgn A a := by
  simp only [sgn, Finset.filter_erase]
  rw [Finset.erase_eq_of_notMem (by simp)]

theorem sgn_erase_of_lt {A : Finset α} {a b : α} (ha : a ∈ A) (h : a < b) :
    sgn (A.erase a) b = -sgn A b := by
  simp only [sgn, Finset.filter_erase]
  have hm : a ∈ A.filter (· < b) := Finset.mem_filter.mpr ⟨ha, h⟩
  rw [Finset.card_erase_of_mem hm]
  obtain ⟨n, hn⟩ : ∃ n, (A.filter (· < b)).card = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨a, hm⟩)).symm⟩
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

theorem sgn_erase_of_le {A : Finset α} {a b : α} (h : b ≤ a) : sgn (A.erase a) b = sgn A b := by
  simp only [sgn, Finset.filter_erase]
  rw [Finset.erase_eq_of_notMem (by simp [h])]

theorem sgn_insert_of_lt {A : Finset α} {a b : α} (ha : a ∉ A) (h : a < b) :
    sgn (insert a A) b = -sgn A b := by
  have := sgn_erase_of_lt (A := insert a A) (Finset.mem_insert_self a A) h
  rw [Finset.erase_insert ha] at this
  rw [this, neg_neg]

theorem sgn_of_le {A : Finset α} {b : α} (h : ∀ x ∈ A, b ≤ x) : sgn A b = 1 := by
  simp only [sgn]
  rw [Finset.filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (h x hx), Finset.card_empty,
    pow_zero]

/-- In a commutative group without `2`-torsion, an antisymmetric double sum over distinct pairs
vanishes. -/
theorem sum_erase_antisymm {ι M : Type*} [DecidableEq ι] [AddCommGroup M] (X : Finset ι)
    (G : ι → ι → M) (hG : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G b a = -G a b)
    (two : ∀ m : M, m + m = 0 → m = 0) : ∑ a ∈ X, ∑ b ∈ X.erase a, G a b = 0 := by
  apply two
  have e : ∀ a ∈ X, ∑ b ∈ X.erase a, G a b = ∑ b ∈ X, if b ≠ a then G a b else 0 := by
    intro a _
    rw [← Finset.sum_filter, Finset.filter_ne']
  rw [Finset.sum_congr rfl e]
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_cases hab : b = a
  · simp [hab]
  · rw [if_pos hab, if_pos (Ne.symm hab), hG b hb a ha hab, neg_add_cancel]

/-- Integer chains have no `2`-torsion. -/
theorem finsupp_two {γ : Type*} (m : γ →₀ ℤ) (h : m + m = 0) : m = 0 := by
  ext x
  have := congrArg (· x) h
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at this ⊢
  omega

/-- The boundary of the face `A` of the simplex labelled `k`: `∑_j (-1) ^ (j - 1) e_(A - a_j)`. -/
noncomputable def faceBd (p : β × Finset α) : β × Finset α →₀ ℤ :=
  ∑ a ∈ p.2, sgn p.2 a • Finsupp.single (p.1, p.2.erase a) 1

/-- The augmented boundary on a disjoint union of simplices, one for each label `k : β`; the
empty face sits in degree `0`. A single simplex is `β = Unit`. -/
noncomputable def sbd : (β × Finset α →₀ ℤ) →ₗ[ℤ] (β × Finset α →₀ ℤ) :=
  Finsupp.linearCombination ℤ faceBd

/-- The cone on the vertex `v k`: `e_A ↦ e_(A + v k)` if `v k ∉ A`, else `0`. -/
noncomputable def coneOn (v : β → α) (p : β × Finset α) : β × Finset α →₀ ℤ :=
  if v p.1 ∈ p.2 then 0 else Finsupp.single (p.1, insert (v p.1) p.2) 1

/-- The contraction with vertex `v k` on the simplex labelled `k`. -/
noncomputable def scon (v : β → α) : (β × Finset α →₀ ℤ) →ₗ[ℤ] (β × Finset α →₀ ℤ) :=
  Finsupp.linearCombination ℤ (coneOn v)

theorem sbd_single (p : β × Finset α) : sbd (Finsupp.single p 1) = faceBd p := by
  simp [sbd]

theorem scon_single (v : β → α) (p : β × Finset α) :
    scon v (Finsupp.single p 1) = coneOn v p := by
  simp [scon]

theorem sbd_faceBd (p : β × Finset α) : sbd (faceBd p) = 0 := by
  obtain ⟨k, A⟩ := p
  simp only [faceBd, map_sum, map_zsmul, sbd_single, Finset.smul_sum]
  have e : ∀ a ∈ A, ∑ b ∈ A.erase a, sgn A a • sgn (A.erase a) b •
      Finsupp.single (k, (A.erase a).erase b) (1 : ℤ) =
      ∑ b ∈ A.erase a, (sgn A a * sgn (A.erase a) b) •
        Finsupp.single (k, (A.erase a).erase b) (1 : ℤ) :=
    fun a _ => Finset.sum_congr rfl fun b _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl e]
  refine sum_erase_antisymm A _ (fun a ha b hb hab => ?_) (finsupp_two)
  rw [Finset.erase_right_comm, ← neg_smul]
  congr 1
  rcases lt_or_gt_of_ne hab with h | h
  · rw [sgn_erase_of_le h.le, sgn_erase_of_lt ha h]
    ring
  · rw [sgn_erase_of_le h.le, sgn_erase_of_lt hb h]
    ring

/-- The boundary squares to zero. -/
theorem sbd_sbd (z : β × Finset α →₀ ℤ) : sbd (sbd z) = 0 := by
  have : (sbd ∘ₗ sbd : (β × Finset α →₀ ℤ) →ₗ[ℤ] _) = 0 := by
    refine Finsupp.lhom_ext fun p c => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← mul_one c, ← smul_eq_mul,
      ← Finsupp.smul_single, map_zsmul, map_zsmul, sbd_single, sbd_faceBd, smul_zero]
  exact LinearMap.congr_fun this z

/-- The contraction identity on one face whose elements lie above its cone vertex. -/
theorem sbd_scon_single (v : β → α) (p : β × Finset α) (hp : ∀ x ∈ p.2, v p.1 ≤ x) :
    sbd (scon v (Finsupp.single p 1)) + scon v (sbd (Finsupp.single p 1)) =
      Finsupp.single p 1 := by
  obtain ⟨k, A⟩ := p
  rw [scon_single, sbd_single]
  simp only [faceBd, map_sum, map_zsmul, scon_single, coneOn]
  by_cases hv : v k ∈ A
  · rw [if_pos hv, map_zero, zero_add, ← Finset.add_sum_erase A _ hv,
      if_neg (Finset.notMem_erase (v k) A)]
    rw [Finset.sum_eq_zero fun a ha => by
      rw [if_pos (Finset.mem_erase.mpr ⟨fun e => Finset.ne_of_mem_erase ha e.symm, hv⟩),
        smul_zero]]
    rw [add_zero, Finset.insert_erase hv, sgn_of_le hp, one_smul]
  · rw [if_neg hv, sbd_single]
    simp only [faceBd]
    rw [Finset.sum_insert hv, Finset.erase_insert hv]
    have hvA : ∀ x ∈ A, v k < x := fun x hx =>
      lt_of_le_of_ne (hp x hx) fun e => hv (e ▸ hx)
    rw [sgn_of_le (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact hp x hx), one_smul, add_assoc, add_eq_left, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hav : a ≠ v k := fun e => hv (e ▸ ha)
    rw [if_neg (fun h => hv (Finset.mem_of_mem_erase h)), sgn_insert_of_lt hv (hvA a ha),
      Finset.erase_insert_of_ne (Ne.symm hav), neg_smul, neg_add_cancel]

/-- The contraction identity on chains whose faces lie above their cone vertices. -/
theorem sbd_scon (v : β → α) (z : β × Finset α →₀ ℤ) (hz : ∀ p ∈ z.support, ∀ x ∈ p.2, v p.1 ≤ x) :
    sbd (scon v z) + scon v (sbd z) = z := by
  conv_rhs => rw [← Finsupp.sum_single z]
  conv_lhs => rw [← Finsupp.sum_single z]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_one (z p), ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, ← smul_add, sbd_scon_single v p (hz p hp)]

/-- Chains on the faces of the simplices on `F k`. -/
def faces (F : β → Finset α) : Submodule ℤ (β × Finset α →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {p | p.2 ⊆ F p.1}

omit [LinearOrder α] in
theorem mem_faces_iff (F : β → Finset α) (z : β × Finset α →₀ ℤ) :
    z ∈ faces F ↔ ∀ p ∈ z.support, p.2 ⊆ F p.1 := by
  simp only [faces, Finsupp.mem_supported]
  exact ⟨fun h p hp => h hp, fun h p hp => h p hp⟩

omit [LinearOrder α] in
/-- A linear map that sends every face of the simplices on `F` into their chains preserves them. -/
theorem map_mem_faces (F : β → Finset α) {z : β × Finset α →₀ ℤ}
    (g : (β × Finset α →₀ ℤ) →ₗ[ℤ] (β × Finset α →₀ ℤ))
    (hg : ∀ p : β × Finset α, p.2 ⊆ F p.1 → g (Finsupp.single p 1) ∈ faces F)
    (hz : z ∈ faces F) : g z ∈ faces F := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← mul_one (z p), ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul]
  exact Submodule.smul_mem _ _ (hg p ((mem_faces_iff F z).mp hz p hp))

theorem sbd_mem_faces (F : β → Finset α) {z : β × Finset α →₀ ℤ} (hz : z ∈ faces F) :
    sbd z ∈ faces F := by
  refine map_mem_faces F sbd (fun p hp => ?_) hz
  rw [sbd_single, faceBd]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℤ _ ((Finset.erase_subset a p.2).trans hp)

theorem scon_mem_faces (F : β → Finset α) (v : β → α) (hv : ∀ k, v k ∈ F k)
    {z : β × Finset α →₀ ℤ} (hz : z ∈ faces F) : scon v z ∈ faces F := by
  refine map_mem_faces F (scon v) (fun p hp => ?_) hz
  rw [scon_single, coneOn]
  split_ifs
  · exact Submodule.zero_mem _
  · exact Finsupp.single_mem_supported ℤ _ (Finset.insert_subset (hv p.1) hp)

/-- On chains of the simplices on `F k`, with `v k` the least vertex of `F k`, the cone is a
contracting homotopy: `∂ h + h ∂ = id`. -/
theorem sbd_scon_faces (F : β → Finset α) (v : β → α) (hv : ∀ k, ∀ x ∈ F k, v k ≤ x)
    {z : β × Finset α →₀ ℤ} (hz : z ∈ faces F) : sbd (scon v z) + scon v (sbd z) = z :=
  sbd_scon v z fun p hp x hx => hv p.1 x ((mem_faces_iff F z).mp hz p hp hx)

/-- The simplex on a nonempty `F`, the case `β = Unit`: with `v` the least vertex,
`∂ h + h ∂ = id` on chains supported in `F.powerset`. -/
theorem simplex_contract (F : Finset α) (hF : F.Nonempty) {z : Unit × Finset α →₀ ℤ}
    (hz : z ∈ faces fun _ => F) :
    sbd (scon (fun _ => F.min' hF) z) + scon (fun _ => F.min' hF) (sbd z) = z :=
  sbd_scon_faces _ _ (fun _ x hx => Finset.min'_le F x hx) hz

/-- Hence the augmented chain complex of a nonempty simplex is exact over `ℤ`. -/
theorem simplex_exact (F : Finset α) (hF : F.Nonempty) {z : Unit × Finset α →₀ ℤ}
    (hz : z ∈ faces fun _ => F) (h0 : sbd z = 0) :
    ∃ w ∈ faces (fun _ => F), sbd w = z := by
  refine ⟨scon (fun _ => F.min' hF) z,
    scon_mem_faces _ _ (fun _ => Finset.min'_mem F hF) hz, ?_⟩
  have := simplex_contract F hF hz
  rwa [h0, map_zero, add_zero] at this

end Simplex

/-! ## The Koszul complex `K(0, t)` -/

section Koszul

variable {Θ : Type*} [LinearOrder Θ] {S : VSys Θ} {t : Θ → ℕ}

theorem up_erase_add {A : Finset Θ} {a : Θ} (ha : a ∈ A) :
    up 0 (A.erase a) + vec [a] = up 0 A := by
  funext i
  simp only [up, vec, Pi.add_apply, Pi.zero_apply, Finset.mem_erase, List.count_singleton]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · simp [hi, Ne.symm hi]

theorem down_erase {A : Finset Θ} {a : Θ} (ha : a ∈ A) (hp : 0 < t a) :
    vec [a] + down t A = down t (A.erase a) := by
  funext i
  simp only [down, vec, Pi.add_apply, Finset.mem_erase, List.count_singleton]
  by_cases hi : i = a
  · subst hi; simp only [ha, if_true, beq_self_eq_true, ne_eq, not_true_eq_false, false_and,
      if_false]; omega
  · simp [hi, Ne.symm hi]

/-- Prepending a step: a run seen from `x + e a` gives a run seen from a legal `x`. -/
theorem isRun_cons_shift {x : Θ → ℕ} {a : Θ} {y : List Θ} (hx : S.legal x)
    (hy : IsRun (S.shift (x + vec [a])) y) : IsRun (S.shift x) (a :: y) := by
  have h1 : IsRun (S.shift x) [a] := by
    intro u hu
    simp [List.inits] at hu
    rcases hu with rfl | rfl
    · show S.legal (x + vec [])
      rwa [vec_nil, add_zero]
    · have := hy [] (by simp)
      show S.legal (x + vec [a])
      simpa [VSys.shift, vec_nil] using this
  exact (isRun_append_iff (z := [a]) (u := y)).mpr ⟨h1, by rw [shift_shift]; exact hy⟩

/-- Prepending a step to a run seen from `x' = x + e a`. -/
def consRun {x x' t' t'' : Θ → ℕ} {a : Θ} (hx : S.legal x) (hx' : x + vec [a] = x')
    (ht : vec [a] + t' = t'') (y : RunsTo (S.shift x') t') : RunsTo (S.shift x) t'' :=
  ⟨a :: y.1, isRun_cons_shift hx (by rw [hx']; exact y.2.1), by rw [vec_cons, y.2.2, ht]⟩

/-- Prepending a step, on classes. -/
def consClass {x x' t' t'' : Θ → ℕ} {a : Θ} (hx : S.legal x) (hx' : x + vec [a] = x')
    (ht : vec [a] + t' = t'') : Class (S.shift x') t' → Class (S.shift x) t'' :=
  Quot.lift (fun y => Quot.mk _ (consRun hx hx' ht y)) fun y₁ y₂ hf =>
    Quot.sound (flip_append_left (z := [a]) (u := y₁.1) (v := y₂.1)
      (isRun_of_prefix (r := a :: y₁.1) (consRun hx hx' ht y₁).2.1 (List.prefix_append [a] y₁.1))
      (by rw [shift_shift, hx']; exact hf))

/-- A basis pair `(A, d)` of `K(0, t)`: a legal start cube `A`, `t` positive on `A`, and a class
`d` from `1_A` to `t`. Its position is `|A|`. -/
structure KCell (S : VSys Θ) (t : Θ → ℕ) where
  A : Finset Θ
  cube : StartCube S A
  pos : ∀ i ∈ A, 0 < t i
  d : Class (S.shift (up 0 A)) (down t A)

/-- The face `(A - a, a d)` of a cell, for `a ∈ A`. -/
def KCell.face (b : KCell S t) (a : Θ) : KCell S t :=
  if ha : a ∈ b.A then
    ⟨b.A.erase a, fun B hB => b.cube B (hB.trans (Finset.erase_subset a b.A)),
      fun i hi => b.pos i (Finset.mem_of_mem_erase hi),
      consClass (b.cube _ (Finset.erase_subset a b.A)) (up_erase_add ha)
        (down_erase ha (b.pos a ha)) b.d⟩
  else b

theorem KCell.face_A (b : KCell S t) {a : Θ} (ha : a ∈ b.A) : (b.face a).A = b.A.erase a := by
  simp [KCell.face, ha]

/-- The differential lowers the position by one. -/
theorem KCell.card_face (b : KCell S t) {a : Θ} (ha : a ∈ b.A) :
    (b.face a).A.card + 1 = b.A.card := by
  rw [b.face_A ha, Finset.card_erase_add_one ha]

/-- The face of a cell with a representative tail `y`: the tail `a :: y`. -/
theorem KCell.face_mk {A : Finset Θ} (hc : StartCube S A) (hp : ∀ i ∈ A, 0 < t i)
    (y : RunsTo (S.shift (up 0 A)) (down t A)) {a : Θ} (ha : a ∈ A) :
    (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t).face a =
      ⟨A.erase a, fun B hB => hc B (hB.trans (Finset.erase_subset a A)),
        fun i hi => hp i (Finset.mem_of_mem_erase hi),
        Quot.mk _ (consRun (hc _ (Finset.erase_subset a A)) (up_erase_add ha)
          (down_erase ha (hp a ha)) y)⟩ :=
  dif_pos ha

/-- The boundary of a cell: `∂(A, d) = ∑_j (-1) ^ (j - 1) (A - a_j, a_j d)`. -/
noncomputable def cellBd (b : KCell S t) : KCell S t →₀ ℤ :=
  ∑ a ∈ b.A, sgn b.A a • Finsupp.single (b.face a) 1

/-- The differential of `K(0, t)` over `ℤ`. -/
noncomputable def kbd : (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ) :=
  Finsupp.linearCombination ℤ cellBd

theorem kbd_single (b : KCell S t) : kbd (Finsupp.single b 1) = cellBd b := by
  simp [kbd]

/-- The composite `q(0, A) d`, a class from `0` to `t`. -/
noncomputable def KCell.comp (b : KCell S t) : Class S t := startUp b.cube b.pos b.d

theorem nodup_erase_append (A : Finset Θ) (a : Θ) : ((A.erase a).toList ++ [a]).Nodup := by
  rw [List.nodup_append]
  refine ⟨Finset.nodup_toList _, List.nodup_singleton a, fun x hx y hy => ?_⟩
  rw [List.mem_singleton] at hy
  rw [hy]
  intro e
  rw [e] at hx
  exact Finset.notMem_erase a A (Finset.mem_toList.mp hx)

theorem toFinset_erase_append {A : Finset Θ} {a : Θ} (ha : a ∈ A) :
    ((A.erase a).toList ++ [a]).toFinset = A := by
  ext x
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_toList,
    Finset.mem_erase, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton]
  constructor
  · rintro (⟨-, h⟩ | rfl)
    · exact h
    · exact ha
  · intro hx
    by_cases hxa : x = a
    · exact Or.inr hxa
    · exact Or.inl ⟨hxa, hx⟩

/-- P5: a face has the composite of its cell. -/
theorem KCell.comp_face (b : KCell S t) {a : Θ} (ha : a ∈ b.A) : (b.face a).comp = b.comp := by
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at ha
  rw [KCell.face_mk hc hp y ha]
  refine (mk_eq_iff (S := S) (t := t)).mpr ?_
  show Flips S ((A.erase a).toList ++ a :: y.1) (A.toList ++ y.1)
  have hrun : IsRun S (((A.erase a).toList ++ [a]) ++ y.1) := by
    rw [List.append_assoc]
    exact (startRun (fun B hB => hc B (hB.trans (Finset.erase_subset a A)))
      (fun i hi => hp i (Finset.mem_of_mem_erase hi))
      (consRun (hc _ (Finset.erase_subset a A)) (up_erase_add ha) (down_erase ha (hp a ha))
        y)).2.1
  have hperm : ((A.erase a).toList ++ [a]).Perm A.toList :=
    List.perm_of_nodup_nodup_toFinset_eq (nodup_erase_append A a) (Finset.nodup_toList A)
      (by rw [toFinset_erase_append ha, Finset.toList_toFinset])
  have := startCube_perm_flips hc hperm (nodup_erase_append A a)
    (fun x hx => by rw [← toFinset_erase_append ha]; exact List.mem_toFinset.mpr hx) hrun
  simpa using this

/-- Two cells with the same cube whose tails have flip-related representatives are equal. -/
theorem KCell.eq_of_flips {A A' : Finset Θ} (h : A = A') (hc : StartCube S A)
    (hc' : StartCube S A') (hp : ∀ i ∈ A, 0 < t i) (hp' : ∀ i ∈ A', 0 < t i)
    (y : RunsTo (S.shift (up 0 A)) (down t A)) (y' : RunsTo (S.shift (up 0 A')) (down t A'))
    (hf : Flips (S.shift (up 0 A)) y.1 y'.1) :
    (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t) = ⟨A', hc', hp', Quot.mk _ y'⟩ := by
  subst h
  rw [mk_eq_iff.mpr hf]

theorem isRun_cons_cons {B : Finset Θ} (hc : StartCube S B) {a a' : Θ} (ha : a ∈ B)
    (ha' : a' ∈ B.erase a) {y : List Θ} (hy : IsRun (S.shift (up 0 B)) y) :
    IsRun (S.shift (up 0 ((B.erase a).erase a'))) (a' :: a :: y) := by
  have h1 : IsRun (S.shift (up 0 (B.erase a))) (a :: y) :=
    isRun_cons_shift (hc _ (Finset.erase_subset a B)) (by rw [up_erase_add ha]; exact hy)
  exact isRun_cons_shift (hc _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    (by rw [up_erase_add ha']; exact h1)

/-- Two faces commute: `(A - a - a', a' a d) = (A - a' - a, a a' d)`, one flip apart. -/
theorem KCell.face_face (b : KCell S t) {a a' : Θ} (ha : a ∈ b.A) (ha' : a' ∈ b.A)
    (hne : a ≠ a') : (b.face a).face a' = (b.face a').face a := by
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at ha ha'
  have h1 : a' ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, ha'⟩
  have h2 : a ∈ A.erase a' := Finset.mem_erase.mpr ⟨hne, ha⟩
  rw [KCell.face_mk hc hp y ha, KCell.face_mk hc hp y ha', KCell.face_mk _ _ _ h1,
    KCell.face_mk _ _ _ h2]
  refine KCell.eq_of_flips Finset.erase_right_comm _ _ _ _ _ _ ?_
  refine ReflTransGen.single (Flip.mk [] y.1 a' a (Ne.symm hne) ?_ ?_)
  · exact isRun_cons_cons hc ha h1 y.2.1
  · have := isRun_cons_cons hc ha' h2 y.2.1
    rwa [Finset.erase_right_comm] at this

theorem kbd_cellBd (b : KCell S t) : kbd (cellBd b) = 0 := by
  rw [cellBd]
  simp only [map_sum, map_zsmul, kbd_single]
  have e : ∀ a ∈ b.A, sgn b.A a • cellBd (b.face a) = ∑ a' ∈ b.A.erase a,
      (sgn b.A a * sgn (b.A.erase a) a') • Finsupp.single ((b.face a).face a') (1 : ℤ) := by
    intro a ha
    rw [cellBd, KCell.face_A b ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl e]
  refine sum_erase_antisymm b.A _ (fun a ha a' ha' hne => ?_) finsupp_two
  rw [KCell.face_face b ha' ha (Ne.symm hne), ← neg_smul]
  congr 1
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sgn_erase_of_le h.le, sgn_erase_of_lt ha h]; ring
  · rw [sgn_erase_of_le h.le, sgn_erase_of_lt ha' h]; ring

/-- The boundary squares to zero. -/
theorem kbd_kbd (z : KCell S t →₀ ℤ) : kbd (kbd z) = 0 := by
  have : (kbd ∘ₗ kbd : (KCell S t →₀ ℤ) →ₗ[ℤ] _) = 0 := by
    refine Finsupp.lhom_ext fun b c => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← mul_one c, ← smul_eq_mul,
      ← Finsupp.smul_single, map_zsmul, map_zsmul, kbd_single, kbd_cellBd, smul_zero]
  exact LinearMap.congr_fun this z

/-! ### Splitting by the composite -/

theorem support_cellBd (b : KCell S t) {b' : KCell S t} (h : b' ∈ (cellBd b).support) :
    b'.comp = b.comp := by
  classical
  have h' : b' ∈ (∑ a ∈ b.A, sgn b.A a • Finsupp.single (b.face a) (1 : ℤ)).support := h
  have hs := Finsupp.support_finsetSum h'
  obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.mp hs
  have := Finsupp.support_smul hb'
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at this
  rw [this, KCell.comp_face b ha]

/-- The chains of `K(0, t)` whose cells have composite `κ`. -/
def summand (κ : Class S t) : Submodule ℤ (KCell S t →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {b | b.comp = κ}

/-- P5: the differential preserves the composite, so each class spans a subcomplex. -/
theorem kbd_mem_summand (κ : Class S t) {z : KCell S t →₀ ℤ} (hz : z ∈ summand κ) :
    kbd z ∈ summand κ := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, kbd_single]
  refine Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).mpr fun b' hb' => ?_)
  have h1 : b.comp = κ := (Finsupp.mem_supported _ _).mp hz hb
  show b'.comp = κ
  rw [support_cellBd b hb', h1]

open Classical in
/-- P5: `K(0, t)` is the direct sum of the subcomplexes of the classes: the differential
commutes with the projection to each of them. -/
theorem kbd_filter (κ : Class S t) (z : KCell S t →₀ ℤ) :
    kbd (z.filter fun b => b.comp = κ) = (kbd z).filter fun b => b.comp = κ := by
  induction z using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add z w hz hw => rw [Finsupp.filter_add, map_add, hz, hw, map_add, Finsupp.filter_add]
  | single b c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, kbd_single]
    by_cases hb : b.comp = κ
    · rw [Finsupp.filter_smul, Finsupp.filter_single_of_pos (fun b : KCell S t => b.comp = κ) hb,
        map_zsmul, kbd_single,
        Finsupp.filter_smul, (Finsupp.filter_eq_self_iff _ _).mpr fun b' hb' =>
          (support_cellBd b (Finsupp.mem_support_iff.mpr hb')).trans hb]
    · rw [Finsupp.filter_smul, Finsupp.filter_single_of_neg (fun b : KCell S t => b.comp = κ) hb,
        smul_zero, map_zero,
        Finsupp.filter_smul, (Finsupp.filter_eq_zero_iff _ _).mpr fun b' hb' => ?_, smul_zero]
      by_contra hne
      exact hb ((support_cellBd b (Finsupp.mem_support_iff.mpr hne)).symm.trans hb')

/-! ### The summands are simplices -/

/-- A cell as its composite and its cube. -/
noncomputable def KCell.key (b : KCell S t) : Class S t × Finset Θ := (b.comp, b.A)

/-- P6, the chain map: sending a cell to its composite and its cube carries the differential of
`K(0, t)` to the boundary of the simplices indexed by the classes. No axiom. -/
theorem kbd_key (z : KCell S t →₀ ℤ) :
    Finsupp.mapDomain KCell.key (kbd z) = sbd (Finsupp.mapDomain KCell.key z) := by
  have : (Finsupp.lmapDomain ℤ ℤ KCell.key ∘ₗ kbd : (KCell S t →₀ ℤ) →ₗ[ℤ] _) =
      sbd ∘ₗ Finsupp.lmapDomain ℤ ℤ KCell.key := by
    refine Finsupp.lhom_ext fun b c => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mul_one c, ← smul_eq_mul,
      ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul, map_zsmul, kbd_single,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      sbd_single, cellBd, faceBd]
    congr 1
    rw [← Finsupp.lmapDomain_apply ℤ ℤ, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [KCell.key, KCell.comp_face b ha, KCell.face_A b ha]
  exact LinearMap.congr_fun this z

/-- Under the forward cube axiom, putting a legal start cube in front is injective (prefix
cancellation, F1). -/
theorem startUp_injective_of_forward (h : ForwardCube S) {A : Finset Θ} (hc : StartCube S A)
    (hpos : ∀ i ∈ A, 0 < t i) : Function.Injective (startUp hc hpos) := by
  intro x y hxy
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      have h1 : Flips S (A.toList ++ a.1) (A.toList ++ b.1) := mk_eq_iff.mp hxy
      have h2 := flips_cancel_left h (startRun hc hpos a).2.1 h1
      rw [vec_toList] at h2
      exact mk_eq_iff.mpr h2

/-- P4 on cells: under the forward cube axiom a cell is fixed by its composite and its cube. -/
theorem key_injective (h : ForwardCube S) : Function.Injective (KCell.key (S := S) (t := t)) := by
  rintro ⟨A, hc, hp, d⟩ ⟨A', hc', hp', d'⟩ hk
  simp only [KCell.key, Prod.mk.injEq] at hk
  obtain ⟨h1, rfl⟩ := hk
  simp only [KCell.comp] at h1
  rw [startUp_injective_of_forward h hc hp h1]

open Classical in
/-- The first letters `F(κ)` of a class. -/
noncomputable def firsts (κ : Class S t) : Finset Θ :=
  (Quot.out κ).1.toFinset.filter fun a => ∃ y, Flips S (Quot.out κ).1 (a :: y)

theorem mem_firsts {κ : Class S t} {a : Θ} :
    a ∈ firsts κ ↔ ∃ y, Flips S (Quot.out κ).1 (a :: y) := by
  classical
  simp only [firsts, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨y, hy⟩
  exact (perm_of_vec (flips_vec hy)).symm.subset (List.mem_cons_self ..)

/-- The cube of a cell is a set of first letters of its composite. No axiom. -/
theorem KCell.A_subset_firsts (b : KCell S t) : b.A ⊆ firsts b.comp := by
  intro a ha
  have hb := beginsWith_startUp b.cube b.pos b.d
  exact mem_firsts.mpr (beginsWith_single_iff.mp
    (beginsWith_mono (Quot.out b.comp).2.1 b.cube hb (Finset.singleton_subset_iff.mpr ha)))

/-- F7 on cells: under the forward cube axiom every set of first letters of a class is the cube
of a cell with that composite. -/
theorem exists_key (h : ForwardCube S) (κ : Class S t) {A : Finset Θ} (hA : A ⊆ firsts κ) :
    ∃ b : KCell S t, b.key = (κ, A) := by
  obtain ⟨hc, hb⟩ := firstCube_of_forward h (Quot.out κ).2.1 A fun a ha => mem_firsts.mp (hA ha)
  have hpos : ∀ i ∈ A, 0 < t i := by
    have := beginsWith_pos hb
    rwa [(Quot.out κ).2.2] at this
  obtain ⟨d, hd⟩ := startUp_surj hc hpos κ hb
  exact ⟨⟨A, hc, hpos, d⟩, by simp [KCell.key, KCell.comp, hd]⟩

/-- P6: under the forward cube axiom the cells are exactly the faces of the simplices on the
first letters of the classes. -/
theorem range_key (h : ForwardCube S) :
    Set.range (KCell.key (S := S) (t := t)) = {p | p.2 ⊆ firsts p.1} := by
  ext ⟨κ, A⟩
  constructor
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact b.A_subset_firsts
  · intro hA
    exact exists_key h κ hA

/-- A class to `t ≠ 0` has a first letter. -/
theorem firsts_nonempty (ht : t ≠ 0) (κ : Class S t) : (firsts κ).Nonempty := by
  have hne : (Quot.out κ).1 ≠ [] := by
    intro h0
    apply ht
    rw [← (Quot.out κ).2.2, h0, vec_nil]
  obtain ⟨a, y, hay⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨a, mem_firsts.mpr ⟨y, by rw [hay]⟩⟩

theorem mem_faces_key (z : KCell S t →₀ ℤ) :
    Finsupp.mapDomain KCell.key z ∈ faces (firsts (S := S) (t := t)) := by
  classical
  refine (mem_faces_iff _ _).mpr fun p hp => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
  exact b.A_subset_firsts

/-- The least first letter of a class, the cone vertex. -/
noncomputable def vertex (ht : t ≠ 0) (κ : Class S t) : Θ :=
  (firsts κ).min' (firsts_nonempty ht κ)

/-- Statement T at the origin over `ℤ`, with an explicit homotopy (N4): under the forward cube
axiom, for `t ≠ 0` the complex `K(0, t)` is contractible. The homotopy is the cone on the least
first letter, `h(A, d) = (A + v, d')` with `d'` the tail after `A + v` if `v ∉ A`, else `0`. -/
theorem koszul_contractible (h : ForwardCube S) (ht : t ≠ 0) :
    ∃ H : (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ), ∀ z, kbd (H z) + H (kbd z) = z := by
  have hinj := key_injective (S := S) (t := t) h
  set v := vertex (S := S) ht
  have hv : ∀ κ, ∀ x ∈ firsts κ, v κ ≤ x := fun κ x hx => Finset.min'_le _ x hx
  have hv' : ∀ κ, v κ ∈ firsts κ := fun κ => Finset.min'_mem _ _
  have back : ∀ w ∈ faces (firsts (S := S) (t := t)),
      Finsupp.mapDomain KCell.key (Finsupp.lcomapDomain (R := ℤ) KCell.key hinj w) = w :=
    fun w hw => Finsupp.mapDomain_comapDomain _ hinj w (by
      rw [range_key h]; exact (Finsupp.mem_supported _ _).mp hw)
  refine ⟨Finsupp.lcomapDomain KCell.key hinj ∘ₗ scon v ∘ₗ Finsupp.lmapDomain ℤ ℤ KCell.key,
    fun z => Finsupp.mapDomain_injective hinj ?_⟩
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  rw [Finsupp.mapDomain_add, kbd_key, back _ (scon_mem_faces _ _ hv' (mem_faces_key z)),
    back _ (scon_mem_faces _ _ hv' (mem_faces_key _)), kbd_key]
  exact sbd_scon_faces _ _ hv (mem_faces_key z)

/-- Statement T at the origin: under the forward cube axiom, for `t ≠ 0` every cycle of
`K(0, t)` over `ℤ` is a boundary. -/
theorem koszul_exact (h : ForwardCube S) (ht : t ≠ 0) {z : KCell S t →₀ ℤ} (hz : kbd z = 0) :
    ∃ w, kbd w = z := by
  obtain ⟨H, hH⟩ := koszul_contractible h ht
  refine ⟨H z, ?_⟩
  have := hH z
  rwa [hz, map_zero, add_zero] at this

/-- Statement T at every base: with the axiom at every legal point, `K(x, x + t)`, which is
`K(0, t)` of the system seen from `x`, is exact over `ℤ` for every legal `x` and `t ≠ 0`. -/
theorem koszul_exact_at (h : ∀ x, S.legal x → ForwardCube (S.shift x)) {x : Θ → ℕ}
    (hx : S.legal x) (ht : t ≠ 0) {z : KCell (S.shift x) t →₀ ℤ} (hz : kbd z = 0) :
    ∃ w, kbd w = z :=
  koszul_exact (h x hx) ht hz

end Koszul

/-! ## The Koszul dual, combinatorially -/

section Dual

variable {Θ : Type*} [LinearOrder Θ] (S : VSys Θ)

/-- `(x, A)` is a legal cube: `x + 1_D` is legal for every `D ⊆ A`. At `x = 0` this is
`StartCube S A`. -/
def LegalCube (x : Θ → ℕ) (A : Finset Θ) : Prop := ∀ B ⊆ A, S.legal (up x B)

/-- `invCount(A, B) = #{(a, b) ∈ A × B : a > b}`. -/
def invCount (A B : Finset Θ) : ℕ := ∑ a ∈ A, (B.filter (· < a)).card

open Classical in
/-- The structure constant of the signed cube algebra `D`: `ω(x, A) ω(x + 1_A, B) =
(-1) ^ invCount(A, B) ω(x, A ∪ B)` when `A` and `B` are disjoint and `(x, A ∪ B)` is a legal cube;
every other product of basis elements is `0`. -/
noncomputable def dcoef (p q : (Θ → ℕ) × Finset Θ) : ℤ :=
  if q.1 = up p.1 p.2 ∧ Disjoint p.2 q.2 ∧ LegalCube S p.1 (p.2 ∪ q.2) then
    (-1) ^ invCount p.2 q.2 else 0

/-- The basis element that a product of basis elements is a multiple of. -/
def dprod (p q : (Θ → ℕ) × Finset Θ) : (Θ → ℕ) × Finset Θ := (p.1, p.2 ∪ q.2)

variable {S}

theorem up_union {x : Θ → ℕ} {A B : Finset Θ} (h : Disjoint A B) :
    up x (A ∪ B) = up (up x A) B := by
  funext i
  simp only [up, Finset.mem_union]
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.mp h hA
    simp [hA, hB]
  · simp [hA]

theorem invCount_union_left {A B C : Finset Θ} (h : Disjoint A B) :
    invCount (A ∪ B) C = invCount A C + invCount B C :=
  Finset.sum_union h

theorem invCount_union_right {A B C : Finset Θ} (h : Disjoint B C) :
    invCount A (B ∪ C) = invCount A B + invCount A C := by
  simp only [invCount, ← Finset.sum_add_distrib, Finset.filter_union]
  exact Finset.sum_congr rfl fun a _ => Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h)

theorem legalCube_mono {x : Θ → ℕ} {A B : Finset Θ} (h : LegalCube S x A) (hB : B ⊆ A) :
    LegalCube S x B := fun C hC => h C (hC.trans hB)

/-- The part of a legal cube above its face `A`. -/
theorem legalCube_shift {x : Θ → ℕ} {A B : Finset Θ} (hd : Disjoint A B)
    (h : LegalCube S x (A ∪ B)) : LegalCube S (up x A) B := fun C hC => by
  rw [← up_union (Finset.disjoint_of_subset_right hC hd)]
  exact h _ (Finset.union_subset_union (Finset.Subset.refl _) hC)

/-- Associativity of `D` on basis elements. -/
theorem dcoef_assoc (p q r : (Θ → ℕ) × Finset Θ) :
    dcoef S p q * dcoef S (dprod p q) r = dcoef S q r * dcoef S p (dprod q r) := by
  classical
  obtain ⟨x, A⟩ := p
  obtain ⟨y, B⟩ := q
  obtain ⟨z, C⟩ := r
  simp only [dcoef, dprod]
  by_cases hL : (y = up x A ∧ Disjoint A B ∧ LegalCube S x (A ∪ B)) ∧
      (z = up x (A ∪ B) ∧ Disjoint (A ∪ B) C ∧ LegalCube S x (A ∪ B ∪ C))
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hL
    have hBC : Disjoint B C := Finset.disjoint_of_subset_left Finset.subset_union_right h5
    have hAC : Disjoint A C := Finset.disjoint_of_subset_left Finset.subset_union_left h5
    have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨h2, hAC⟩
    rw [if_pos ⟨h1, h2, h3⟩, if_pos ⟨h4, h5, h6⟩,
      if_pos ⟨by rw [h4, h1, up_union h2], hBC, by
        rw [h1]; exact legalCube_shift hABC (by rwa [← Finset.union_assoc])⟩,
      if_pos ⟨h1, hABC, by rwa [← Finset.union_assoc]⟩, ← pow_add, ← pow_add,
      invCount_union_left h2, invCount_union_right hBC]
    congr 1
    ring
  · have e0 : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℤ), ¬(P ∧ Q) →
        (if P then a else 0) * (if Q then b else 0) = 0 := by
      intro P Q _ _ a b h
      by_cases hP : P
      · rw [if_neg (fun hQ => h ⟨hP, hQ⟩), mul_zero]
      · rw [if_neg hP, zero_mul]
    have hR : ¬((z = up y B ∧ Disjoint B C ∧ LegalCube S y (B ∪ C)) ∧
        (y = up x A ∧ Disjoint A (B ∪ C) ∧ LegalCube S x (A ∪ (B ∪ C)))) := by
      rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      have hAB : Disjoint A B := Finset.disjoint_of_subset_right Finset.subset_union_left h5
      have hAC : Disjoint A C := Finset.disjoint_of_subset_right Finset.subset_union_right h5
      exact hL ⟨⟨h4, hAB, legalCube_mono h6 (Finset.union_subset_union (Finset.Subset.refl _)
          Finset.subset_union_left)⟩,
        by rw [h1, h4, up_union hAB], Finset.disjoint_union_left.mpr ⟨hAC, h2⟩,
        by rwa [Finset.union_assoc]⟩
    rw [e0 _ _ _ _ hL, e0 _ _ _ _ hR]

theorem dprod_assoc (p q r : (Θ → ℕ) × Finset Θ) :
    dprod (dprod p q) r = dprod p (dprod q r) := by
  simp [dprod, Finset.union_assoc]

variable (S) in
/-- The product of `D`, defined on chains over all pairs; it vanishes off legal cubes
(`dmul_mem_dLegal`). -/
noncomputable def dmul :
    ((Θ → ℕ) × Finset Θ →₀ ℤ) →ₗ[ℤ] ((Θ → ℕ) × Finset Θ →₀ ℤ) →ₗ[ℤ] ((Θ → ℕ) × Finset Θ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p =>
    Finsupp.linearCombination ℤ fun q => dcoef S p q • Finsupp.single (dprod p q) 1

theorem dmul_single (p q : (Θ → ℕ) × Finset Θ) (a b : ℤ) :
    dmul S (Finsupp.single p a) (Finsupp.single q b) =
      (a * b * dcoef S p q) • Finsupp.single (dprod p q) 1 := by
  simp [dmul, mul_assoc]

/-- `D` is associative. -/
theorem dmul_assoc (z w u : (Θ → ℕ) × Finset Θ →₀ ℤ) :
    dmul S (dmul S z w) u = dmul S z (dmul S w u) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | single p a =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
    | single q b =>
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, hu, hu']
      | single r c =>
        rw [dmul_single, map_zsmul, LinearMap.smul_apply, dmul_single, dmul_single, map_zsmul,
          dmul_single, smul_smul, smul_smul, dprod_assoc]
        congr 1
        linear_combination (a * b * c) * dcoef_assoc (S := S) p q r

/-- The vertices `ω(x, ∅)` are left units on the legal cubes at `x`. -/
theorem dmul_unit_left {x : Θ → ℕ} {A : Finset Θ} (h : LegalCube S x A) :
    dmul S (Finsupp.single (x, ∅) 1) (Finsupp.single (x, A) 1) = Finsupp.single (x, A) 1 := by
  classical
  rw [dmul_single, dcoef, if_pos ⟨by funext i; simp [up], Finset.disjoint_empty_left _,
    by rwa [Finset.empty_union]⟩]
  simp [invCount, dprod]

/-- The vertices `ω(x + 1_A, ∅)` are right units on the legal cubes at `x`. -/
theorem dmul_unit_right {x : Θ → ℕ} {A : Finset Θ} (h : LegalCube S x A) :
    dmul S (Finsupp.single (x, A) 1) (Finsupp.single (up x A, ∅) 1) =
      Finsupp.single (x, A) 1 := by
  classical
  rw [dmul_single, dcoef, if_pos ⟨rfl, Finset.disjoint_empty_right _,
    by rwa [Finset.union_empty]⟩]
  simp [invCount, dprod]

variable (S) in
/-- The signed cube algebra `D`: the chains supported on legal cubes. -/
def dLegal : Submodule ℤ ((Θ → ℕ) × Finset Θ →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {p | LegalCube S p.1 p.2}

/-- The basis elements of `D` are the legal cubes. -/
theorem single_mem_dLegal_iff {p : (Θ → ℕ) × Finset Θ} :
    Finsupp.single p 1 ∈ dLegal S ↔ LegalCube S p.1 p.2 := by
  rw [dLegal, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff, Set.mem_setOf_eq]

/-- The vertex `ω(x, ∅)` lies in `D` iff `x` is legal. It is a left identity on the legal cubes
that start at `x` and a right identity on those that end at `x` (`dmul_unit_left`,
`dmul_unit_right`). -/
theorem vertex_mem_dLegal_iff {x : Θ → ℕ} : Finsupp.single (x, ∅) 1 ∈ dLegal S ↔ S.legal x := by
  have e : up x ∅ = x := by funext i; simp [up]
  rw [single_mem_dLegal_iff]
  exact ⟨fun h => e ▸ h ∅ (Finset.Subset.refl _),
    fun h B hB => by rw [Finset.subset_empty.mp hB, e]; exact h⟩

/-- `dmul` vanishes off legal cubes: every product lies in `D`, so `D` is closed under it. -/
theorem dmul_mem_dLegal (z w : (Θ → ℕ) × Finset Θ →₀ ℤ) : dmul S z w ∈ dLegal S := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hz hz'
  | single p a =>
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add w w' hw hw' => rw [map_add]; exact Submodule.add_mem _ hw hw'
    | single q b =>
      classical
      rw [dmul_single]
      by_cases h : q.1 = up p.1 p.2 ∧ Disjoint p.2 q.2 ∧ LegalCube S p.1 (p.2 ∪ q.2)
      · exact Submodule.smul_mem _ _ (single_mem_dLegal_iff.mpr h.2.2)
      · rw [dcoef, if_neg h, mul_zero, zero_smul]
        exact Submodule.zero_mem _

end Dual

/-! ### Words in the dual -/

section Words

variable {Θ : Type*} [LinearOrder Θ] {S : VSys Θ}

/-- Inversions of a word: pairs of positions `i < j` with `w_i > w_j`; `(-1) ^ winv w` is the
sign of the permutation that sorts `w`. -/
def winv : List Θ → ℕ
  | [] => 0
  | a :: w => w.countP (· < a) + winv w

/-- Inversions between two words. -/
def cross (u v : List Θ) : ℕ := (u.map fun a => v.countP (· < a)).sum

theorem winv_append (u v : List Θ) : winv (u ++ v) = winv u + winv v + cross u v := by
  induction u with
  | nil => simp [winv, cross]
  | cons a u ih =>
    simp only [List.cons_append, winv, List.countP_append, ih, cross, List.map_cons,
      List.sum_cons]
    ring

theorem countP_lt_eq_card {v : List Θ} (hv : v.Nodup) (a : Θ) :
    v.countP (· < a) = (v.toFinset.filter (· < a)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hv.filter _),
    List.toFinset_filter]
  simp

theorem cross_eq_inv {u v : List Θ} (hu : u.Nodup) (hv : v.Nodup) :
    cross u v = invCount u.toFinset v.toFinset := by
  induction u with
  | nil => simp [cross, invCount]
  | cons a u ih =>
    have ha := (List.nodup_cons.mp hu)
    simp only [cross, List.map_cons, List.sum_cons, List.toFinset_cons, invCount] at ih ⊢
    rw [Finset.sum_insert (fun h => ha.1 (List.mem_toFinset.mp h)), ih ha.2,
      countP_lt_eq_card hv a]

theorem winv_eq_zero {w : List Θ} (h : w.Pairwise (· ≤ ·)) : winv w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [winv, ih h2, add_zero, List.countP_eq_zero, decide_eq_true_eq, not_lt]
    exact h1

theorem add_vec_eq_up {x : Θ → ℕ} {u : List Θ} (hu : u.Nodup) : x + vec u = up x u.toFinset := by
  funext i
  simp only [Pi.add_apply, vec, up, List.mem_toFinset]
  by_cases hi : i ∈ u
  · rw [if_pos hi, List.count_eq_one_of_mem hu hi]
  · rw [if_neg hi, List.count_eq_zero_of_not_mem hi, add_zero]

theorem nodup_append_iff {u v : List Θ} :
    (u ++ v).Nodup ↔ u.Nodup ∧ v.Nodup ∧ Disjoint u.toFinset v.toFinset := by
  rw [List.nodup_append, Finset.disjoint_left]
  simp only [List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha hb => h3 a ha a hb rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb e => h3 ha (e ▸ hb)⟩

variable (S) in
open Classical in
/-- A word from `x` read in `D`: `(-1) ^ winv w • ω(x, letters of w)` if `w` is an ordering of
a legal cube at `x`, else `0`. -/
noncomputable def omegaWord (x : Θ → ℕ) (w : List Θ) : (Θ → ℕ) × Finset Θ →₀ ℤ :=
  if w.Nodup ∧ LegalCube S x w.toFinset then
    (-1) ^ winv w • Finsupp.single (x, w.toFinset) 1 else 0

/-- Reading words in `D` is multiplicative: concatenation goes to the product of `D`. -/
theorem omegaWord_append (x : Θ → ℕ) (u v : List Θ) :
    omegaWord S x (u ++ v) = dmul S (omegaWord S x u) (omegaWord S (x + vec u) v) := by
  classical
  simp only [omegaWord]
  by_cases hu : u.Nodup ∧ LegalCube S x u.toFinset
  · have hx : x + vec u = up x u.toFinset := add_vec_eq_up hu.1
    by_cases hv : v.Nodup ∧ LegalCube S (x + vec u) v.toFinset
    · rw [if_pos hu, if_pos hv]
      simp only [map_zsmul, LinearMap.smul_apply, dmul_single, smul_smul]
      by_cases hc : Disjoint u.toFinset v.toFinset ∧ LegalCube S x (u.toFinset ∪ v.toFinset)
      · rw [if_pos ⟨nodup_append_iff.mpr ⟨hu.1, hv.1, hc.1⟩,
          by rw [List.toFinset_append]; exact hc.2⟩, dcoef, if_pos ⟨hx, hc⟩]
        simp only [dprod, List.toFinset_append, winv_append, cross_eq_inv hu.1 hv.1, pow_add]
        congr 1
        ring
      · have hL : ¬((u ++ v).Nodup ∧ LegalCube S x (u ++ v).toFinset) := by
          rintro ⟨hn, hl⟩
          rw [List.toFinset_append] at hl
          exact hc ⟨(nodup_append_iff.mp hn).2.2, hl⟩
        rw [if_neg hL, dcoef, if_neg (fun h => hc ⟨h.2.1, h.2.2⟩)]
        simp
    · have hL : ¬((u ++ v).Nodup ∧ LegalCube S x (u ++ v).toFinset) := by
        rintro ⟨hn, hl⟩
        rw [List.toFinset_append] at hl
        obtain ⟨-, h2, h3⟩ := nodup_append_iff.mp hn
        exact hv ⟨h2, by rw [hx]; exact legalCube_shift h3 hl⟩
      rw [if_neg hv, if_neg hL, map_zero]
  · have hL : ¬((u ++ v).Nodup ∧ LegalCube S x (u ++ v).toFinset) := by
      rintro ⟨hn, hl⟩
      rw [List.toFinset_append] at hl
      exact hu ⟨(nodup_append_iff.mp hn).1, legalCube_mono hl Finset.subset_union_left⟩
    rw [if_neg hu, if_neg hL, map_zero, LinearMap.zero_apply]

/-- The relation `ij + ji = 0` on a legal square holds in `D`. -/
theorem omegaWord_square {y : Θ → ℕ} {i j : Θ} (hij : i ≠ j) (h : LegalCube S y {i, j}) :
    omegaWord S y [i, j] + omegaWord S y [j, i] = 0 := by
  classical
  have e : ([j, i] : List Θ).toFinset = ([i, j] : List Θ).toFinset := by
    simp [Finset.pair_comm]
  rw [omegaWord, omegaWord, if_pos ⟨by simp [hij], by simpa using h⟩,
    if_pos ⟨by simp [Ne.symm hij], by rw [e]; simpa using h⟩, e, ← add_smul]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp [winv, hlt, not_lt.mpr hlt.le]
  · simp [winv, hgt, not_lt.mpr hgt.le]

/-- Every other length-two path, a repeated letter or a pair that is not a legal square, is zero
in `D`. -/
theorem omegaWord_pair_zero {y : Θ → ℕ} {i j : Θ} (h : ¬(i ≠ j ∧ LegalCube S y {i, j})) :
    omegaWord S y [i, j] = 0 := by
  classical
  rw [omegaWord, if_neg]
  rintro ⟨hn, hl⟩
  exact h ⟨by simpa using hn, by simpa using hl⟩

/-- The increasing order of a legal cube reads as its basis element. -/
theorem omegaWord_sort {x : Θ → ℕ} {A : Finset Θ} (h : LegalCube S x A) :
    omegaWord S x (A.sort (· ≤ ·)) = Finsupp.single (x, A) 1 := by
  classical
  rw [omegaWord, if_pos ⟨Finset.sort_nodup _ _, by rwa [Finset.sort_toFinset]⟩,
    winv_eq_zero (Finset.pairwise_sort _ _), Finset.sort_toFinset, pow_zero, one_smul]

/-- An ordering of a legal cube does not vanish in `D`. -/
theorem omegaWord_ne_zero {x : Θ → ℕ} {w : List Θ} (hw : w.Nodup)
    (h : LegalCube S x w.toFinset) : omegaWord S x w ≠ 0 := by
  classical
  rw [omegaWord, if_pos ⟨hw, h⟩]
  intro h0
  have := congrArg (· (x, w.toFinset)) h0
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.zero_apply, smul_eq_mul,
    mul_one] at this
  exact absurd this (pow_ne_zero _ (by norm_num))

/-- Every word reads into `D`. -/
theorem omegaWord_mem_dLegal (x : Θ → ℕ) (w : List Θ) : omegaWord S x w ∈ dLegal S := by
  classical
  rw [omegaWord]
  split_ifs with h
  · exact Submodule.smul_mem _ _ (single_mem_dLegal_iff.mpr h.2)
  · exact Submodule.zero_mem _

/-- The word values span `D`. -/
theorem span_omegaWord :
    Submodule.span ℤ (Set.range fun p : (Θ → ℕ) × List Θ => omegaWord S p.1 p.2) = dLegal S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact omegaWord_mem_dLegal p.1 p.2
  · rw [dLegal, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨(p.1, p.2.sort (· ≤ ·)), omegaWord_sort hp⟩

/-- A word has an adjacent pair that is not a legal square: a repeated letter, or two steps
whose exchange leaves the legal set. In `A^!` such a run is `0`. -/
def BadPair (S : VSys Θ) (w : List Θ) : Prop :=
  ∃ (u v : List Θ) (i j : Θ), w = u ++ i :: j :: v ∧ (i = j ∨ ¬IsRun S (u ++ j :: i :: v))

/-- Moving a letter to the right through a word, by flips, until a bad pair stops it. -/
theorem push_or_bad {a : Θ} : ∀ (d q v : List Θ), IsRun S (q ++ a :: (d ++ v)) →
    Flips S (q ++ a :: (d ++ v)) (q ++ (d ++ a :: v)) ∨
      ∃ w', Flips S (q ++ a :: (d ++ v)) w' ∧ BadPair S w'
  | [], q, v, _ => Or.inl (by simpa using ReflTransGen.refl)
  | c :: d, q, v, hr => by
    by_cases hs : a ≠ c ∧ IsRun S (q ++ c :: a :: (d ++ v))
    · have hf : Flip S (q ++ a :: c :: (d ++ v)) (q ++ c :: a :: (d ++ v)) :=
        Flip.mk q (d ++ v) a c hs.1 (by simpa using hr) hs.2
      rcases push_or_bad d (q ++ [c]) v (by simpa using hs.2) with h | ⟨w', hw', hb⟩
      · left
        have := (ReflTransGen.single hf).trans (by simpa using h)
        simpa using this
      · right
        exact ⟨w', (ReflTransGen.single hf).trans (by simpa using hw'), hb⟩
    · right
      refine ⟨_, ReflTransGen.refl, q, d ++ v, a, c, by simp, ?_⟩
      by_cases hac : a = c
      · exact Or.inl hac
      · exact Or.inr fun h => hs ⟨hac, h⟩

/-- A run with a repeated letter reaches a bad pair by flips. -/
theorem dup_or_bad {i : Θ} (m : List Θ) : ∀ (u v : List Θ), IsRun S (u ++ i :: (m ++ i :: v)) →
    ∃ w', Flips S (u ++ i :: (m ++ i :: v)) w' ∧ BadPair S w' := by
  induction m using List.reverseRecOn with
  | nil => exact fun u v _ => ⟨_, ReflTransGen.refl, u, v, i, i, by simp, Or.inl rfl⟩
  | append_singleton m c ih =>
    intro u v hr
    have e : u ++ i :: (m ++ [c] ++ i :: v) = (u ++ i :: m) ++ c :: i :: v := by simp
    by_cases hs : c ≠ i ∧ IsRun S ((u ++ i :: m) ++ i :: c :: v)
    · have hf : Flip S ((u ++ i :: m) ++ c :: i :: v) ((u ++ i :: m) ++ i :: c :: v) :=
        Flip.mk _ v c i hs.1 (e ▸ hr) hs.2
      obtain ⟨w', hw', hb⟩ := ih u (c :: v) (by simpa using hs.2)
      exact ⟨w', by rw [e]; exact (ReflTransGen.single hf).trans (by simpa using hw'), hb⟩
    · refine ⟨_, ReflTransGen.refl, u ++ i :: m, v, c, i, e, ?_⟩
      by_cases hci : c = i
      · exact Or.inl hci
      · exact Or.inr fun h => hs ⟨hci, h⟩

omit [LinearOrder Θ] in
theorem exists_dup : ∀ {w : List Θ}, ¬w.Nodup → ∃ u i m v, w = u ++ i :: (m ++ i :: v)
  | [], h => absurd List.nodup_nil h
  | a :: w, h => by
    rw [List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨m, v, rfl⟩ := List.append_of_mem h
      exact ⟨[], a, m, v, rfl⟩
    · obtain ⟨u, i, m, v, rfl⟩ := exists_dup h
      exact ⟨a :: u, i, m, v, rfl⟩

/-- A duplicate-free run that is not an ordering of a legal start cube reaches a bad pair by
flips. -/
theorem nodup_or_bad : ∀ (w : List Θ) (S : VSys Θ), IsRun S w → w.Nodup →
    ¬StartCube S w.toFinset → ∃ w', Flips S w w' ∧ BadPair S w'
  | [], S, hr, _, hc => absurd (fun B hB => by
      rw [List.toFinset_nil, Finset.subset_empty] at hB
      rw [hB]
      exact legal_up_empty hr) hc
  | a :: w, S, hr, hn, hc => by
    have hr' : IsRun (S.shift (vec [a])) w := isRun_shift_of_cons hr
    have ha : IsRun S [a] := isRun_of_prefix hr (List.prefix_append [a] w)
    by_cases hc' : StartCube (S.shift (vec [a])) w.toFinset
    · obtain ⟨D, hD, hDl⟩ : ∃ D ⊆ w.toFinset, ¬S.legal (up 0 D) := by
        by_contra hno
        push Not at hno
        apply hc
        intro B hB
        by_cases haB : a ∈ B
        · have h1 : B.erase a ⊆ w.toFinset := fun x hx => by
            have := hB (Finset.mem_of_mem_erase hx)
            rw [List.toFinset_cons, Finset.mem_insert] at this
            exact this.resolve_left (Finset.ne_of_mem_erase hx)
          have := hc' _ h1
          rw [← up_erase_add haB, add_comm]
          exact this
        · exact hno B fun x hx => by
            have := hB hx
            rw [List.toFinset_cons, Finset.mem_insert] at this
            exact this.resolve_left fun e => haB (e ▸ hx)
      set rest := w.filter fun x => x ∉ D
      have hnd : (D.toList ++ rest).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.nodup_toList D, (List.nodup_cons.mp hn).2.filter _, fun x hx y hy e => ?_⟩
        subst e
        simp only [rest, List.mem_filter, decide_eq_true_eq] at hy
        exact hy.2 (Finset.mem_toList.mp hx)
      have hperm : w.Perm (D.toList ++ rest) := by
        refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mp hn).2 hnd ?_
        ext x
        simp only [List.toFinset_append, Finset.mem_union, Finset.mem_toList, rest,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hx
          by_cases hxD : x ∈ D
          · exact Or.inl hxD
          · exact Or.inr ⟨hx, hxD⟩
        · rintro (hx | hx)
          · exact List.mem_toFinset.mp (hD hx)
          · exact hx.1
      have hf1 : Flips (S.shift (vec [a])) w (D.toList ++ rest) := by
        have := startCube_perm_flips (y := []) hc' hperm (List.nodup_cons.mp hn).2
          (fun x hx => List.mem_toFinset.mpr hx) (by simpa using hr')
        simpa using this
      have hf2 : Flips S (a :: w) (a :: (D.toList ++ rest)) :=
        flips_append_left (z := [a]) ha hf1
      have hr2 : IsRun S ([] ++ a :: (D.toList ++ rest)) := by
        simpa using flips_isRun hr hf2
      rcases push_or_bad D.toList [] rest hr2 with h | ⟨w', hw', hb⟩
      · exfalso
        have hr3 := flips_isRun hr2 h
        have : IsRun S D.toList := isRun_of_prefix hr3 (by simp)
        exact hDl (by rw [← vec_toList]; exact isRun_legal this)
      · exact ⟨w', hf2.trans (by simpa using hw'), hb⟩
    · obtain ⟨w', hw', u, v, i, j, rfl, h⟩ :=
        nodup_or_bad w (S.shift (vec [a])) hr' (List.nodup_cons.mp hn).2 hc'
      refine ⟨a :: (u ++ i :: j :: v), flips_append_left (z := [a]) ha hw', a :: u, v, i, j,
        by simp, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => h ((isRun_append_iff (z := [a])).mp (by simpa using h')).2

/-- The word-level dual: a run that is not an ordering of a legal start cube reaches, by flips,
a word with an adjacent pair that is not a legal square, so it is `0` in `A^!`. -/
theorem dual_word_zero {w : List Θ} (hr : IsRun S w) (h : ¬(w.Nodup ∧ StartCube S w.toFinset)) :
    ∃ w', Flips S w w' ∧ BadPair S w' := by
  by_cases hn : w.Nodup
  · exact nodup_or_bad w S hr hn fun hc => h ⟨hn, hc⟩
  · obtain ⟨u, i, m, v, rfl⟩ := exists_dup hn
    exact dup_or_bad m u v hr

/-- A flip with a sign: the relation `ij = -ji` of `A^!` on a legal square. -/
def SFlip (S : VSys Θ) (p q : List Θ × ℤ) : Prop := Flip S p.1 q.1 ∧ q.2 = -p.2

private theorem neg_one_pow_of_succ {n m : ℕ} (h : n = m + 1) : (-1 : ℤ) ^ n = -(-1) ^ m := by
  rw [h, pow_succ]
  ring

private theorem neg_one_pow_of_pred {n m : ℕ} (h : m = n + 1) : (-1 : ℤ) ^ n = -(-1) ^ m := by
  rw [h, pow_succ]
  ring

theorem winv_swap (u v : List Θ) {i j : Θ} (h : i ≠ j) :
    (-1 : ℤ) ^ winv (u ++ j :: i :: v) = -(-1) ^ winv (u ++ i :: j :: v) := by
  have hc : cross u (j :: i :: v) = cross u (i :: j :: v) := by
    simp only [cross]
    congr 1
    exact List.map_congr_left fun a _ => (List.Perm.swap i j v).countP_eq _
  rw [winv_append, winv_append, hc]
  simp only [winv, List.countP_cons]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp only [hlt, not_lt.mpr hlt.le, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true]
    exact neg_one_pow_of_succ (by omega)
  · simp only [hgt, not_lt.mpr hgt.le, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true]
    exact neg_one_pow_of_pred (by omega)

/-- The sign times `(-1) ^ winv` is invariant under signed flips. -/
theorem sflips_sign {p q : List Θ × ℤ} (h : ReflTransGen (SFlip S) p q) :
    p.2 * (-1) ^ winv p.1 = q.2 * (-1) ^ winv q.1 := by
  induction h with
  | refl => rfl
  | @tail r q _ hrq ih =>
    rcases r with ⟨w₁, s₁⟩
    rcases q with ⟨w₂, s₂⟩
    obtain ⟨hf, hs⟩ := hrq
    simp only at hf hs ih ⊢
    rw [ih, hs]
    cases hf with
    | mk u v i j hij _ _ =>
      rw [winv_swap u v hij]
      ring

theorem sflips_of_flips {w w' : List Θ} (h : Flips S w w') (s : ℤ) :
    ∃ s', ReflTransGen (SFlip S) (w, s) (w', s') := by
  induction h with
  | refl => exact ⟨s, ReflTransGen.refl⟩
  | @tail r q _ hrq ih =>
    obtain ⟨s', h'⟩ := ih
    exact ⟨-s', h'.tail ⟨hrq, rfl⟩⟩

/-- The word-level dual: an ordering `w` of a legal start cube `A` equals, by the signed flips of
`A^!`, the sign of its permutation times the increasing order of `A`. -/
theorem dual_word_sign {A : Finset Θ} (hc : StartCube S A) {w : List Θ} (hw : w.Nodup)
    (hwA : w.toFinset = A) :
    (∃ s, ReflTransGen (SFlip S) (w, 1) (A.sort (· ≤ ·), s)) ∧
      ∀ s, ReflTransGen (SFlip S) (w, 1) (A.sort (· ≤ ·), s) → s = (-1) ^ winv w := by
  have hmem : ∀ x ∈ w, x ∈ A := fun x hx => by rw [← hwA]; exact List.mem_toFinset.mpr hx
  have hp : w.Perm (A.sort (· ≤ ·)) := List.perm_of_nodup_nodup_toFinset_eq hw
    (Finset.sort_nodup _ _) (by rw [hwA, Finset.sort_toFinset])
  have hf := startCube_perm_flips (y := []) hc hp hw hmem
    (by simpa using isRun_of_startCube hc hw hmem)
  simp only [List.append_nil] at hf
  refine ⟨sflips_of_flips hf 1, fun s hs => ?_⟩
  have := sflips_sign hs
  simp only [winv_eq_zero (Finset.pairwise_sort _ _), pow_zero, mul_one, one_mul] at this
  exact this.symm

/-- Signed flips at a legal base `x` read the same in `D`. -/
theorem omegaWord_sflip {x : Θ → ℕ} {p q : List Θ × ℤ} (h : SFlip (S.shift x) p q) :
    p.2 • omegaWord S x p.1 = q.2 • omegaWord S x q.1 := by
  classical
  rcases p with ⟨w, s⟩
  rcases q with ⟨w', s'⟩
  obtain ⟨hf, hs⟩ := h
  simp only at hf hs ⊢
  subst hs
  cases hf with
  | mk u v i j hij _ _ =>
    have hp : (u ++ i :: j :: v).Perm (u ++ j :: i :: v) := (List.Perm.swap j i v).append_left u
    simp only [omegaWord, List.toFinset_eq_of_perm _ _ hp, hp.nodup_iff, winv_swap u v hij]
    split_ifs <;> simp

/-- A run from `x` with a bad pair is `0` in `D`. -/
theorem omegaWord_bad {x : Θ → ℕ} {w : List Θ} (hb : BadPair (S.shift x) w) :
    omegaWord S x w = 0 := by
  classical
  obtain ⟨u, v, i, j, rfl, h⟩ := hb
  rw [omegaWord, if_neg]
  rintro ⟨hn, hl⟩
  rcases h with rfl | h
  · exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (List.mem_cons_self ..)
  · apply h
    have hc : StartCube (S.shift x) (u ++ j :: i :: v).toFinset := fun B hB => by
      show S.legal (x + up 0 B)
      rw [← up_add, add_zero]
      exact hl B (by
        have hp : (u ++ i :: j :: v).Perm (u ++ j :: i :: v) :=
          (List.Perm.swap j i v).append_left u
        rwa [List.toFinset_eq_of_perm _ _ hp])
    have hp : (u ++ i :: j :: v).Perm (u ++ j :: i :: v) := (List.Perm.swap j i v).append_left u
    exact isRun_of_startCube hc (hp.nodup_iff.mp hn) fun y hy => List.mem_toFinset.mpr hy

end Words

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.flips_order_of_begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.flips_order_of_begins

/-- info: 'Minerva.Experiments.RunKoszul.firstCube_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.firstCube_of_forward

/-- info: 'Minerva.Experiments.RunKoszul.begins_iff_first_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.begins_iff_first_of_forward

/-- info: 'Minerva.Experiments.RunKoszul.tail_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.tail_unique

/-- info: 'Minerva.Experiments.RunKoszul.flips_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.flips_of_tail

/-- info: 'Minerva.Experiments.RunKoszul.J2Local_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.J2Local_of_forward

/-- info: 'Minerva.Experiments.RunKoszul.sgn_erase_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sgn_erase_self

/-- info: 'Minerva.Experiments.RunKoszul.sgn_erase_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sgn_erase_of_lt

/-- info: 'Minerva.Experiments.RunKoszul.sgn_erase_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sgn_erase_of_le

/-- info: 'Minerva.Experiments.RunKoszul.sgn_insert_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sgn_insert_of_lt

/-- info: 'Minerva.Experiments.RunKoszul.sgn_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sgn_of_le

/-- info: 'Minerva.Experiments.RunKoszul.sum_erase_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sum_erase_antisymm

/-- info: 'Minerva.Experiments.RunKoszul.finsupp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.finsupp_two

/-- info: 'Minerva.Experiments.RunKoszul.sbd_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_single

/-- info: 'Minerva.Experiments.RunKoszul.scon_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.scon_single

/-- info: 'Minerva.Experiments.RunKoszul.sbd_faceBd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_faceBd

/-- info: 'Minerva.Experiments.RunKoszul.sbd_sbd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_sbd

/-- info: 'Minerva.Experiments.RunKoszul.sbd_scon_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_scon_single

/-- info: 'Minerva.Experiments.RunKoszul.sbd_scon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_scon

/-- info: 'Minerva.Experiments.RunKoszul.mem_faces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.mem_faces_iff

/-- info: 'Minerva.Experiments.RunKoszul.map_mem_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.map_mem_faces

/-- info: 'Minerva.Experiments.RunKoszul.sbd_mem_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_mem_faces

/-- info: 'Minerva.Experiments.RunKoszul.scon_mem_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.scon_mem_faces

/-- info: 'Minerva.Experiments.RunKoszul.sbd_scon_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sbd_scon_faces

/-- info: 'Minerva.Experiments.RunKoszul.simplex_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.simplex_contract

/-- info: 'Minerva.Experiments.RunKoszul.simplex_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.simplex_exact

/-- info: 'Minerva.Experiments.RunKoszul.up_erase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.up_erase_add

/-- info: 'Minerva.Experiments.RunKoszul.down_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.down_erase

/-- info: 'Minerva.Experiments.RunKoszul.isRun_cons_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.isRun_cons_shift

/-- info: 'Minerva.Experiments.RunKoszul.KCell.face_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.face_A

/-- info: 'Minerva.Experiments.RunKoszul.KCell.card_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.card_face

/-- info: 'Minerva.Experiments.RunKoszul.KCell.face_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.face_mk

/-- info: 'Minerva.Experiments.RunKoszul.kbd_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_single

/-- info: 'Minerva.Experiments.RunKoszul.nodup_erase_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.nodup_erase_append

/-- info: 'Minerva.Experiments.RunKoszul.toFinset_erase_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.toFinset_erase_append

/-- info: 'Minerva.Experiments.RunKoszul.KCell.comp_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.comp_face

/-- info: 'Minerva.Experiments.RunKoszul.KCell.eq_of_flips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.eq_of_flips

/-- info: 'Minerva.Experiments.RunKoszul.isRun_cons_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.isRun_cons_cons

/-- info: 'Minerva.Experiments.RunKoszul.KCell.face_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.face_face

/-- info: 'Minerva.Experiments.RunKoszul.kbd_cellBd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_cellBd

/-- info: 'Minerva.Experiments.RunKoszul.kbd_kbd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_kbd

/-- info: 'Minerva.Experiments.RunKoszul.support_cellBd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.support_cellBd

/-- info: 'Minerva.Experiments.RunKoszul.kbd_mem_summand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_mem_summand

/-- info: 'Minerva.Experiments.RunKoszul.kbd_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_filter

/-- info: 'Minerva.Experiments.RunKoszul.kbd_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.kbd_key

/-- info: 'Minerva.Experiments.RunKoszul.startUp_injective_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.startUp_injective_of_forward

/-- info: 'Minerva.Experiments.RunKoszul.key_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.key_injective

/-- info: 'Minerva.Experiments.RunKoszul.mem_firsts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.mem_firsts

/-- info: 'Minerva.Experiments.RunKoszul.KCell.A_subset_firsts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.A_subset_firsts

/-- info: 'Minerva.Experiments.RunKoszul.exists_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_key

/-- info: 'Minerva.Experiments.RunKoszul.range_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.range_key

/-- info: 'Minerva.Experiments.RunKoszul.firsts_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.firsts_nonempty

/-- info: 'Minerva.Experiments.RunKoszul.mem_faces_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.mem_faces_key

/-- info: 'Minerva.Experiments.RunKoszul.koszul_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszul_contractible

/-- info: 'Minerva.Experiments.RunKoszul.koszul_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszul_exact

/-- info: 'Minerva.Experiments.RunKoszul.koszul_exact_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszul_exact_at

/-- info: 'Minerva.Experiments.RunKoszul.up_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.up_union

/-- info: 'Minerva.Experiments.RunKoszul.invCount_union_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.invCount_union_left

/-- info: 'Minerva.Experiments.RunKoszul.invCount_union_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.invCount_union_right

/-- info: 'Minerva.Experiments.RunKoszul.legalCube_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.legalCube_mono

/-- info: 'Minerva.Experiments.RunKoszul.legalCube_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.legalCube_shift

/-- info: 'Minerva.Experiments.RunKoszul.dcoef_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dcoef_assoc

/-- info: 'Minerva.Experiments.RunKoszul.dprod_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dprod_assoc

/-- info: 'Minerva.Experiments.RunKoszul.dmul_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dmul_single

/-- info: 'Minerva.Experiments.RunKoszul.dmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dmul_assoc

/-- info: 'Minerva.Experiments.RunKoszul.dmul_unit_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dmul_unit_left

/-- info: 'Minerva.Experiments.RunKoszul.dmul_unit_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dmul_unit_right

/-- info: 'Minerva.Experiments.RunKoszul.single_mem_dLegal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.single_mem_dLegal_iff

/-- info: 'Minerva.Experiments.RunKoszul.vertex_mem_dLegal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.vertex_mem_dLegal_iff

/-- info: 'Minerva.Experiments.RunKoszul.dmul_mem_dLegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dmul_mem_dLegal

/-- info: 'Minerva.Experiments.RunKoszul.winv_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.winv_append

/-- info: 'Minerva.Experiments.RunKoszul.countP_lt_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.countP_lt_eq_card

/-- info: 'Minerva.Experiments.RunKoszul.cross_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.cross_eq_inv

/-- info: 'Minerva.Experiments.RunKoszul.winv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.winv_eq_zero

/-- info: 'Minerva.Experiments.RunKoszul.add_vec_eq_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.add_vec_eq_up

/-- info: 'Minerva.Experiments.RunKoszul.nodup_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.nodup_append_iff

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_append

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_square

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_pair_zero

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_sort

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_ne_zero

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_mem_dLegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_mem_dLegal

/-- info: 'Minerva.Experiments.RunKoszul.span_omegaWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.span_omegaWord

/-- info: 'Minerva.Experiments.RunKoszul.push_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.push_or_bad

/-- info: 'Minerva.Experiments.RunKoszul.dup_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dup_or_bad

/-- info: 'Minerva.Experiments.RunKoszul.exists_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_dup

/-- info: 'Minerva.Experiments.RunKoszul.nodup_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.nodup_or_bad

/-- info: 'Minerva.Experiments.RunKoszul.dual_word_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dual_word_zero

/-- info: 'Minerva.Experiments.RunKoszul.winv_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.winv_swap

/-- info: 'Minerva.Experiments.RunKoszul.sflips_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sflips_sign

/-- info: 'Minerva.Experiments.RunKoszul.sflips_of_flips' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.sflips_of_flips

/-- info: 'Minerva.Experiments.RunKoszul.dual_word_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.dual_word_sign

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_sflip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_sflip

/-- info: 'Minerva.Experiments.RunKoszul.omegaWord_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.omegaWord_bad
