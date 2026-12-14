import Minerva.Process.Deadlock.RunClasses
import Mathlib.Data.Finset.Dedup

/-!
# Runs of one class that end with given threads

## The question

Take a class of runs under flips, and threads each of which is the last step of some run of the
class. Does the class contain a run that ends with all of them, in a prescribed order? Is every
vector of the cube they span below the target legal?

## What the module owns

* `flips_symm`, `flips_perm`, `isRun_of_flips`, `sameSides_of_flips`: paths of flips.
* `bubble_end`: the last step of a thread moves to the end by flips when every corner on the way
  is legal.
* `exists_flips_suffix`: if every thread of a list without repetition ends some run of the class
  of `r₀`, some run of that class ends with the list.
* `vec_eq_down`: the vector before such a suffix.
* `cube_of_ends`: then every vector of the cube below the target spanned by those threads is
  legal.

## Non-claims

Words and flip paths only: no quotient, no count. The exchange at the end is the mirror image of
`corner_legal` in `RunClasses`; it needs pairwise legality.

## Citations

Hand argument: RQ623a intake of 15 November 2026, section 4, I2 (steps 1 to 3 of the outline),
a research note outside the repository.
-/

namespace Minerva.Process.Deadlock.RunClasses

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : Sys Θ}

/-- Flip paths reverse. -/
theorem flips_symm {r r' : List Θ} (h : ReflTransGen (Flip S) r r') :
    ReflTransGen (Flip S) r' r := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hf ih => exact ReflTransGen.head (flip_symm hf) ih

/-- Flip paths keep the steps. -/
theorem flips_perm {r r' : List Θ} (h : ReflTransGen (Flip S) r r') : r.Perm r' := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hf ih => exact ih.trans (flip_perm hf)

/-- Flip paths from a run stay among runs. -/
theorem isRun_of_flips {r r' : List Θ} (hr : IsRun S r) (h : ReflTransGen (Flip S) r r') :
    IsRun S r' := by
  induction h with
  | refl => exact hr
  | tail _ hf _ =>
    obtain ⟨u, w, i, j, -, -, h2⟩ := hf
    exact h2

/-- Flip paths keep every side. -/
theorem sameSides_of_flips {r r' : List Θ} (h : ReflTransGen (Flip S) r r') :
    SameSides S r r' := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ => Iff.rfl
  | tail _ hf ih => exact sameSides_trans ih (sameSides_of_flip hf)

private theorem split_last {a : Θ} {l : List Θ} (h : a ∈ l) :
    ∃ u v, l = u ++ a :: v ∧ a ∉ v := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l b ih =>
    by_cases hb : b = a
    · exact ⟨l, [], by simp [hb], by simp⟩
    · obtain ⟨u, v, rfl, hv⟩ := ih (by simpa [Ne.symm hb] using h)
      exact ⟨u, v ++ [b], by simp, by simp [hv, Ne.symm hb]⟩

/-- The corner of an exchange that moves the last step of `j` to the right is legal when a run
with the same sides ends with `j`. -/
private theorem end_corner {P s y : List Θ} {j b : Θ} (hjb : j ≠ b) (hjs : j ∉ s)
    (hr : IsRun S (P ++ j :: b :: s)) (hp : (y ++ [j]).Perm (P ++ j :: b :: s))
    (hs : SameSides S (P ++ j :: b :: s) (y ++ [j])) : Legal S (vec (P ++ [b])) := by
  rw [isRun_iff] at hr
  have hP : Legal S (vec P) := hr P (List.prefix_append _ _)
  have hPjb : Legal S (vec (P ++ [j, b])) := hr _ ⟨s, by simp⟩
  have hyj : y.count j = P.count j := by
    have := hp.count_eq j
    simp [Ne.symm hjb, List.count_eq_zero_of_not_mem hjs] at this
    omega
  have hyb : P.count b + 1 ≤ (y ++ [j]).count b := by
    rw [hp.count_eq b]
    simp [List.count_append]
  -- `P ++ [j]` passes the pair with `j` first; the run ending with `j` cannot
  have key : S.ok j b (P.count j) (P.count b + 1) := by
    by_contra hk
    have hf : First (P ++ j :: b :: s) j b (P.count j) (P.count b + 1) :=
      first_iff.mpr ⟨P ++ [j], ⟨b :: s, by simp⟩, by simp, by simp [hjb]⟩
    obtain ⟨z, hz, hzj, hzb⟩ := first_iff.mp ((hs j b _ _ hjb hk).mp hf)
    rcases List.prefix_concat_iff.mp hz with rfl | hz
    · omega
    · have := hz.count_le j
      omega
  have cb : (P ++ [b]).count b = P.count b + 1 := by simp
  have cn : ∀ k, k ≠ b → (P ++ [b]).count k = P.count k := fun k hk => by simp [Ne.symm hk]
  have cj : ∀ k, k ≠ j → (P ++ [b]).count k = (P ++ [j, b]).count k := fun k hk => by
    simp [Ne.symm hk]
  intro k l hkl
  show S.ok k l ((P ++ [b]).count k) ((P ++ [b]).count l)
  by_cases hk : k = j
  · subst hk
    by_cases hl : l = b
    · subst hl
      rw [cn k hjb, cb]
      exact key
    · rw [cn k hjb, cn l hl]
      exact hP k l hkl
  by_cases hl : l = j
  · subst hl
    by_cases hkb : k = b
    · subst hkb
      rw [cn l hjb, cb]
      exact S.symm _ _ _ _ key
    · rw [cn l hjb, cn k hkb]
      exact hP k l hkl
  rw [cj k hk, cj l hl]
  exact hPjb k l hkl

/-- The last step of `j` moves to the end by flips when every corner on the way is legal. -/
theorem bubble_end {j : Θ} : ∀ (s P : List Θ), j ∉ s → IsRun S (P ++ j :: s) →
    (∀ s₁ b s₂, s = s₁ ++ b :: s₂ → IsRun S (P ++ s₁ ++ j :: b :: s₂) →
      ReflTransGen (Flip S) (P ++ j :: s) (P ++ s₁ ++ j :: b :: s₂) →
      Legal S (vec (P ++ s₁ ++ [b]))) →
    ReflTransGen (Flip S) (P ++ j :: s) (P ++ s ++ [j]) := by
  intro s
  induction s with
  | nil =>
    intro P _ _ _
    simpa using ReflTransGen.refl
  | cons b s ih =>
    intro P hjs hr hc
    have hjb : j ≠ b := fun h => hjs (h ▸ List.mem_cons_self)
    have hjs' : j ∉ s := fun h => hjs (List.mem_cons_of_mem _ h)
    have hl : Legal S (vec (P ++ [b])) := by
      simpa using hc [] b s rfl (by simpa using hr) (by simpa using ReflTransGen.refl)
    have hr' : IsRun S (P ++ b :: j :: s) := isRun_swap hr hl
    have hf : Flip S (P ++ j :: b :: s) (P ++ b :: j :: s) := Flip.mk P s j b hjb hr hr'
    have := ih (P ++ [b]) hjs' (by simpa using hr') fun s₁ b' s₂ hs hrun hrtg => by
      have := hc (b :: s₁) b' s₂ (by simp [hs]) (by simpa using hrun)
        (ReflTransGen.head hf (by simpa using hrtg))
      simpa using this
    rw [show P ++ [b] ++ j :: s = P ++ b :: j :: s by simp] at this
    simpa using ReflTransGen.head hf this

/-- Exchange at the end: the last step of `j` moves to the end of a run of a class that has a
run ending with `j`. -/
private theorem move_end {P s y : List Θ} {j : Θ} (hjs : j ∉ s) (hr : IsRun S (P ++ j :: s))
    (hs : ReflTransGen (Flip S) (P ++ j :: s) (y ++ [j])) :
    ReflTransGen (Flip S) (P ++ j :: s) (P ++ s ++ [j]) := by
  refine bubble_end s P hjs hr fun s₁ b s₂ he hrun hrtg => ?_
  subst he
  have hjs₂ : j ∉ s₂ := fun h => hjs (by simp [h])
  have hjb : j ≠ b := fun h => hjs (by simp [h])
  have hc : ReflTransGen (Flip S) (P ++ s₁ ++ j :: b :: s₂) (y ++ [j]) :=
    (flips_symm hrtg).trans hs
  exact end_corner hjb hjs₂ hrun (flips_perm hc).symm (sameSides_of_flips hc)

/-- If every thread of a list without repetition ends some run of the class of `r₀`, some run
of that class ends with the list. -/
theorem exists_flips_suffix {r₀ : List Θ} (h₀ : IsRun S r₀) {w : List Θ} (hw : w.Nodup)
    (hE : ∀ j ∈ w, ∃ y, ReflTransGen (Flip S) r₀ (y ++ [j])) :
    ∃ z, ReflTransGen (Flip S) r₀ (z ++ w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨r₀, by simpa using ReflTransGen.refl⟩
  | append_singleton w₀ j ih =>
    have hw₀ : w₀.Nodup := hw.sublist (List.sublist_append_left _ _)
    have hjw : j ∉ w₀ := by
      intro h
      simp [List.nodup_append] at hw
      exact hw.2 j h rfl
    obtain ⟨z, hz⟩ := ih hw₀ fun k hk => hE k (by simp [hk])
    obtain ⟨y, hy⟩ := hE j (by simp)
    have hjz : j ∈ z := by
      have h1 := (flips_perm hz).count_eq j
      have h2 := (flips_perm hy).count_eq j
      rw [← List.count_pos_iff]
      simp [List.count_append, List.count_eq_zero_of_not_mem hjw] at h1 h2
      omega
    obtain ⟨u, v, rfl, hv⟩ := split_last hjz
    have hjs : j ∉ v ++ w₀ := by simp [hv, hjw]
    have e : u ++ j :: v ++ w₀ = u ++ j :: (v ++ w₀) := by simp
    rw [e] at hz
    have := move_end hjs (isRun_of_flips h₀ hz) ((flips_symm hz).trans hy)
    exact ⟨u ++ v, by simpa using hz.trans this⟩

/-- The vector before a suffix without repetition listing `B`. -/
theorem vec_eq_down {z l : List Θ} {t : Θ → ℕ} {B : Finset Θ} (h : vec (z ++ l) = t)
    (hl : l.Nodup) (hB : ∀ i, i ∈ l ↔ i ∈ B) :
    vec z = fun i => if i ∈ B then t i - 1 else t i := by
  funext i
  have := congrFun h i
  simp only [vec, List.count_append] at this ⊢
  by_cases hi : i ∈ B
  · have h1 := List.count_eq_one_of_mem hl ((hB i).mpr hi)
    rw [if_pos hi]
    omega
  · have h1 := List.count_eq_zero_of_not_mem fun h => hi ((hB i).mp h)
    rw [if_neg hi]
    omega

/-- If every thread of `A` ends some run of the class of `r₀`, every vector of the cube below
the target spanned by `A` is legal. -/
theorem cube_of_ends {r₀ : List Θ} {t : Θ → ℕ} (h₀ : IsRun S r₀) (ht : vec r₀ = t)
    {A : Finset Θ} (hA : ∀ j ∈ A, ∃ y, ReflTransGen (Flip S) r₀ (y ++ [j])) :
    (∀ i ∈ A, 0 < t i) ∧
      ∀ B, B ⊆ A → Legal S fun i => if i ∈ B then t i - 1 else t i := by
  constructor
  · intro i hi
    obtain ⟨y, hy⟩ := hA i hi
    have h1 := (flips_perm hy).count_eq i
    have h2 := congrFun ht i
    simp only [vec] at h2
    simp at h1
    omega
  · intro B hB
    obtain ⟨z, hz⟩ := exists_flips_suffix h₀ (Finset.nodup_toList B)
      fun j hj => hA j (hB (Finset.mem_toList.mp hj))
    have hr := isRun_of_flips h₀ hz
    have hv : vec (z ++ B.toList) = t := (vec_perm (flips_perm hz)).symm.trans ht
    rw [← vec_eq_down hv (Finset.nodup_toList B) fun _ => Finset.mem_toList]
    exact (isRun_iff.mp hr) z (List.prefix_append _ _)

end Minerva.Process.Deadlock.RunClasses

/-- info: 'Minerva.Process.Deadlock.RunClasses.flips_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flips_symm

/-- info: 'Minerva.Process.Deadlock.RunClasses.flips_perm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flips_perm

/-- info: 'Minerva.Process.Deadlock.RunClasses.isRun_of_flips' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.isRun_of_flips

/-- info: 'Minerva.Process.Deadlock.RunClasses.sameSides_of_flips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.sameSides_of_flips

/-- info: 'Minerva.Process.Deadlock.RunClasses.bubble_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.bubble_end

/-- info: 'Minerva.Process.Deadlock.RunClasses.exists_flips_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.exists_flips_suffix

/-- info: 'Minerva.Process.Deadlock.RunClasses.vec_eq_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.vec_eq_down

/-- info: 'Minerva.Process.Deadlock.RunClasses.cube_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.cube_of_ends
