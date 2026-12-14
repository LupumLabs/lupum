import Minerva.Process.Deadlock.RunCountEnd
import Mathlib.Data.Finset.SDiff

/-!
# Runs through a legal cube below the target

## The question

Let every vector of the cube from `t` with the threads of `A` one step back up to `t` be legal.
Appending the threads of `A`, once each, to a run to the foot of the cube gives a run to `t`. Does
the appended run determine the class of the short one, and can every thread of `A` be its last
step?

## What the module owns

* `cube_isRun`: a run to the foot followed by a word without repetition inside `A` is a run.
* `sameSides_of_append`: two words with the same vector, followed by one word, with the same sides
  have the same sides.
* `ends_of_cube`: a run to the foot followed by a word listing threads of `A` is joined by flips
  to a run ending with any thread of that word.

## Non-claims

Words and flip paths only: no quotient, no count. The cube is stated through its vectors
`fun i => if i ∈ B then t i - 1 else t i`, the `down t B` of `RunCount`.

## Citations

Hand argument: RQ623a intake of 15 November 2026, section 4, I2 (step 4 of the outline), a
research note outside the repository.
-/

namespace Minerva.Process.Deadlock.RunClasses

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : Sys Θ}

/-- Threads of `A` appended once each at the foot of the cube. -/
private theorem vec_cube {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i)
    {z l : List Θ} (hz : vec z = fun i => if i ∈ A then t i - 1 else t i) (hl : l.Nodup)
    (hlA : ∀ x ∈ l, x ∈ A) :
    vec (z ++ l) = fun i => if i ∈ A \ l.toFinset then t i - 1 else t i := by
  funext i
  have h := congrFun hz i
  simp only [vec, List.count_append] at h ⊢
  by_cases hi : i ∈ l
  · have h1 := List.count_eq_one_of_mem hl hi
    have hiA := hlA i hi
    have := hpos i hiA
    rw [if_pos hiA] at h
    rw [if_neg (by simp [hi])]
    omega
  · have h1 := List.count_eq_zero_of_not_mem hi
    by_cases hiA : i ∈ A
    · rw [if_pos hiA] at h
      rw [if_pos (by simp [hi, hiA])]
      omega
    · rw [if_neg hiA] at h
      rw [if_neg (by simp [hiA])]
      omega

/-- A run to the foot of a legal cube followed by a word without repetition inside `A` is a
run. -/
theorem cube_isRun {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i)
    (hleg : ∀ B, B ⊆ A → Legal S fun i => if i ∈ B then t i - 1 else t i) {z l : List Θ}
    (hz : IsRun S z) (hzt : vec z = fun i => if i ∈ A then t i - 1 else t i) (hl : l.Nodup)
    (hlA : ∀ x ∈ l, x ∈ A) : IsRun S (z ++ l) := by
  rw [isRun_iff] at hz ⊢
  intro u hu
  rcases prefix_append_iff.mp hu with hu | ⟨l₁, h1, rfl⟩
  · exact hz u hu
  · rw [vec_cube hpos hzt (h1.sublist.nodup hl) fun x hx => hlA x (h1.subset hx)]
    exact hleg _ Finset.sdiff_subset

/-- Below `q` on `b` at the end of `z`, the steps after `z` cannot pass `(a at p, b at q)`. -/
private theorem first_append_of_le {z l : List Θ} {a b : Θ} {p q : ℕ} (hq : q ≤ z.count b) :
    First (z ++ l) a b p q ↔ First z a b p q := by
  rw [first_iff, first_iff]
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    rcases prefix_append_iff.mp hu with hu | ⟨l₁, -, rfl⟩
    · exact ⟨u, hu, h1, h2⟩
    · simp [List.count_append] at h2
      omega
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, hu.trans (List.prefix_append _ _), h1, h2⟩

/-- Two words with the same vector, followed by one word, with the same sides have the same
sides. -/
theorem sameSides_of_append {z z' l : List Θ} (hv : vec z = vec z')
    (hs : SameSides S (z ++ l) (z' ++ l)) : SameSides S z z' := by
  intro a b p q hab hok
  have ha : z.count a = z'.count a := congrFun hv a
  have hb : z.count b = z'.count b := congrFun hv b
  by_cases hq : q ≤ z.count b
  · exact (first_append_of_le hq).symm.trans
      ((hs a b p q hab hok).trans (first_append_of_le (by omega)))
  by_cases hp : p < z.count a
  · exact iff_of_true (first_iff.mpr ⟨z, List.prefix_refl _, hp, by omega⟩)
      (first_iff.mpr ⟨z', List.prefix_refl _, by omega, by omega⟩)
  · refine iff_of_false (fun h => ?_) (fun h => ?_)
    · obtain ⟨u, hu, h1, -⟩ := first_iff.mp h
      have := hu.count_le a
      omega
    · obtain ⟨u, hu, h1, -⟩ := first_iff.mp h
      have := hu.count_le a
      omega

/-- A run to the foot of a legal cube followed by a word listing threads of `A` is joined by
flips to a run ending with any thread of that word. -/
theorem ends_of_cube {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i)
    (hleg : ∀ B, B ⊆ A → Legal S fun i => if i ∈ B then t i - 1 else t i) {z l : List Θ}
    (hz : IsRun S z) (hzt : vec z = fun i => if i ∈ A then t i - 1 else t i) (hl : l.Nodup)
    (hlA : ∀ x ∈ l, x ∈ A) {i : Θ} (hi : i ∈ l) :
    ∃ y, ReflTransGen (Flip S) (z ++ l) (y ++ [i]) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
  have hil : i ∉ l₂ :=
    (List.nodup_cons.mp (hl.sublist (List.sublist_append_right l₁ (i :: l₂)))).1
  have e : z ++ (l₁ ++ i :: l₂) = z ++ l₁ ++ i :: l₂ := by simp
  refine ⟨z ++ l₁ ++ l₂, ?_⟩
  rw [e]
  refine bubble_end l₂ (z ++ l₁) hil (by rw [← e]; exact cube_isRun hpos hleg hz hzt hl hlA)
    fun s₁ b s₂ he _ _ => ?_
  subst he
  have hsub : (l₁ ++ (s₁ ++ [b])).Sublist (l₁ ++ i :: (s₁ ++ b :: s₂)) :=
    (((List.Sublist.cons_cons b (List.nil_sublist s₂)).append_left s₁).cons i).append_left l₁
  have hr := cube_isRun hpos hleg hz hzt (hsub.nodup hl) fun x hx => hlA x (hsub.subset hx)
  have := (isRun_iff.mp hr) _ (List.prefix_refl _)
  simpa using this

end Minerva.Process.Deadlock.RunClasses

/-- info: 'Minerva.Process.Deadlock.RunClasses.cube_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.cube_isRun

/-- info: 'Minerva.Process.Deadlock.RunClasses.sameSides_of_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.sameSides_of_append

/-- info: 'Minerva.Process.Deadlock.RunClasses.ends_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.ends_of_cube
