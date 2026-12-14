import Minerva.Process.Cubes.Forward

/-! # Vector systems determined by pairs

## The question

Legality of a lock program is a conjunction of conditions on one thread and on two threads. Which
cube axioms does that form alone give?

## What the module owns

* `PairDetermined S`: legality is a conjunction of conditions on single coordinates and on pairs.
* `cubeAxiom_of_pairDetermined`, `forwardCube_of_pairDetermined`,
  `inverseCube_of_pairDetermined`, `stable_of_pairDetermined`, `pairDetermined_shift`.

## The answer

The top-filling axiom and both of Droste's cube axioms. Each condition at a vertex of a cube reads
one or two coordinates, and is read off a legal vertex of the cube that agrees with it there
(`legal_up_of_cover`). For `ForwardCube`, a pair through `b` is read at the face `{a, c}` met with
the pair, any other pair at the top; for `InverseCube`, a pair avoiding `b` at the bottom, else at
`{b, c}` if it meets `a`, else at `{a, b}`; for `CubeAxiom`, at the square missing a coordinate of
the cube outside the pair. So the theorems for `ForwardCube` of `Count`, `JoinsGrid` and `Least`
apply to every system determined by pairs; `Deadlock.LockSys` states them for lock programs.

## Not claimed

* That classes are sets of linear extensions (`I1`) is not proved here, although `Stable` holds.
* Counting semaphores are not determined by pairs in general; nothing here is claimed for them.
-/

namespace Minerva.Process.Cubes

/-- Legality is a conjunction of conditions on single coordinates and on pairs. -/
def PairDetermined {Θ : Type*} (S : VSys Θ) : Prop :=
  ∃ (U : Θ → ℕ → Prop) (F : Θ → Θ → ℕ → ℕ → Prop),
    ∀ x, S.legal x ↔ (∀ i, U i (x i)) ∧ ∀ i j, i ≠ j → F i j (x i) (x j)

/-- Seen from any vector, a system determined by pairs is determined by pairs. -/
theorem pairDetermined_shift {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (h : PairDetermined S)
    (x : Θ → ℕ) : PairDetermined (S.shift x) := by
  obtain ⟨U, F, hS⟩ := h
  exact ⟨fun i n => U i (x i + n), fun i j m n => F i j (x i + m) (x j + n),
    fun y => hS (x + y)⟩

variable {Θ : Type*} [DecidableEq Θ]

section Cover

variable {S : VSys Θ}

/-- Vertices of a cube agree on a coordinate where their directions agree. -/
theorem up_congr {x : Θ → ℕ} {A B : Finset Θ} {i : Θ} (h : i ∈ A ↔ i ∈ B) :
    up x A i = up x B i := by
  unfold up
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

/-- Each condition at `up x A` is read off a legal vertex agreeing on its coordinates. -/
theorem legal_up_of_cover {U : Θ → ℕ → Prop} {F : Θ → Θ → ℕ → ℕ → Prop}
    (hS : ∀ x, S.legal x ↔ (∀ i, U i (x i)) ∧ ∀ i j, i ≠ j → F i j (x i) (x j))
    {x : Θ → ℕ} {A : Finset Θ}
    (h : ∀ i j, ∃ B, S.legal (up x B) ∧ (i ∈ A ↔ i ∈ B) ∧ (j ∈ A ↔ j ∈ B)) :
    S.legal (up x A) := by
  rw [hS]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨B, hB, hi, -⟩ := h i i
    rw [up_congr hi]
    exact ((hS _).mp hB).1 i
  · obtain ⟨B, hB, hi, hj⟩ := h i j
    rw [up_congr hi, up_congr hj]
    exact ((hS _).mp hB).2 i j hij

end Cover

variable (S : VSys Θ)

theorem cubeAxiom_of_pairDetermined (h : PairDetermined S) : CubeAxiom S := by
  obtain ⟨U, F, hS⟩ := h
  intro x p q r hpq hqr hpr h1 h2 h3
  apply legal_up_of_cover hS
  intro i j
  by_cases hr : i ≠ r ∧ j ≠ r
  · exact ⟨{p, q}, h1, by simp [hr.1], by simp [hr.2]⟩
  by_cases hq : i ≠ q ∧ j ≠ q
  · exact ⟨{p, r}, h2, by simp [hq.1], by simp [hq.2]⟩
  have hp : i ≠ p ∧ j ≠ p := by grind
  exact ⟨{q, r}, h3, by simp [hp.1], by simp [hp.2]⟩

theorem forwardCube_of_pairDetermined (h : PairDetermined S) : ForwardCube S := by
  obtain ⟨U, F, hS⟩ := h
  intro x _ a b c hab hbc hac hx
  apply legal_up_of_cover hS
  intro i j
  by_cases hb : i ≠ b ∧ j ≠ b
  · refine ⟨{a, b, c}, hx _ subset_rfl ?_, by simp [hb.1], by simp [hb.2]⟩
    intro he
    have : b ∈ ({a, c} : Finset Θ) := he ▸ by simp
    grind
  · refine ⟨{a, c} ∩ {i, j}, hx _ ?_ ?_, by simp, by simp⟩
    · intro y hy
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      tauto
    · intro he
      have ha : a ∈ ({a, c} ∩ {i, j} : Finset Θ) := by rw [he]; simp
      have hc : c ∈ ({a, c} ∩ {i, j} : Finset Θ) := by rw [he]; simp
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hc
      grind

theorem inverseCube_of_pairDetermined (h : PairDetermined S) : InverseCube S := by
  obtain ⟨U, F, hS⟩ := h
  intro x _ a b c hab hbc hac hx
  apply legal_up_of_cover hS
  intro i j
  by_cases hb : i ≠ b ∧ j ≠ b
  · refine ⟨∅, hx _ (Finset.empty_subset _) ?_, by simp [hb.1], by simp [hb.2]⟩
    simp
  by_cases ha : i = a ∨ j = a
  · refine ⟨{b, c}, hx _ ?_ ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      tauto
    · intro he
      have : c ∈ ({b} : Finset Θ) := he ▸ by simp
      simp at this
      exact hbc this.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
  · refine ⟨{a, b}, hx _ ?_ ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      tauto
    · intro he
      have : a ∈ ({b} : Finset Θ) := he ▸ by simp
      simp at this
      exact hab this
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind

theorem stable_of_pairDetermined (h : PairDetermined S) : Stable S :=
  ⟨forwardCube_of_pairDetermined S h, inverseCube_of_pairDetermined S h⟩

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.pairDetermined_shift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.pairDetermined_shift

/-- info: 'Minerva.Process.Cubes.up_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_congr

/-- info: 'Minerva.Process.Cubes.legal_up_of_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_up_of_cover

/-- info: 'Minerva.Process.Cubes.cubeAxiom_of_pairDetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cubeAxiom_of_pairDetermined

/-- info: 'Minerva.Process.Cubes.forwardCube_of_pairDetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.forwardCube_of_pairDetermined

/-- info: 'Minerva.Process.Cubes.inverseCube_of_pairDetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.inverseCube_of_pairDetermined

/-- info: 'Minerva.Process.Cubes.stable_of_pairDetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.stable_of_pairDetermined
