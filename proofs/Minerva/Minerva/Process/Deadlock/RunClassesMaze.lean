import Minerva.Process.Deadlock.RunClasses
import Minerva.Process.Deadlock.Exclusion

/-!
# Runs of an exclusion maze up to exchange

## The question

`RunClasses` decides equivalence of runs under exchange for any system with pairwise conflicts.
An exclusion maze is such a system on positions: the pair of positions `(p, q)` of threads `i`,
`j` is open iff the pair of their counters against each other is not excluded. Are the runs of
the maze exactly the runs of that system inside the words?

## What the module owns

* `ofMaze M`: the pairwise system of a maze, on positions.
* `cReach_iff_isRun`: a vector is reached by the maze iff it is the vector of a run of
  `ofMaze M` that stays inside the words.
* `flips_iff_sameSides_maze`: two such runs to the same vector are joined by flips iff they pass
  every closed pair of positions on the same side.

## Non-claims

Sides are stated on positions, not on counter values; several position pairs carry one excluded
counter pair. Nothing about counting classes or least runs.
-/

namespace Minerva.Process.Deadlock.RunClasses

open Minerva.Process.Deadlock.Exclusion

variable {Θ : Type*} [LinearOrder Θ]

/-- The pairwise system of a maze, on positions. -/
def ofMaze (M : Maze Θ) : Sys Θ where
  ok i j p q := ¬M.bad i j (val M i j p) (val M j i q)
  symm _ _ _ _ h hb := h ((M.symm _ _ _ _).mpr hb)

variable (M : Maze Θ)

private theorem val_succ_self {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    val M i j (s + 1) = val M i j s + 1 := by
  unfold val
  rw [List.take_add_one, hj]
  simp

private theorem val_succ_ne {i j j' : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j)
    (hne : j' ≠ j) : val M i j' (s + 1) = val M i j' s := by
  unfold val
  rw [List.take_add_one, hj]
  simp [Ne.symm hne]

private theorem ne_of_step {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) : j ≠ i := by
  rintro rfl
  exact M.irrefl j (List.mem_of_getElem? hj)

omit [LinearOrder Θ] in
private theorem vec_concat [DecidableEq Θ] (r : List Θ) (i : Θ) :
    vec (r ++ [i]) = Function.update (vec r) i (vec r i + 1) := by
  funext b
  by_cases hb : b = i
  · subst hb
    simp [vec]
  · simp [vec, hb, Ne.symm hb]

omit [LinearOrder Θ] in
private theorem isRun_concat [DecidableEq Θ] {S : Sys Θ} {r : List Θ} {i : Θ} :
    IsRun S (r ++ [i]) ↔ IsRun S r ∧ Legal S (vec (r ++ [i])) := by
  simp only [IsRun, List.mem_inits, List.prefix_concat_iff]
  constructor
  · intro h
    exact ⟨fun z hz => h z (Or.inr hz), h _ (Or.inl rfl)⟩
  · rintro ⟨h1, h2⟩ z (rfl | hz)
    · exact h2
    · exact h1 z hz

private theorem isRun_nil : IsRun (ofMaze M) [] := by
  intro u hu
  simp only [List.mem_inits, List.prefix_nil] at hu
  subst hu
  intro a b _
  show ¬M.bad a b (val M a b (([] : List Θ).count a)) (val M b a (([] : List Θ).count b))
  simp only [List.count_nil, val, List.take_zero, List.count_nil]
  exact M.zero_free a b _

/-- An enabled step keeps a legal vector legal. -/
private theorem legal_step {σ : Θ → ℕ} {i : Θ} (hl : Legal (ofMaze M) σ)
    (he : CEnabled M σ i) : Legal (ofMaze M) (Function.update σ i (σ i + 1)) := by
  obtain ⟨j, hj, hbad⟩ := he
  have key : ∀ b, b ≠ i → ¬M.bad i b (val M i b (σ i + 1))
      (val M b i (Function.update σ i (σ i + 1) b)) := by
    intro b hbi
    rw [Function.update_of_ne hbi]
    by_cases hbj : b = j
    · subst hbj
      rw [val_succ_self M hj]
      exact hbad
    · rw [val_succ_ne M hj hbj]
      exact hl i b (Ne.symm hbi)
  intro a b hab
  show ¬M.bad a b (val M a b _) (val M b a _)
  by_cases hai : a = i
  · subst hai
    rw [Function.update_self]
    exact key b (Ne.symm hab)
  · by_cases hbi : b = i
    · subst hbi
      rw [M.symm, Function.update_self]
      exact key a hai
    · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
      exact hl a b hab

/-- A vector is reached iff it is the vector of a run inside the words. -/
theorem cReach_iff_isRun (σ : Θ → ℕ) :
    CReach M σ ↔ ∃ r : List Θ, IsRun (ofMaze M) r ∧ vec r = σ ∧
      ∀ i, σ i ≤ (M.steps i).length := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], isRun_nil M, by funext; simp [vec], fun _ => Nat.zero_le _⟩
    | tail _ hs ih =>
      obtain ⟨r, hr, rfl, hle⟩ := ih
      obtain ⟨i, he, rfl⟩ := hs
      have hlen : vec r i < (M.steps i).length := by
        obtain ⟨j, hj, -⟩ := he
        obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hj
        exact h
      refine ⟨r ++ [i], ?_, vec_concat r i, ?_⟩
      · rw [isRun_concat, vec_concat]
        exact ⟨hr, legal_step M (hr r (by simp [List.mem_inits])) he⟩
      · intro b
        by_cases hb : b = i
        · subst hb
          rw [Function.update_self]
          exact hlen
        · rw [Function.update_of_ne hb]
          exact hle b
  · rintro ⟨r, hr, rfl, hle⟩
    induction r using List.reverseRecOn with
    | nil =>
      have e : vec ([] : List Θ) = fun _ => 0 := by
        funext
        simp [vec]
      rw [e]
      exact Relation.ReflTransGen.refl
    | append_singleton r i ih =>
      rw [isRun_concat] at hr
      obtain ⟨hr, hl⟩ := hr
      have hle' : ∀ b, vec r b ≤ (M.steps b).length := fun b =>
        le_trans ((List.prefix_append r [i]).count_le b) (hle b)
      refine (ih hr hle').tail ⟨i, ?_, vec_concat r i⟩
      have hlt : vec r i < (M.steps i).length := by
        have := hle i
        rw [vec_concat, Function.update_self] at this
        omega
      have hj := List.getElem?_eq_getElem hlt
      have hji := ne_of_step M hj
      refine ⟨_, hj, ?_⟩
      have := hl i _ (Ne.symm hji)
      rw [vec_concat, Function.update_self, Function.update_of_ne hji] at this
      have h' : ¬M.bad i _ (val M i _ (vec r i + 1)) (val M _ i (vec r _)) := this
      rwa [val_succ_self M hj] at h'

/-- Runs of a maze with the same steps are joined by flips iff they pass every closed pair of
positions on the same side. -/
theorem flips_iff_sameSides_maze {r r' : List Θ} (hr : IsRun (ofMaze M) r)
    (hr' : IsRun (ofMaze M) r') (hp : r.Perm r') :
    Relation.ReflTransGen (Flip (ofMaze M)) r r' ↔ SameSides (ofMaze M) r r' :=
  flips_iff_sameSides hr hr' hp

end Minerva.Process.Deadlock.RunClasses

/-- info: 'Minerva.Process.Deadlock.RunClasses.cReach_iff_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.cReach_iff_isRun

/-- info: 'Minerva.Process.Deadlock.RunClasses.flips_iff_sameSides_maze' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flips_iff_sameSides_maze
