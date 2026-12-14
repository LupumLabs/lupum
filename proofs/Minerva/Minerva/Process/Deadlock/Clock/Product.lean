import Minerva.Process.Deadlock.Clock.Word

/-!
# Product mazes and transfer between two mazes

## The question

`Exclusion.realize` spends one lock per excluded pair of values, so the number of locks grows
with the words. A lock can serve a whole product of value sets: thread `i` holds it while its
counter against `j` lies in one set, `j` while its counter against `i` lies in the other. How
few products describe a maze, as far as reaching a vector is concerned?

## What the module owns

* `PMaze`: step words and, for every pair of threads, `N` products given by their two sides.
* `PMaze.toMaze`: the maze whose excluded pairs are the union of the products.
* `CoversWalls`, `cReach_of_coversWalls`: if the second maze excludes every wall of the first
  (an excluded pair one step from a pair that is not excluded), every vector it reaches is
  reached by the first.
* `cReach_goal_of_mid`: if the second maze excludes no pair that stands on a run of the first
  maze to `g`, and the first reaches `g`, so does the second.

## Non-claims

The two transfer theorems are about reachability of vectors only. Dead ends are not preserved:
a maze that excludes fewer pairs off the walls has the same reachable vectors, and a maze that
excludes more pairs off the runs to `g` can have new dead ends.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

/-- Step words and `N` products per pair of threads. `side i j c p`: value `p` of thread `i`
against `j` lies in product `c` of the pair. -/
structure PMaze (Θ : Type*) [LinearOrder Θ] (N : ℕ) where
  /-- The partner of each step of each thread. -/
  steps : Θ → List Θ
  /-- The side of thread `i` in product `c` of the pair `{i, j}`. -/
  side : Θ → Θ → Fin N → ℕ → Bool
  /-- No thread is its own partner. -/
  irrefl : ∀ i, i ∉ steps i
  /-- A counter at zero lies in no product. -/
  zero_free : ∀ i j c, side i j c 0 = false
  /-- A counter at its last value lies in no product. -/
  last_free : ∀ i j c, side i j c ((steps i).count j) = false

/-- The maze whose excluded pairs are the union of the products. -/
def PMaze.toMaze {Θ : Type*} [LinearOrder Θ] {N : ℕ} (P : PMaze Θ N) : Maze Θ where
  steps := P.steps
  bad i j p q := ∃ c, P.side i j c p = true ∧ P.side j i c q = true
  decBad _ _ _ _ := by infer_instance
  irrefl := P.irrefl
  symm i j p q := ⟨fun ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩, fun ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩⟩
  zero_free i j q := by
    rintro ⟨c, h1, -⟩
    rw [P.zero_free] at h1
    exact Bool.false_ne_true h1
  last_free i j q := by
    rintro ⟨c, h1, -⟩
    rw [P.last_free] at h1
    exact Bool.false_ne_true h1

section Transfer

variable {Θ : Type*} [LinearOrder Θ] (M M' : Maze Θ)

/-- Every wall of `M` is excluded by `M'`. -/
def CoversWalls : Prop :=
  ∀ i j p q, ¬M.bad i j p q → M.bad i j (p + 1) q → M'.bad i j (p + 1) q

variable {M M'}

/-- If `M'` excludes every wall of `M`, every vector `M'` reaches is reached by `M`. -/
theorem cReach_of_coversWalls (hst : ∀ i, M'.steps i = M.steps i)
    (hirr : ∀ i p q, ¬M.bad i i p q) (hw : CoversWalls M M') {σ : Θ → ℕ}
    (h : CReach M' σ) : CReach M σ := by
  have hv : ∀ i j s, val M' i j s = val M i j s := fun i j s => by unfold val; rw [hst]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail σ _ _ hs ih =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hs
    refine ih.tail ⟨i, ⟨j, hst i ▸ hj, fun hb => hbad ?_⟩, rfl⟩
    rw [hv, hv]
    exact hw _ _ _ _ (legal_of_cReach M hirr ih i j) hb

/-- If `M'` excludes no pair standing on a run of `M` to `g`, and `M` reaches `g`, so does
`M'`. -/
theorem cReach_goal_of_mid (hst : ∀ i, M'.steps i = M.steps i) {g : Θ → ℕ}
    (hmid : ∀ σ, CReach M σ → Relation.ReflTransGen (CStep M) σ g → ∀ i j, i ≠ j →
      ¬M'.bad i j (val M i j (σ i)) (val M j i (σ j)))
    (h : CReach M g) : CReach M' g := by
  have hv : ∀ i j s, val M' i j s = val M i j s := fun i j s => by unfold val; rw [hst]
  have key : ∀ σ, Relation.ReflTransGen (CStep M) σ g → CReach M σ → CReach M' σ →
      CReach M' g := by
    intro σ hg
    induction hg using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ h' => h'
    | head hs hg ih =>
      intro hr hr'
      have hrc := Relation.ReflTransGen.tail hr hs
      obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
      have hji := ne_of_step M hj
      have hm := hmid _ hrc hg i j (Ne.symm hji)
      rw [Function.update_self, Function.update_of_ne hji, val_step_self M hj] at hm
      refine ih hrc (hr'.tail ⟨i, ⟨j, (hst i).symm ▸ hj, ?_⟩, rfl⟩)
      rw [hv, hv]
      exact hm
  exact key _ h Relation.ReflTransGen.refl Relation.ReflTransGen.refl

end Transfer

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.cReach_of_coversWalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReach_of_coversWalls

/-- info: 'Minerva.Process.Deadlock.Clock.cReach_goal_of_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReach_goal_of_mid
