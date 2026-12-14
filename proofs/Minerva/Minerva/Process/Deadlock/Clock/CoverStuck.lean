import Minerva.Process.Deadlock.Clock.RealizeStuck

/-!
# A cover keeps the dead ends

## The question

`Product` transfers reachable vectors between a maze and a second maze that excludes its walls.
Dead ends are not preserved by either transfer alone. Under both conditions at once (the second
maze excludes every wall of the first and no pair standing on a vector the first reaches), are
the reachable vectors and the dead ends the same? Then a product cover with the ordering
discipline turns the dead ends of any maze into stuck states of a lock program with one lock per
product.

## What the module owns

* `Avoids`: the second maze excludes no pair of distinct threads standing on a vector the first
  reaches.
* `cReach_of_avoids`, `cReach_iff_of_cover`: the two mazes reach the same vectors.
* `deadEnd_iff_of_cover`: a reached vector is a dead end of one iff of the other.
* `PMaze.stuck_iff_of_cover`: the lock program of a product cover with the discipline reaches a
  stuck state iff the covered maze reaches a dead end.

## Non-claims

Nothing about a particular cover. The conditions are about reached vectors, so checking them for
a table needs an invariant of the table, as `CoverComplete` does for `Clock`.
-/

namespace Minerva.Process.Deadlock.Clock

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Minerva.Process.Deadlock.Exclusion

section Cover

variable {Θ : Type*} [LinearOrder Θ] (M M' : Maze Θ)

/-- `M'` excludes no pair of distinct threads standing on a vector that `M` reaches. -/
def Avoids : Prop :=
  ∀ σ, CReach M σ → ∀ i j, i ≠ j → ¬M'.bad i j (val M i j (σ i)) (val M j i (σ j))

variable {M M'}

/-- If `M'` avoids the vectors `M` reaches, it reaches them. -/
theorem cReach_of_avoids (hst : ∀ i, M'.steps i = M.steps i) (ha : Avoids M M') {σ : Θ → ℕ}
    (h : CReach M σ) : CReach M' σ := by
  have hv : ∀ i j s, val M' i j s = val M i j s := fun i j s => by unfold val; rw [hst]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail σ τ hσ hs ih =>
    have hτ : CReach M τ := Relation.ReflTransGen.tail hσ hs
    obtain ⟨i, ⟨j, hj, -⟩, rfl⟩ := hs
    have hji := ne_of_step M hj
    have hm := ha _ hτ i j (Ne.symm hji)
    rw [Function.update_self, Function.update_of_ne hji, val_step_self M hj] at hm
    refine ih.tail ⟨i, ⟨j, (hst i).symm ▸ hj, ?_⟩, rfl⟩
    rw [hv, hv]
    exact hm

/-- A cover: the two mazes reach the same vectors. -/
theorem cReach_iff_of_cover (hst : ∀ i, M'.steps i = M.steps i)
    (hirr : ∀ i p q, ¬M.bad i i p q) (hw : CoversWalls M M') (ha : Avoids M M') {σ : Θ → ℕ} :
    CReach M' σ ↔ CReach M σ :=
  ⟨cReach_of_coversWalls hst hirr hw, cReach_of_avoids hst ha⟩

/-- A cover: a reached vector is a dead end of one maze iff of the other. -/
theorem deadEnd_iff_of_cover (hst : ∀ i, M'.steps i = M.steps i)
    (hirr : ∀ i p q, ¬M.bad i i p q) (hw : CoversWalls M M') (ha : Avoids M M') {σ : Θ → ℕ}
    (h : CReach M σ) : DeadEnd M' σ ↔ DeadEnd M σ := by
  have hv : ∀ i j s, val M' i j s = val M i j s := fun i j s => by unfold val; rw [hst]
  have hen : ∀ i, CEnabled M' σ i ↔ CEnabled M σ i := by
    intro i
    constructor
    · rintro ⟨j, hj, hbad⟩
      have hj' : (M.steps i)[σ i]? = some j := hst i ▸ hj
      refine ⟨j, hj', fun hb => hbad ?_⟩
      rw [hv, hv]
      exact hw _ _ _ _ (legal_of_cReach M hirr h i j) hb
    · rintro ⟨j, hj, hbad⟩
      have hτ : CReach M (Function.update σ i (σ i + 1)) := h.tail ⟨i, ⟨j, hj, hbad⟩, rfl⟩
      have hji := ne_of_step M hj
      have hm := ha _ hτ i j (Ne.symm hji)
      rw [Function.update_self, Function.update_of_ne hji, val_step_self M hj] at hm
      refine ⟨j, (hst i).symm ▸ hj, ?_⟩
      rw [hv, hv]
      exact hm
  unfold DeadEnd
  constructor
  · rintro ⟨⟨i, hi⟩, hno⟩
    exact ⟨⟨i, hst i ▸ hi⟩, fun i he => hno i ((hen i).mpr he)⟩
  · rintro ⟨⟨i, hi⟩, hno⟩
    exact ⟨⟨i, (hst i).symm ▸ hi⟩, fun i he => hno i ((hen i).mp he)⟩

end Cover

namespace PMaze

variable {Θ : Type*} [LinearOrder Θ] {N : ℕ} (P : PMaze Θ N) {M : Maze Θ}

/-- The lock program of a product cover with the discipline reaches a stuck state iff the
covered maze reaches a dead end. -/
theorem stuck_iff_of_cover [Finite Θ] (hst : ∀ i, P.steps i = M.steps i)
    (hirr : ∀ i p q, ¬M.bad i i p q) (hw : CoversWalls M P.toMaze) (ha : Avoids M P.toMaze)
    (hD : P.Disc) :
    system.closure (Stuck system Final) (root P.realize) ↔ ∃ k, CReach M k ∧ DeadEnd M k := by
  rw [P.stuck_iff_deadEnd hD]
  constructor
  · rintro ⟨k, hk, hd⟩
    have hk' := (cReach_iff_of_cover (M' := P.toMaze) hst hirr hw ha).mp hk
    exact ⟨k, hk', (deadEnd_iff_of_cover hst hirr hw ha hk').mp hd⟩
  · rintro ⟨k, hk, hd⟩
    exact ⟨k, (cReach_iff_of_cover (M' := P.toMaze) hst hirr hw ha).mpr hk,
      (deadEnd_iff_of_cover hst hirr hw ha hk).mpr hd⟩

end PMaze

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.cReach_of_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReach_of_avoids

/-- info: 'Minerva.Process.Deadlock.Clock.cReach_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReach_iff_of_cover

/-- info: 'Minerva.Process.Deadlock.Clock.deadEnd_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.deadEnd_iff_of_cover

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.stuck_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.stuck_iff_of_cover
