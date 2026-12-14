import Minerva.Process.Deadlock.Exclusion

/-!
# Exclusion mazes: reachable vectors at block boundaries

## The question

`stuck_iff_deadEnd` transfers dead ends of a maze to stuck states of its lock program. Which
position vectors of the lock program stand for a vector of the maze, so that "the maze reaches
the vector `t`" can be read on the lock words?

The block boundaries. Over a finite thread type, a vector inside the words is reached by the
maze iff the lock program reaches the vector of letter counts of its first blocks. No condition
on the next blocks is needed.

## What the module owns

* `boundary M i t`: the number of letters in the first `t` blocks of the word of `i`.
* `gReach_boundary`: the boundary of a reached vector is reached, for any thread type.
* `cReach_of_gReach_boundary`, `cReach_iff_gReach_boundary`: over a finite thread type, the
  converse for vectors inside the words, and the equivalence.
* `transfer_of_free`: if the maze reaches no dead end, the lock program reaches no stuck state,
  and it reaches the boundary of a vector inside the words iff the maze reaches the vector.

## Proof

The boundary is the length of the prefix `pre M i t` of the first blocks. Forward, a coarse step
is replayed as its block (`gReach_pre`, in `Exclusion`). Converse: a fine position commits the
blocks whose acquires are complete (`Commit`). Cap the committed vector at `t`. While a thread
stays within its first `t i` blocks, it holds every lock of its capped value: below the cap by
commitment, and at the cap it stands exactly at the boundary of `t i`, where it holds the locks
of that value and no other. So each coarse step that a fine step commits below the cap is
enabled, since an excluded pair would put one lock in two held sets (`cReach_commit_cap`, in
`Exclusion`). At the boundary of `t`, inside the words, at least `t i` blocks are committed
(`le_of_commit_pre`), so the capped vector is `t`. Without the cap the committed vector
overshoots `t` when a next block acquires nothing; the cap removes the RQ613a guard.

## Non-claims

Only boundary vectors are characterized: a position inside a block is not. The vector must lie
inside the words: past the end the boundary no longer moves, while a reached vector never leaves
the words. Finiteness cannot be dropped from the converse: over `ℕ`, pairs of threads with one
step against each other and no excluded pair have empty lock words, so the boundary of the final
vector is the origin, while the maze needs infinitely many steps; that instance is not pinned.
In `transfer_of_free` the equivalence does not use the hypothesis; it is stated beside deadlock
freedom for a consumer that needs both. No reduction is stated here (the shared-band table is
register O149, held). These are model theorems over the script semantics of `Locks`. They make no
claim about a Rust source program or the shipped explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it.

## Citations

None published. Register items O148 and Q462; the RQ613a intake (14 November 2026), item (4)
and its Lean plan, where the converse is guarded by a next acquire and the packet proves the
unconditional transfer by markers (RQ613a report R:979-1046). The proof here is by capped
commitment. Before it, our explorer checked the equivalence on 2,752 tables (567,232 vectors)
without a mismatch.
-/

namespace Minerva.Process.Deadlock.Exclusion

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock

variable {Θ : Type*}

/-! ## The boundary vector -/

section Boundary

variable [LinearOrder Θ] (M : Maze Θ)

/-- Letters in the first `t` blocks of thread `i`. -/
def boundary (i : Θ) (t : ℕ) : ℕ :=
  (((M.steps i).zipIdx.take t).map fun js => (block M i js.1 js.2).length).sum

variable {M}

/-- The boundary is the length of the first `t` blocks. -/
private theorem boundary_eq (i : Θ) (t : ℕ) : boundary M i t = (pre M i t).length := by
  induction t with
  | zero => simp [boundary, pre]
  | succ t ih =>
    rw [pre_succ, List.length_append, ← ih, boundary, boundary, List.take_add_one,
      List.map_append, List.sum_append, List.getElem?_zipIdx]
    cases hs : (M.steps i)[t]? with
    | none => simp [blk_none (List.getElem?_eq_none_iff.mp hs)]
    | some j => simp [blk_of hs]

end Boundary

/-! ## The transfer -/

section Public

variable [LinearOrder Θ] (M : Maze Θ)

/-- Coarse to fine: a reached vector of the maze is reached by the lock program at its
boundary. -/
theorem gReach_boundary {k : Θ → ℕ} (hk : CReach M k) :
    Grid.GReach (realize M) fun i => boundary M i (k i) := by
  simpa only [boundary_eq] using gReach_pre hk

/-- Fine to coarse: a vector inside the words whose boundary the lock program reaches is reached
by the maze. -/
theorem cReach_of_gReach_boundary [Finite Θ] {t : Θ → ℕ}
    (ht : ∀ i, t i ≤ (M.steps i).length)
    (h : Grid.GReach (realize M) fun i => boundary M i (t i)) : CReach M t := by
  simp only [boundary_eq] at h
  obtain ⟨κ, hκ, hc⟩ := cReach_commit_cap t h fun _ => le_rfl
  have hκt : κ = t := funext fun i => by
    obtain ⟨m, hm, he⟩ := hc i
    rw [he]
    exact min_eq_right (le_of_commit_pre (ht i) hm)
  rwa [hκt] at hκ

/-- **Block-boundary transfer.** Over a finite thread type, a vector inside the words is reached
by the maze iff its boundary is reached by the lock program. -/
theorem cReach_iff_gReach_boundary [Finite Θ] {t : Θ → ℕ}
    (ht : ∀ i, t i ≤ (M.steps i).length) :
    CReach M t ↔ Grid.GReach (realize M) fun i => boundary M i (t i) :=
  ⟨gReach_boundary M, cReach_of_gReach_boundary M ht⟩

/-- For a maze that reaches no dead end, the lock program reaches no stuck state, and it reaches
the boundary of a vector inside the words iff the maze reaches the vector. -/
theorem transfer_of_free [Finite Θ] (hfree : ¬∃ k, CReach M k ∧ DeadEnd M k) :
    ¬system.closure (Stuck system Final) (root (realize M)) ∧
      ∀ t : Θ → ℕ, (∀ i, t i ≤ (M.steps i).length) →
        (Grid.GReach (realize M) (fun i => boundary M i (t i)) ↔ CReach M t) :=
  ⟨fun h => hfree ((stuck_iff_deadEnd M).mp h),
    fun _ ht => (cReach_iff_gReach_boundary M ht).symm⟩

end Public

end Minerva.Process.Deadlock.Exclusion

/-- info: 'Minerva.Process.Deadlock.Exclusion.gReach_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_of_gReach_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_of_gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_iff_gReach_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_iff_gReach_boundary

/-- info: 'Minerva.Process.Deadlock.Exclusion.transfer_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.transfer_of_free
