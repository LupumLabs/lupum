import Minerva.Process.Deadlock.EntrySelection.Table
import Minerva.Process.Deadlock.EntrySelection.Sound
import Minerva.Process.Deadlock.EntrySelection.Run

/-!
# Entry selection: DAG reachability reduces to deadlock of three lock threads

## The question

Register Q449: is deadlock reachability for three lock threads NL-hard? A logspace reduction
from reachability in a sorted DAG needs, for each graph, three lock words that reach a stuck
state exactly when the last node is reachable from node `0`.

The entry-selection table gives them. For `n ≥ 2` nodes and a strictly sorted list `es` of upward
edges, `table n es` reaches a dead end iff node `n - 1` is reachable (`deadEnd_iff_reaches`), and
so do the three lock words that realize it (`stuck_iff_reaches`).

## What the module owns

* `deadEnd_iff_reaches`: the maze reaches a dead end iff the graph reaches its last node.
* `stuck_iff_reaches`: the same for the stuck states of its lock program.

The companion theorems on the table without the shift (register Q467) are in `Unshifted`, and
the corollary for reachability in an arbitrary digraph (`stuck_iff_path`) is in `Layering`; both
build on this module.

## The construction

Each pair of the three threads meets in a plane of counter values, and a plane excludes pairs.
While the token is at node `w`, thread 0 leads threads 1 and 2 by `12 w` in planes 01 and 02
(band `w`), and threads 1 and 2 keep step in plane 12. Edge `k = (u, v)` has a slot that enters
at round `Y k` and turns at round `Z k = Y k + 12 (v - u) + 1`. Thread 1 waits at the entry while
thread 2 runs row 12 of the slot with thread 0 on band `u`; then thread 2 waits at the turn while
thread 1 climbs column 12 with thread 0 on band `v`. So the token moves from `u` to `v`. A token
at a band other than `u` must not take the row: entry selection makes it pass the entry with
thread 2 held at round `Y k - 4`, along a detour row and column of plane 02, with lag cells in
plane 12 and a bump in plane 01 for thread 0 running ahead. Ladder cells of plane 02 bring thread
0 back when it turns onto row 02 from a band between `u` and `v`. The last band of plane 01
shifts by one at the horizon; this makes one dead end, the designated wait `target`, which the
threads reach iff the token is at `n - 1`. Without the shift the table has no dead end at all
(`Unshifted`). The mechanism is described in
`docs/miscellany/2026-11-15-fable-entry-selection-for-three-lock-threads.adoc`.

## Proof

* Bridge (`bridge`, in `Table`): a position vector reads as six counters, and the maze and the
  counter machine of `Machine` with the flag `sh = true` (the shifted last band) reach the same
  dead ends.
* Soundness (`dead_imp`, in `Sound`): every reachable state satisfies the invariant `Inv`, open
  cells and one of seven families (`deg`, `start`, `lane`, `detour`, `phase1`, `phase2`, `turn`).
  Each family is closed under steps (`closure_deg` ..) and live: its states other than the final
  vector can step, except the target when `sh = true` (`live_deg` ..). Both hold for either value
  of `sh`. The target lies in a family only once the token has arrived (`tok_of_fam_target`).
* Completeness (`reach_target`, in `Run`; `target_dead`, in `InvBasic`): an honest run carries an
  arrived token from the origin to the target, slot by slot, and the target is stuck.
* `stuck_iff_deadEnd` of `Exclusion` turns dead ends of the maze into stuck states of its lock
  program.

Shared arithmetic is in `Slots` (slots), `Local` (passed slots) and `Cells` (cells by shape).

## Non-claims

The theorem is the correctness of the reduction. Three facts that Q449 needs are not formalized:
reachability in a digraph is NL-hard (cited below), `table n es` and the time expansion of
`Layering` are computable in logspace (on paper; the size of the table is in `Size`), and
logspace reductions compose (standard). Membership of the deadlock problem in NL is on paper too.
The spacing of the bands is fixed at `g = 12`; at `g = 10` the table has dead ends on three
nodes. These are model theorems over the coarse semantics of `Exclusion`. They make no claim
about a Rust source program or the explorer. The companion `Unshifted` concerns reachability of a
supplied vector in the table without the shift; it is not a second deadlock reduction.

## Citations

Register Q449, O155 (the paper proof) and O156 (this mechanization), 15 November 2026. The
shared-band table is from the RQ613a packet; the ladder cells are rule A of RQ615a. RQ616a
checked the table independently, with its own explorer, on all graphs with up to six nodes. Paper
proof: `docs/miscellany/2026-11-15-q449-entry-selection-proof.typ`.

NL-hardness of the source problem (RQ617a intake). Reachability from node `0` to node `n - 1` in
a digraph (GAP) is logspace complete for NL (N. Immerman, SIAM J. Comput. 16(4) (1987),
Theorem 1.1, credited to Savitch 1973; read in the author's manuscript). `stuck_iff_path` in
`Layering` composes this reduction with the time expansion of the digraph, so no renumbering
stays on paper. For `Sorted n es` directly: reachability in layered digraphs is hard for NL
under logspace mapping reductions (D. van Melkebeek and G. Prakriya, SIAM J. Comput. 48(3)
(2019), Proposition 3.4, p. 994). With the edges listed in topological order it is TAGAP,
complete for NL under two-way logspace reductions (J. Hartmanis and S. R. Mahaney, Cornell
TR 80-413 (1980), Theorem 3, p. 9; SIAM J. Comput. 10(2) (1981) 383-390). Numbering the
vertices layer by layer, adding node 0 before and node n - 1 after, and listing the edges in
lexicographic order gives `Sorted n es` with the same answer, in logspace (on paper).
-/

namespace Minerva.Process.Deadlock.EntrySelection

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Exclusion

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- The table reaches a dead end exactly when the graph reaches its last node. -/
theorem deadEnd_iff_reaches (hn : 2 ≤ n) (hs : Sorted n es) :
    (∃ k, CReach (table n es) k ∧ DeadEnd (table n es) k) ↔ Reaches n es := by
  rw [bridge, ← tok_iff_reaches]
  constructor
  · rintro ⟨s, hr, hd⟩
    exact (dead_imp n es hn hs hr hd).2.2
  · intro ht
    exact ⟨target n es, reach_target n es hn hs ht, target_dead n es hs⟩

/-- The three lock words of the table reach a stuck state exactly when the graph
reaches its last node. -/
theorem stuck_iff_reaches (hn : 2 ≤ n) (hs : Sorted n es) :
    system.closure (Stuck system Final) (root (realize (table n es))) ↔ Reaches n es := by
  rw [stuck_iff_deadEnd]
  exact deadEnd_iff_reaches n es hn hs

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.deadEnd_iff_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.deadEnd_iff_reaches

/-- info: 'Minerva.Process.Deadlock.EntrySelection.stuck_iff_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.stuck_iff_reaches
