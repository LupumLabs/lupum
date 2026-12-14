# A clock and one thread per counter

`Minerva.Process.Deadlock.Clock` simulates a nondecreasing counter machine by straight-line lock
threads (register Q480, the REACH half; O169). For a machine with `k` counters bounded by `n` and
a list of checks `cs`, the maze `table n cs : Maze (Fin (k + 1))` has a clock and one thread per
counter, and it reaches the vector `goal n cs` iff the machine accepts (`Main`). Through
`Exclusion` and `ExclusionBoundary` the lock words `realize (table n cs)` reach the block
boundaries of the goal iff the machine accepts. A cover of the table by 35 products per pair of
threads gives the same result with `35 (k + 1)²` locks (`Few`, register O176), and product mazes
under an ordering discipline keep their dead ends as stuck states (`RealizeStuck`,
`CoverStuck`, register O172).

## State

15 modules, 4,627 lines, no `sorry`, no `native_decide`, no `set_option`. Every public theorem
is guarded in its own file (155 `#guard_msgs` blocks); no guard admits an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. Outside the subtree the development imports one
Process leaf, `Deadlock.ExclusionBoundary` (from `Defs` and `Realize`), and three Mathlib tactic
modules (from `Arith`). The `Process.lean` root imports no module of the subtree; the
`Minerva.Process.*` glob builds them.

## Theorems (`Main`)

```
theorem cReach_goal_iff : CReach (table n cs) (goal n cs) ↔ Accepts n cs
theorem gReach_goal_iff :
    Grid.GReach (realize (table n cs)) (fun i => boundary (table n cs) i (goal n cs i)) ↔
      Accepts n cs
theorem length_steps_le (i : Fin (k + 1)) :
    ((table n cs).steps i).length ≤ (cs.length + 2) * (2 * span k n + 20) * k
```

`cs : List (Check k)` is a nondecreasing counter machine with `k` counters bounded by `n`
(BGNS24, Section 3.4); `Accepts` is its acceptance. `realize` gives well formed, balanced lock
words that acquire no lock twice, each lock used only by the two threads of its pair
(`Exclusion.key_mem_word`). So reaching a supplied position vector of `K` straight-line lock
threads, parameterized by `K`, is at least as hard as Accepting NNCCM, which is XNLP-complete
(BGNS24, Theorem 14, cited).

Not in Lean: the hardness of the source (cited); that the map is computable in space
`O(log N) + f(k)` (a hand argument: every cell is a Boolean combination of linear comparisons and
a scan of the checks); membership in XNLP. Nothing about stuck states: rejected choices leave
dead ends, so this is not a reduction to deadlock reachability. The number of locks of
`realize (table n cs)` is not bounded by a function of `k`; `Few` below bounds it.

## Map

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `Defs` | 230 | 5 | `Check`, `AcceptsFrom`, `Accepts`; `lead`, `row`, `win`, `horizon`, `rounds`; cells `Band`, `OnRow`, `Unary`, `Strip`, `Core`; `table`, `goal` |
| `Word` | 268 | 12 | round-robin words: `val_mid`, `val_round`, `step_mid`, `val_near`; any maze: `legal_of_cReach`, `le_of_steps` |
| `Arith` | 199 | 16 | leads and rows as linear facts; `scale_inj` (two scales determine both values), `lead_sep`, `div_band` |
| `Sound` | 516 | 21 | labels read from the clock planes; `cy_pos`, `lab_step`, `sample_passes`, `sound` |
| `Complete` | 574 | 20 | `full_round`, `box_reach`, `stable_step`, `row_raise`, `complete_from`, `complete` |
| `Main` | 129 | 8 | the theorems above and sizes |
| `Wait` | 179 | 6 | `Blocked`, `not_deadEnd_of_rank` (a state whose waits decrease a rank is no dead end), `no_deadEnd_nil` (without checks the table reaches no dead end) |

## Method

Statement first (`Defs`, checked numerically before any proof), then two independent halves.

* Soundness goes backwards along a run to the goal: if the clock has not ended round
  `win i + 2`, the machine accepts the checks from `i` on, starting at the labels (the lead of
  each thread, rounded down). Labels never decrease; at the step that ends the round the labels
  of the new vector pass check `i`, because a failing pair would stand in a strip.
* Completeness is the honest run. `box_reach`: between two vectors of round ends, if every
  vector in between has a legal round towards the upper one, the upper one is reached. So a
  stable clock round and a row are each one application, with no scheduling in the proof.

Before the proofs, the definitions were compared with an independent decider on 73 machines with
`k ≤ 2` (602,607 states, no disagreement), and an audit of the RQ619a packet found `table` and
`goal` equal to the packet's tables cell for cell on five machines. Those checks are not part of
the subtree.

## Sources

The table is the one-representative construction of the RQ619a research packet of 15 November
2026 (its linear proof, kept outside the repository), restated; this proof was written
independently against the same table. Differences: a check naming a value above `n` excludes
nothing here; soundness needs no separate lemma that labels are monotone over paths, it is one
inequality per step; `scale_inj`, Lemma 1 of the packet, has a direct proof.

H. L. Bodlaender, C. Groenland, J. Nederlof, C. M. F. Swennenhuis, Parameterized problems complete
for nondeterministic FPT time and logarithmic space, Information and Computation 300 (2024)
105195.

## Few locks (`Product`, `Cover`, `CoverSound`, `CoverComplete`, `Realize`, `Few`)

The table is covered by 35 products of value sets per pair of threads, and a product needs one
lock, so the number of locks is bounded with the number of threads (register O176).

```
theorem cReachP_goal_iff : CReach (tableP n cs).toMaze (goal n cs) ↔ Accepts n cs
theorem gReachP_goal_iff :
    Grid.GReach (tableP n cs).realize (fun i => (tableP n cs).boundary i (goal n cs i)) ↔
      Accepts n cs          -- lock type Fin (k + 1) × Fin (k + 1) × Fin 35
theorem card_locks (k : ℕ) : Fintype.card (Fin (k + 1) × Fin (k + 1) × Fin 35) = 35 * (k + 1) ^ 2
```

`gReachP_goal_iff` is `cReachP_goal_iff` composed with the general product realization
`PMaze.cReach_iff_gReach_boundary` (`Realize`). So reaching a supplied position vector of `K`
straight-line lock threads over at most `35 K²` locks is at least as hard as Accepting NNCCM with
`K - 1` counters. The words re-acquire locks after release; they are well formed and balanced,
not acquire-once. 35 is what the cover uses, not a minimum.

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `Product` | 121 | 2 | `PMaze` (step words and `N` products per pair), `toMaze`; `cReach_of_coversWalls` (a maze that excludes every wall of another reaches only what the other reaches); `cReach_goal_of_mid` (a maze that excludes no pair on a run to `g` keeps `g`) |
| `Cover` | 119 | 0 | the 35 products of a clock plane (`ClockA`, `ClockB`) and the 5 of a plane of two counter threads (`PairA`, `PairB`); `tableP` |
| `CoverSound` | 348 | 25 | `coversWalls`, `soundP` |
| `CoverComplete` | 329 | 8 | `clock_sub`, `mid_bounds`, `pair_mid`, `mid_avoid`, `completeP`, `cReachP_goal_iff` |
| `Realize` | 987 | 25 | lock words of a product maze (one lock per product, acquired again after release); block-boundary transfer, `wf_realize`, `balanced_realize`, lock names; the block, held-set and commitment layer used by `RealizeStuck` |
| `Few` | 64 | 2 | `gReachP_goal_iff`, `card_locks` |

Why it works. Soundness needs only the walls: a pair excluded by `table` one step from a pair it
allows. Next to a band the difference of the two counters is 9 or 2 modulo the spacing 10, which
no band and no row cell has, so twenty residue products catch them; the other walls sit at the
origin, at a row or in a window, and rows and windows of different checks can share a product
because they are a period apart. In a plane of two counter threads a product also excludes pairs
that mix two checks; no run to the goal stands on one (`pair_mid`), so completeness survives.
Before the proofs, the walls were checked covered on three instances (10,951 walls) and the
verdicts of `tableP` and of its lock words compared with `table` on 60 and five machines.

## Stuck states of product mazes (`RealizeStuck`, `CoverStuck`)

Register O172. `PMaze.Disc`: a block acquires its entered products in increasing index; if `x`
enters `c` and `c'` in one step and the partner at some value holds `c'` and enters `c` next,
both pairs allowed, then `c'` has the smaller index. `PMaze.stuck_iff_deadEnd`: under `Disc` the
lock program of a product maze reaches a stuck state iff the maze reaches a dead end; the
direction from a dead end to a stuck state uses no discipline. Before the proof the statement
was checked on all product mazes of two threads with small sides (40,960, no mismatch under the
discipline, 9,120 without it) and on 16,640 of three threads.

`CoverStuck`: if a second maze with the same words excludes every wall of `M` (`CoversWalls`) and
no pair standing on a vector `M` reaches (`Avoids`), the two reach the same vectors and have the
same dead ends (`cReach_iff_of_cover`, `deadEnd_iff_of_cover`). With `RealizeStuck`:

```
theorem PMaze.stuck_iff_of_cover [Finite Θ] (hst : ∀ i, P.steps i = M.steps i)
    (hirr : ∀ i p q, ¬M.bad i i p q) (hw : CoversWalls M P.toMaze) (ha : Avoids M P.toMaze)
    (hD : P.Disc) :
    system.closure (Stuck system Final) (root P.realize) ↔ ∃ k, CReach M k ∧ DeadEnd M k
```

So a table needs only a product cover with these three properties to get a lock program with one
lock per product and the same deadlock answer. No such cover is stated here for `table`, for a
deadlock table or for the entry-selection table.

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `RealizeStuck` | 428 | 1 | `PMaze.Disc`, `PMaze.stuck_iff_deadEnd` |
| `CoverStuck` | 136 | 4 | `Avoids`, `cReach_of_avoids`, `cReach_iff_of_cover`, `deadEnd_iff_of_cover`, `PMaze.stuck_iff_of_cover` |

The generic parts (`PMaze`, the two transfer lemmas of `Product`, the realization and its stuck
form) live under `Clock` with namespace `Minerva.Process.Deadlock.Clock`; moving them beside
`Exclusion` would rename their declarations and is left to a separate slice.
