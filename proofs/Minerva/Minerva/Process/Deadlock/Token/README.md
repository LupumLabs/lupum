# A clock, a token and one thread per counter

`Minerva.Process.Deadlock.Token` simulates a nondecreasing counter machine by straight-line lock
threads whose only dead end is reached iff the machine accepts (register Q480, the STUCK half;
O190). For a machine with `k + 1` counters bounded by `n` and a list of checks `cs`, the maze
`Token.table n cs : Maze (Fin (k + 3))` has a clock C, a token thread P and one thread per
counter (`Main`). `Clock` (the REACH half) reduces the same machines to reaching a supplied
vector; its rejected choices leave dead ends, so it says nothing about deadlock.

## State

16 modules, 4,533 lines, no `sorry`, no `native_decide`, no `set_option`. Every public theorem is
guarded in its own file (156 `#guard_msgs` blocks); no guard admits an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. Outside the subtree the development imports
the Process leaf `Deadlock.RoundRobin` (from `Defs` and `RunSegment`) and `Clock.Wait` (from
`LiveShape`), and through them `Clock.Word`, `Clock.Defs` and `Exclusion`. The `Process.lean`
root imports no module of the subtree; the `Minerva.Process.*` glob builds them.

## Theorems (`Main`)

```
theorem deadEnd_iff (σ : Fin (k + 3) → ℕ) :
    CReach (table n cs) σ ∧ DeadEnd (table n cs) σ ↔ σ = target n cs ∧ Accepts n cs
theorem stuck_iff_accepts :
    system.closure (Stuck system Final) (root (realize (table n cs))) ↔ Accepts n cs
theorem length_steps_le (i : Fin (k + 3)) :
    ((table n cs).steps i).length ≤ (cs.length + 1) * (40 * n + 40) * (k + 2)
```

`cs : List (Check (k + 1))` is a nondecreasing counter machine with `k + 1` counters bounded by
`n`. P carries the number of checks passed as its lead over the clock; a check is two rules, and
P takes the row of a rule unless the guarded counter thread stands in the rule's box. The table
has exactly one dead end among all vectors with no excluded pair (`live`), a wait cycle through
every thread, and it is reached iff the machine accepts. So deciding whether `K` straight-line
lock threads (well formed, balanced, acquire-once, each lock used only by the two threads of its
pair) can reach a stuck state, parameterized by `K`, is at least as hard as Accepting NNCCM,
which is XNLP-complete (BGNS24, Theorem 14, cited).

Not in Lean: the hardness of the source (cited); computability of the map in space
`O(log N) + f(k)` (a hand argument, as for `Clock`); membership in XNLP; machines without
counters; any bound on the number of locks in terms of `k` (no product cover of `Token.table`
is known, register Q496).

## Map

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `Defs` | 227 | 2 | constants, cells `LegalP`, `LegalR`, `BadP`, `BadR`, `table`, `target`, `Legal` |
| `SoundArith`, `SoundRun`, `Sound` | 1,094 | 40 | `sound`: a run to `target` gives an accepting computation (backward along the run: token band and counter labels) |
| `RunSegment`, `CompleteCells`, `CompleteMoves`, `CompleteStops`, `Complete` | 1,538 | 55 | `deadEnd_target`, `complete`: the honest run through stops where P is one step into its round |
| `LiveArith`, `LiveCells`, `LiveShape`, `LiveHold`, `LiveChase`, `Live` | 1,545 | 53 | `live`: a vector with no excluded pair, an unfinished thread and no enabled thread is `target` |
| `Main` | 129 | 6 | the theorems above |

The round-robin lemmas live beside `Exclusion` in `Deadlock.RoundRobin` (360 lines, 18 guards):
`val_mid`, `step_mid`, `pos_cases`, `full_round`, `box_reach` restate `Clock.Word` and
`Clock.Complete` for any maze whose words repeat one round. `Clock` is not rebased on them
(register O191).

## Method

The definitions come from a table found by exact search (the Q480 stuck-table note, outside the
repository). Before any proof they were checked numerically: cells equal to the search's
formulas on 58 machines; exactly one static dead end on 36 machines; reachable dead ends equal
to the target iff an independent decider accepts on 26 machines; no failure. Then three frozen
statements (`sound`, `complete`, `live`), with `Main` assembled from them beforehand. Those
checks are not part of the subtree.

Where the proofs left the hand arguments:

* Completeness: round ends are not enough. At a failing rule the guard stands in the box whenever
  P and the guard are both at round ends; the run uses stops with P one step into its round. The
  order of the last moves does not matter.
* Liveness: not by listing cycles. Some thread is held by C (else a rank decreases along every
  wait, `Clock.not_deadEnd_of_rank`); C held by a counter thread is impossible; C held by P forces
  the target. `live` needs no bound on the positions.
* Soundness: only two "never recovers" facts were needed (a counter thread at 0 against a clock
  at 2 or more; the clock at 0 against P at 3 or more).

## Sources

H. L. Bodlaender, C. Groenland, J. Nederlof, C. M. F. Swennenhuis, Parameterized problems complete
for nondeterministic FPT time and logarithmic space, Information and Computation 300 (2024)
105195, Section 3.4 and Theorem 14.
