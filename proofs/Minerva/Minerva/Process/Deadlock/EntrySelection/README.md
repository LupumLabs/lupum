# Entry selection

`Minerva.Process.Deadlock.EntrySelection` reduces reachability in a sorted DAG to deadlock of
three lock threads (register Q449, O156). For `n ≥ 2` nodes and a strictly sorted list `es` of
upward edges, the three-thread exclusion maze `table n es` reaches a dead end, and the lock
program that realizes it a stuck state, iff node `n - 1` is reachable from node `0` (`Main`).
The directory also holds the table without the shift (register Q467, `Unshifted`), the size of
its lock program (O160, `Size`), the failure of spacing ten (O158, `Spacing`), the corollary for
reachability in an arbitrary digraph (`Layering`, the GAP corollary of the RQ617a intake) and
its padded form, whose `k`-th pair is arithmetic in `k` (O166, `LayeringPad`).

## State

30 modules, no `sorry`, no `native_decide`, no `set_option`. Every public theorem is guarded in
its own file (154 `#guard_msgs` blocks); helpers used only in their own module are private. The
two theorems of `Main`, the three of `Layering`, the seven of `LayeringPad`, the four of
`Unshifted`, the five of `Size` and `tableG_twelve`, `spacing_ten_deadEnd`, `spacing_ten_fails` of
`Spacing` depend on `propext`, `Classical.choice` and `Quot.sound` only
(`spacing_ten_unreachable` on `propext`, `spacing_ten_sorted` on none); no guard admits any other
axiom.

Outside the subtree the development imports two Process leaves: `Deadlock.Exclusion` (from
`Defs`) and `Deadlock.ExclusionBoundary` (from `Unshifted`, for `gReach_goal_iff`). The
`Process.lean` root imports no module of the subtree; the `Minerva.Process.*` glob builds them.

Fixed before the proof and unchanged character for character: the statements of the two
theorems of `Main`, `table`, `excluded`, `word`, everything in `Defs`; for Q467, the statements
and definitions of `Unshifted` (`legal01U`, `excludedU`, `tableU` with its data fields, `goal`,
the four theorems), fixed by Fable; for the GAP corollary, `expandSize`, `link`, `expand` and
the three theorems of `Layering`, fixed by Fable. Q467 generalized the machine layer instead of
copying it: the definitions of `Machine` and `Inv` take a flag `sh : Bool` (is the last band of
plane 01 shifted), read only by `Shifted`, and every proof module is proved once for both values
(below).

Before landing, the machine and the invariant were checked numerically on both tables and on all
graphs with two and three nodes: Prop cells equal Boolean cells; the shifted table has the
explorer's 12,784 and 156,192 reachable states, the target its only dead end, reached exactly on
positive graphs; the unshifted table has no dead end and reaches the goal exactly on positive
graphs; every family has no closure and no liveness failure on the states of `Inv` (the target
excepted when shifted). Those checks are not part of the subtree.

## Target

`Main.lean` (Q449):

    theorem deadEnd_iff_reaches (hn : 2 ≤ n) (hs : Sorted n es) :
        (∃ k, CReach (table n es) k ∧ DeadEnd (table n es) k) ↔ Reaches n es
    theorem stuck_iff_reaches (hn : 2 ≤ n) (hs : Sorted n es) :
        system.closure (Stuck system Final) (root (realize (table n es))) ↔ Reaches n es

`Unshifted.lean` (Q467):

    theorem no_deadEnd_unshifted (hn : 2 ≤ n) (hs : Sorted n es) :
        ¬∃ k, CReach (tableU n es) k ∧ DeadEnd (tableU n es) k
    theorem cReach_goal_iff (hn : 2 ≤ n) (hs : Sorted n es) :
        CReach (tableU n es) (goal n es) ↔ Reaches n es
    theorem not_stuck_unshifted (hn : 2 ≤ n) (hs : Sorted n es) :
        ¬system.closure (Stuck system Final) (root (realize (tableU n es)))
    theorem gReach_goal_iff (hn : 2 ≤ n) (hs : Sorted n es) :
        Grid.GReach (realize (tableU n es)) (fun i => boundary (tableU n es) i (goal n es i)) ↔
          Reaches n es

`gReach_goal_iff` reads `cReach_goal_iff` on the lock words: `boundary M i t` (in
`ExclusionBoundary`) counts the letters of the first `t` blocks of thread `i`, and
`cReach_iff_gReach_boundary` applies since `goal n es` lies inside the words.

`Layering.lean` (the GAP corollary), for a digraph `E` on `m` nodes and its time expansion
`expand m E s t` on `expandSize m = m * m + 2` nodes:

    theorem expand_sorted (hs : s < m) (ht : t < m) :
        Sorted (expandSize m) (expand m E s t)
    theorem expand_reaches (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
        Reaches (expandSize m) (expand m E s t) ↔
          Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t
    theorem stuck_iff_path (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
        system.closure (Stuck system Final)
            (root (realize (table (expandSize m) (expand m E s t)))) ↔
          Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t

`LayeringPad.lean` (O166), the padded expansion on `expandSizeP m = 2 * (m * m) + 3` nodes (node
`q` of `expand` is `2 * q`, its sink twin `2 * q - 1`; every potential link once, into its
target when it is a link, into the twin otherwise), with `padLength m = m + (m - 1) * (m * m) + m`:

    theorem expandP_sorted : Sorted (expandSizeP m) (expandP m E s t)
    theorem expandP_reaches_iff (hs : s < m) (ht : t < m) :
        Reaches (expandSizeP m) (expandP m E s t) ↔ Reaches (expandSize m) (expand m E s t)
    theorem expandP_reaches (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
        Reaches (expandSizeP m) (expandP m E s t) ↔
          Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t
    theorem stuck_iff_pathP (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
        system.closure (Stuck system Final)
            (root (realize (table (expandSizeP m) (expandP m E s t)))) ↔
          Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t
    theorem expandP_eq_map : expandP m E s t = (List.range (padLength m)).map (padPair m E s t)
    theorem expandP_length : (expandP m E s t).length = padLength m
    theorem expandP_getElem (k : ℕ) (hk : k < (expandP m E s t).length) :
        (expandP m E s t)[k] = padPair m E s t k

`Size.lean` (O160), for `1 ≤ n` and `L = es.length`:

    theorem rounds_le (hn : 1 ≤ n) (i : Fin 3) :
        rounds n es i ≤ 24 * n * es.length + 12 * n + 18
    theorem length_realize_le (i : Fin 3) :
        (realize (table n es) i).length ≤ 4 * rounds n es i * (rounds n es 0 + 1)
    theorem length_realize_le_poly (hn : 1 ≤ n) (i : Fin 3) :
        (realize (table n es) i).length ≤ (64 * n * (es.length + 1)) ^ 2
    theorem card_locks_le :
        (locks (realize (table n es))).card ≤
          rounds n es 0 * rounds n es 1 + rounds n es 1 * rounds n es 2 +
            rounds n es 0 * rounds n es 2
    theorem card_locks_le_poly (hn : 1 ≤ n) :
        (locks (realize (table n es))).card ≤ 3 * (32 * n * (es.length + 1)) ^ 2

`Spacing.lean` (O158): `tableG g n es` is `table` with the spacing `g` free.

    theorem tableG_twelve : tableG 12 n es = table n es
    theorem spacing_ten_fails :
        ¬((∃ k, CReach (tableG 10 3 [(1, 2)]) k ∧ DeadEnd (tableG 10 3 [(1, 2)]) k) ↔
          Reaches 3 [(1, 2)])

with `spacing_ten_sorted`, `spacing_ten_unreachable`, `spacing_ten_deadEnd` (the dead end
`(43, 39, 25)` after a run of 107 steps, checked by `decide +kernel`).

## The flag

`Shifted n es sh w a := sh = true ∧ w + 1 = n ∧ horizon + span + 1 ≤ a` is the shifted part of
the last band; `Band01 n es sh` is band `w` with lead `12 w` or `12 w + 1` off it and `12 w + 1`
or `12 w + 2` on it. `Cell01`, `Open01`, `MStep`, `MReach`, `MDead`, `Legal`, `FamLane`, `Fam`,
`Inv` and `Lane.Ctx` take `sh` after `n es`; the proof modules bind it implicitly. With
`sh = true` they are the definitions of record (the bridge `table_reads`). The ends specialize:
`target_dead`, `reach_target`, `bridge` (shifted); `Unshifted` (unshifted). In between,
`live_lane` excepts the target only when `sh = true`, `dead_imp` returns `sh = true`, and
`reach_horizon` and `tok_of_fam_horizon` serve both.

## Map

| Module | Content |
|---|---|
| `Defs` | Boolean cells, slots, rounds, `Sorted`, `Reaches` (definitions of record) |
| `Machine` | flag `sh`, `Shifted`, Prop cells, `Cfg`, `MStep`, `origin`, `fin`, `target`, `MReach`, `MDead`, `Tok` |
| `Graph` | `sorted_lt`, `tok_zero`, `tok_succ`, `tok_mono`, `tok_lt`, `tok_iff_reaches` |
| `Slots` | slot arithmetic: `Y_sep`, `Z_bounds`, `slot_cmp`, `slot_eq`, `nums`, `slot_facts`, `tok_pos` |
| `Cells` | open cells by shape: `cell01_of_open` .., `open01_off`, `open01_band` .. `open02_ladder` |
| `Table` | `excluded`, `word`, `table`, `length_word`, `count_word`; `Reads`, `table_reads`, `cfg`, `cReach_iff`, `bridge_of`, `bridge` |
| `Run` | `reach_horizon`, `reach_target`; helpers in `Honest` (the lane state, run combinators, slot runs) |
| `Inv` | `Wf`, `Legal`, `Near`, `On`, `Passed`, families `FamDeg` .. `FamTurn`, `Inv` |
| `Local` | passed slots: `passed_exists`, `passed_unique`, `passed_before_turn`, `passed_after_turn` |
| `InvBasic` | `wf_step`, `legal_step`, `inv_origin`, `tok_of_fam_target`, `tok_of_fam_horizon`, `target_dead`, `go02` .. |
| `SoundStart`, `SoundDeg`, `SoundPhase1`, `SoundPhase2`, `SoundTurn` | `closure_<fam>`, `live_<fam>`; helpers in `Start`, `Deg`, `Phase1`, `Phase2`, `Turn` |
| `SoundLaneLocal`, `SoundLaneClosure`, `SoundLaneLive`, `SoundLane` | family `lane`; helpers in `Lane` (`shift_edge`, `Ctx`, `close02` ..) |
| `SoundDetourLocal`, `SoundDetourStep`, `SoundDetourLive`, `SoundDetour` | family `detour`; helpers in `Detour` |
| `Sound` | `inv_of_reach`, `dead_imp` |
| `Main` | the two theorems of Q449, the full account in the header, the axiom guards |
| `Layering` | `expandSize`, `link`, `expand` (the time expansion of a digraph), `expand_sorted`, `expand_reaches`, `stuck_iff_path`; short walks by pigeonhole (private); imports `Main` |
| `LayeringPad` | `expandSizeP`, `padLink`, `expandP` (every potential link of the expansion once, into its target or the target's sink twin), `padLength`, `padPair` (the k-th pair by arithmetic); `expandP_sorted`, `expandP_reaches_iff`, `expandP_reaches`, `stuck_iff_pathP`, `expandP_eq_map`, `expandP_length`, `expandP_getElem`; imports `Layering` |
| `Unshifted` | `legal01U`, `excludedU`, `tableU`, `goal`, the four theorems of Q467; imports `Main` and `ExclusionBoundary` |
| `Size` | `rounds_le`, `length_realize_le`, `length_realize_le_poly`, `lockOf`, `locks`, `card_locks_le`, `card_locks_le_poly`; imports `Table` |
| `Spacing` | `spanG` .. `tableG` (the table with spacing `g` free), `tableG_twelve`, `spacing_ten_*`; imports `Table` |

Generic facts about mazes live in `Exclusion`, not here: `length_word_le` and `mem_word` (used by
`Size`), `stuck_iff_deadEnd` (used by `Main`, `Unshifted`), the block layer and
`cReach_iff_gReach_boundary` of `ExclusionBoundary` (used by `Unshifted`). `lockOf` in `Size`
repeats `DepthTwoBlocks.lockOf` (`Depth2Blocks`), noted in its header. `Spacing` repeats
`count_rep`, `count_word` and `lt_of_excluded` of `Table` in parametric form, on purpose.

Counters (see `Machine.lean`): `xij` is the counter of thread `i` against thread `j`. Explorer
names: `a' = x02`, `a = x01`, `b = x10`, `b' = x12`, `c = x21`, `c' = x20`.

Build order: `Defs Machine Graph Slots Cells Table Run Inv Local InvBasic SoundStart SoundDeg
SoundLaneLocal SoundLaneClosure SoundLaneLive SoundLane SoundDetourLocal SoundDetourStep
SoundDetourLive SoundDetour SoundPhase1 SoundPhase2 SoundTurn Sound Main Layering LayeringPad
Unshifted Size Spacing`.

Guards per file (raw `#guard_msgs` counts): `Cells` 16, `Defs` 0, `Graph` 7, `Inv` 0, `InvBasic`
12, `Layering` 3, `LayeringPad` 7, `Local` 6, `Machine` 0, `Main` 2, `Run` 2, `Size` 5, `Slots`
24, `Sound` 2, `SoundDeg` 5, `SoundDetour` 2, `SoundDetourLive` 2, `SoundDetourLocal` 4,
`SoundDetourStep` 9, `SoundLane` 2, `SoundLaneClosure` 7, `SoundLaneLive` 1, `SoundLaneLocal` 10,
`SoundPhase1` 2, `SoundPhase2` 2, `SoundStart` 2, `SoundTurn` 2, `Spacing` 5, `Table` 9,
`Unshifted` 4; total 154.

## Sources of the mathematics

Register Q449, O155 (the paper proof) and O156 (this mechanization), 15 November 2026: the
explorer of record and its invariant explorer (families in Boolean form), the written proof per
family with its referee report, and the session note on the mechanism. The shared-band table is
from the RQ613a packet; the ladder cells are rule A of RQ615a; RQ616a checked the table
independently. The citations of `Main` and the GAP corollary of `Layering` are from the RQ617a
intake, sections 2 and 7; `LayeringPad` is register O166.

## Conventions

- The statements and definitions listed under State stay character for character.
- Shared facts live once: slot arithmetic in `Slots`, passed slots in `Local`, cells by shape in
  `Cells`, enabled steps and the stuck target in `InvBasic`. Helpers of a family live in its
  namespace (`Start`, `Deg`, `Lane`, `Detour`, `Phase1`, `Phase2`, `Turn`, `Honest`); the
  family lemmas `closure_<fam>`, `live_<fam>` take only the hypotheses their proofs use.
- One proof for both tables: a lemma about the machine takes `{sh : Bool}` unless it is about the
  target of the shifted table; never copy a module for one value of the flag.
- No `sorry`, no `native_decide`, no new axioms (`propext`, `Classical.choice`, `Quot.sound`
  only). Imports: specific Mathlib modules, never `import Mathlib` or `Mathlib.Tactic`.
- Every public theorem ends its file with a guard, in declaration order, generated from `lean`
  output; a new or renamed public theorem needs its block regenerated. Helpers used only in their
  module are `private`.
- Style: laconic docstrings, no em dashes, no declaration names ending in an apostrophe, lines at
  most 100 characters (the generated guard lines excepted), zero warnings.

## Technique notes

- `cases hst` on `MStep n es sh s t` gives the six step kinds, each with the `Open..` fact of the
  changed cell. `Open..` is five disjuncts (four free lines and the cell); the cell is a
  disjunction of named shapes with bounded existentials (slot `k < es.length`, band `w < n`).
- All facts are linear integer arithmetic once the definitions are unfolded: take `nums` and
  `slot_facts` (or `Z_eq`, `R0_eq` ..), unfold `Near`, `On`, `Shifted`, `Passed`, then `omega`.
  `Y n k` stays an atom; two slots are compared with `slot_cmp` or identified with `slot_eq`.
  Witnesses (slot, band, count of passed slots) are supplied by hand.
- The flag and `omega`: unfolded, `Shifted` is `sh = true ∧ ..`; `omega` uses the arithmetic of a
  positive `Shifted` and drops `sh = true`, but gets nothing from `¬Shifted`. Case on `Shifted`
  itself (`by_cases h : Shifted n es sh w a`) rather than on its arithmetic; a step into the
  shifted part starts at `a = horizon + span` (`Lane.shift_edge`); `open01_band` takes the
  arithmetic condition and holds for both flags, `open01_off` takes `¬Shifted`. When the flag is
  not fixed by the expected type (a `have` of a run), pass it: `run_iter n es (sh := sh) ..`.
- Keep lemmas small: one per step kind or per plane fact. `omega` slows down with many
  hypotheses; clear what a case does not need.
