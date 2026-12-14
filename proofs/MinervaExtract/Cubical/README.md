# The cubical kernel against vector systems

`Types.lean` and `Funs.lean` are the pinned, unpatched translation of the production kernel
`cubical/src/table.rs` (see [the boundary](mod.adoc)). The other modules here prove the generated
functions against the vector systems of
[`Minerva.Process.Cubes`](../../Minerva/Minerva/Process/Cubes/README.md). A box `extent` with a
table `marks` denotes `denote extent marks : VSys (Fin K)`: a vector is legal when it lies in the
box and its cell, in mixed radix order with axis 0 least significant, is marked (`Model`).
Declarations are in namespace `cubical`, beside the generated ones.

## What is proved

* The certified table counts run classes: if `certified_table extent marks out` returns
  `Ok true`, the output has `size extent` cells and the cell of every vector `t` of the box holds
  `classes (denote extent marks) t` (`certified_table_sound`). A verdict is given only on admitted
  inputs with a buffer of the right length (`certified_table_admitted`).
* The four checks decide: `top_filling` decides `CubeAxiom` (`top_filling_spec`), `chordal`
  decides `Chordal` (`chordal_spec`), `diamond_free` decides `DiamondFree`
  (`diamond_free_spec`), and `eliminate` decides whether a symmetric irreflexive matrix has a
  perfect elimination order (`eliminate_iff`, from `eliminate_sound` and, by Dirac's theorem in
  `Minerva.Process.Cubes.Dirac`, `eliminate_complete`). `cube_below` decides the legal cubes below
  a vector (`cube_below_spec`) and `legal` reads the denoted system (`legal_spec`).
* A verdict `Ok false` refutes a hypothesis: when `certified_table` returns `Ok b`, `b` is false
  exactly when the denoted system fails the top-filling axiom or some pair graph is not chordal
  (`certified_table_false_iff`), and then the buffer is unchanged (`certified_table_false`). An
  `Ok` verdict comes only with admitted inputs and a buffer of `size extent` cells; once the
  inputs are admitted, a buffer of another length is refused with `Length` before the
  top-filling and chordality checks.
* `euler_table` fills a table of the count recursion with no hypothesis on the system
  (`euler_table_sound`); the three checks together give least common extensions of run classes
  (`hasJoins_of_checks`).
* No public function of `table.rs` panics: each of the eighteen has a triple over all its arguments, so it
  returns `ok`, neither failing nor diverging, on every input (`table.<f>_total`;
  `kernel_never_panics`, their conjunction).
* The reach module: the reach table marks exactly the reached vectors of the box
  (`reach_table_sound`); `dead` decides `Dead`, no axis can step (`dead_spec`); `deadlock`
  answers `none` only if every reached dead vector is the top (`deadlock_none`), and otherwise
  the least reached dead vertex other than the top (`deadlock_some`), leaving the reach table in
  its scratch buffer (`deadlock_scratch`); whatever the guide, a run returned by `witness` is a
  run of the denoted system to the vertex of the given index (`witness_sound`), and with the
  reach table as guide a run is returned exactly for reached vertices (`witness_complete`).
  `reach_table`, `dead`, `deadlock` and `witness` never panic (`reach_never_panics`).
* The forward certificate: `forward` decides Droste's forward cube axiom of the denoted system,
  an axiom about its reached vectors (`forward_spec`); when `forward_table` answers `Ok true` the
  table holds the number of run classes at every vector of the box (`forward_table_sound`), its
  verdict is the axiom (`forward_table_iff`), a verdict `Ok false` leaves the table buffer as it
  was (`forward_table_false`), an error leaves the scratch buffer of `forward` as it was
  (`forward_err`), and neither function panics (`forward_total`, `forward_table_total`).
* The two certificates are incomparable. Four threads on two locks satisfy the forward axiom (as
  every lock program does, `forwardCube_lockSys` in `Process/Deadlock/LockSys`), and their pair
  graph at the origin is a chordless four-cycle; the box `111` with `101` alone illegal satisfies
  the top-filling axiom with chordal pair graphs (three axes) and not the forward axiom (`box110`
  in `Process/Cubes/Exhibits` is the same box with two axes exchanged). The two named boxes are
  FINITE CHECKS of `cubical/tests/tally.rs` (`four_threads_on_two_locks`,
  `one_one_one_without_one_zero_one`).

Each function has a `@[step]` triple; the group modules `Foundations`, `Graph`, `Count` and
`Reach` list them. 313 `#guard_msgs` blocks guard every public theorem; no guard admits an
axiom other than `propext`, `Classical.choice` and `Quot.sound`. The hand-written modules use no
`sorry`, no `native_decide` and no `set_option`; the generated ones set only the options Aeneas
emits. The ledger claim `CUBICAL-KERNEL-GENERATED-MODEL` covers the theorems about `table.rs`,
not yet the reach and tally modules.

## What is assumed

The translation: that the pinned Charon and Aeneas pipeline, with the Aeneas library models of
arrays, slices, scalars and loops, preserves the semantics of the Rust functions. That is not
proved here, and the Rust tests (`cubical/tests/`) corroborate it on finite inputs only.

## Limits

* Dense tables: `marks` holds one Boolean per vertex of the box, and at most sixteen axes are
  admitted; the reach table, the scratch buffer of `deadlock` and the guide of
  `witness` hold one Boolean per vertex too.
* `cube_below` scans every mask of axes, `2 ^ K` of them, and the count recursion asks it once per
  mask at each vertex, so a table costs on the order of `4 ^ K` mask tests per vertex. Nothing
  here bounds time or space.
* Nothing is claimed about compilation or native execution of the Rust code.

## Imports

These modules import `Minerva.Process.Cubes` directly (`Model` imports `Euler` and `Joins`,
`Certified` `JoinsAtoms`, `Complete` `Dirac`, `ReachWitnessPure` `Forward`, `Forward` `Count`),
since their statements are about its vector systems; nothing in `Minerva` imports them.
`../Cubical.lean` imports `Complete`, `Reach` and `Forward`, so `lake build Cubical` builds every
module.

## Map

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `Model` | 43 | 0 | `vert`, `size`, `pos`, `InBox`, `denote`, `axes`, `Admitted` |
| `FoundationsPure` | 776 | 58 | mixed radix (`radixProd`, `radixSum`), `pos` on the box, `digitsOf`; `down` and `up`; masks as sets of axes (`mem_axes`, `axes_bijOn`, `card_axes`) |
| `FoundationsIndex` | 506 | 21 | triples for `cells`, `admit`, `inside`, `place`, `offset`, `index`, `digits`, `decode`, `legal_at`, `legal`; `legal_spec` |
| `FoundationsMask` | 581 | 18 | triples for `fits`, `has`, `bit`, `span`, `lower`, `raise`, `below_at`, `below`, `above_at`, `above`, `card`, `odd`, `origin` |
| `Foundations` | 52 | 0 | the foundations group: its triples |
| `Eliminate` | 570 | 20 | triples for `covers`, `simplicial`, `pick`, `eliminate`; `eliminate_sound` |
| `Filling` | 421 | 14 | triples for `squares_at`, `filling_at`, `top_filling`; `top_filling_spec` |
| `GraphPair` | 246 | 8 | triples for `row_at`, `graph_at`, `pair_graph` against `PairAdj` of the shifted system |
| `GraphChordal` | 139 | 5 | the triple for `chordal`; `chordal_sound` |
| `GraphDiamond` | 516 | 13 | triples for `joined`, `common_edge`, `diamond_free_from`, `diamond_free_graph`, `diamond_free`; `diamond_free_spec` |
| `Graph` | 36 | 0 | the graph group: its triples |
| `CountCube` | 168 | 5 | triples for `cube_at`, `cube_below`; `cube_below_spec` |
| `CountSum` | 575 | 22 | `cellValue`, `eulerRec`; triples for `term`, `accumulate`, `narrow`, `euler_sum`, `euler_value`, `euler_at` |
| `CountTable` | 231 | 7 | `TableBelow`, `Refused`; the triple for `euler_table`; `euler_table_sound` |
| `Count` | 53 | 0 | the count group: its triples |
| `Certified` | 436 | 27 | the triple for `certified_table`; `certified_table_total`, `certified_table_admitted`, `certified_table_sound`, `certified_table_false`, `hasJoins_of_checks`; eighteen `table.<f>_total`, `kernel_never_panics` |
| `Complete` | 295 | 10 | `eliminate_complete`, `eliminate_iff`, `chordal_spec`, `certified_table_false_iff` |
| `ReachBack` | 153 | 4 | `Earlier`; triples for `table.reach.earlier`, `back` |
| `ReachTable` | 280 | 9 | `reached_iff`; triples for `reached_at`, `reach_table`; `reach_table_sound`, `reach_table_ok`, `reach_table_err`, `reach_table_total` |
| `ReachDead` | 509 | 21 | `Dead`, `DeadCell`; triples for `dead_at`, `dead`, `first_dead`, `deadlock`; `dead_spec`, `deadlock_none`, `deadlock_some`, `deadlock_scratch`, `deadlock_ok`, `dead_total`, `deadlock_total` |
| `ReachWitnessPure` | 227 | 15 | coordinate sums below `size`; `Replays`, `reached_pred`; the invariant `TraceInv` of the `trace` loop |
| `ReachWitness` | 434 | 11 | triples for `height`, `hop`, `trace`, `witness`; `witness_sound`, `witness_complete`, `witness_total` |
| `Reach` | 44 | 1 | the reach group: its statements; `reach_never_panics` |
| `ForwardPure` | 144 | 5 | `Lone`, `ForwardAt`; `forwardCube_iff_scan`, `forall_cell_iff`: the scan over the reached cells is `ForwardCube` |
| `Forward` | 696 | 19 | triples for `table.tally.lone_at`, `lone_third`, `lone_pair`, `forward_at`, `forward_on`, `forward`, `forward_table`; `forward_spec`, `forward_err`, `forward_ok`, `forward_table_sound`, `forward_table_iff`, `forward_table_false`, `forward_total`, `forward_table_total` |
