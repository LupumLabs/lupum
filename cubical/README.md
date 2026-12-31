# Cubical

`cubical` provides mathematical primitives for cubical theory. It is
`no_std`, allocation-free, has no dependencies and requires Rust 1.98.

> **Standalone Use & Dependencies (`#![no_std]`, no `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`):**
> Use `cubical` standalone via `cargo add cubical@0.2.0` for finite cubical complexes, marked-box legality, chordality, and Euler count recursion.
> Zero runtime dependencies; no sibling crates or external services are required.

Today the crate holds one kernel, for finite cubical complexes given as
marked boxes. A box with `K` axes has positions `0..=extent[i]` on axis `i`.
A table of marks holds one Boolean per vertex in mixed radix order, axis 0
least significant; a vertex is legal when it is inside the box and marked.
This is a vector system `VSys (Fin K)` of
[`Minerva.Process.Cubes`](https://github.com/LupumLabs/lupum/blob/main/proofs/Minerva/Minerva/Process/Cubes/README.md)
whose legal set lies in the box. A set of axes is a `u32` mask.

| Function | Meaning | Lean name |
| --- | --- | --- |
| `cells`, `inside`, `index`, `decode` | the vertex count and the mixed radix numbering | |
| `legal`, `below`, `above` | legality of `v`, `t - 1(mask)` and `x + 1(mask)` | `legal`, `down`, `up` |
| `cube_below` | the cube below `t` in the axes `a` is legal | `Cube S t A` |
| `top_filling` | three legal squares at a vertex close to a legal cube | `CubeAxiom` |
| `pair_graph` | two first steps that can be taken in both orders | `PairAdj` of the shifted system |
| `eliminate`, `chordal` | greedy simplicial elimination; chordal pair graphs at every legal vertex | `ChordalAt`, `Chordal` |
| `diamond_free` | no diamond in the pair graph at any legal vertex | `DiamondFree` |
| `euler_at`, `euler_table` | the count recursion: 1 at a legal origin, 0 at an illegal one, elsewhere the alternating sum over the nonempty legal cubes below | `IsEulerTable` |
| `certified_table` | the table, filled only when the top-filling axiom and chordality hold | |
| `reach_table`, `dead`, `deadlock`, `witness` | the vertices that runs from the origin reach; no axis can step from a vertex; the least reached dead vertex other than the top; a run to a vertex, checked against the marks whatever table guides it | `Reached` |
| `forward`, `forward_table` | the forward cube axiom at every reached vertex; the table of the count recursion, filled only when that axiom holds | `ForwardCube` |

```rust
use cubical::{certified_table, index};

// Two axes of one step each, every vertex legal: one class everywhere.
let extent = [1, 1];
let table = [true; 4];
let mut out = [0i64; 4];
assert_eq!(certified_table(&extent, &table, &mut out), Ok(true));
assert_eq!(index(&extent, &[1, 1]).map(|c| out[c]), Ok(1));
```

Public functions validate their arguments once and refuse with `KernelError`:
more than `MAX_AXES` (16) axes, a vertex count that does not fit `usize`, a
table or buffer of the wrong length, a vertex outside the box, or a count
that does not fit `i64`. Masks with a bit at `K` or above name no set of
axes. `euler_table` writes cells in increasing index order, so on an
`Overflow` refusal the cells below the refused one are written and the rest
are untouched; `certified_table` leaves its buffer untouched when a check
fails. `reach_table` fills its buffer in index order, each vertex reading only
its predecessors, and `witness` trusts nothing of its guide: it checks every
vertex of the run it writes against the marks.

Cost: `cube_below` scans all `2^K` masks, and the count recursion asks it
once per mask at each vertex, so a table costs on the order of `4^K` mask
tests per vertex. That is fine to about six axes.

## What is proved, and where

The Lean theory in
[`proofs/Minerva/Minerva/Process/Cubes/`](https://github.com/LupumLabs/lupum/blob/main/proofs/Minerva/Minerva/Process/Cubes/README.md)
is machine-checked. It proves, about the mathematical definitions, that a
table of the count recursion counts the run classes under the top-filling
axiom when every pair graph is chordal
(`Cubes.eulerTable_eq_classes_of_chordal`, through `I2_of_chordal`), and with
three threads under the top-filling axiom alone
(`eulerTable_eq_classes_three`).

The code is proved through its unpatched translation to Lean with the pinned
Charon and Aeneas toolchain; the proofs are in
[`proofs/MinervaExtract/Cubical/`](https://github.com/LupumLabs/lupum/blob/main/proofs/MinervaExtract/Cubical/README.md).
The translation itself is assumed, not proved. About the translated functions,
against the vector system of the marked box:

- if `certified_table` returns `Ok(true)`, `out` holds the number of run
  classes to every vertex of the box (`certified_table_sound`);
- the four checks decide: `top_filling` the top-filling axiom, `chordal`
  chordality of the pair graph at every legal vertex, `diamond_free` the
  absence of diamonds, and `eliminate` whether a symmetric irreflexive matrix
  has a perfect elimination order;
- when `certified_table` returns `Ok(b)`, `b` is false exactly when the
  top-filling axiom fails or some pair graph is not chordal, and then `out` is
  untouched (`certified_table_false_iff`, `certified_table_false`); it returns
  `Ok` only on admitted inputs with an `out` of one cell per vertex: after the
  admission checks, an `out` of another length is refused with `Length` before
  the top-filling and chordality checks;
- no public function of `table.rs` panics or diverges, on any input
  (`kernel_never_panics`).

About the reach functions, in the same terms:

- the table of `reach_table` marks exactly the vertices that runs from the
  origin reach (`reach_table_sound`);
- `deadlock` returns `None` exactly when every reached dead vertex is the top,
  and otherwise the least reached dead vertex other than the top
  (`deadlock_none`, `deadlock_some`);
- a run returned by `witness` is a run of the marked box whatever the guide
  (`witness_sound`); with the table of `reach_table` as guide, a run is
  returned exactly for reached vertices (`witness_complete`);
- none of the four panics or diverges (`reach_never_panics`).

The reach table, like the marks, is dense: one cell per vertex of the box.

About `forward` and `forward_table`, in the same terms: `forward` decides the
forward cube axiom at every reached vertex (`forward_spec`); when
`forward_table` returns `Ok(true)`, `out` holds the number of run classes to
every vertex of the box (`forward_table_sound`), its verdict is the axiom
(`forward_table_iff`), and `Ok(false)` leaves `out` untouched
(`forward_table_false`); neither panics. They exist because
`certified_table` refuses some lock programs whose count table is exact: two
pairs of threads on two locks give a pair graph that is not chordal, while the
forward cube axiom, which every lock program satisfies, still gives the count.
Conversely the box `111` with `101` alone illegal is top-filling with chordal
pair graphs and not forward, so neither certificate implies the other.

Nothing is proved about compilation or native execution, and nothing bounds
time or space: the tables are dense and `cube_below` scans every mask.

The code keeps the shape these translators accept: free functions, one
`while` loop per function with a stop flag and a single return, explicit
matches, checked arithmetic or a local guard that rules overflow out.

## Verification

```sh
cargo +1.98.0 test -p cubical --locked
cargo +1.98.0 clippy -p cubical --all-targets --locked -- -D warnings
(cd proofs && lake build Cubical)
```

The tests compare every public function with brute-force references written
from the Lean definitions (`tests/common/mod.rs`): on every table of the boxes
`111` and `211`, on random tables of two to four axes with proptest, and on
named exhibits (a four-cycle, a diamond, a hollow cube, the full box). Where
the top-filling axiom and chordality hold, the filled table equals a
brute-force count of run classes. Greedy elimination is compared with a
brute-force chordality test on every graph of up to six vertices (the
chordal counts are those of OEIS A058862), and `tests/api.rs` covers the
numbering and every refusal. `tests/reach.rs` compares `reach_table`, `dead`,
`deadlock` and `witness` with a breadth-first search over vertex vectors on
every table of a few small boxes, on pseudo-random tables of up to four axes,
on named systems (three dining philosophers) and on every refusal. `tests/tally.rs` compares
`forward` and `forward_table` with brute force (the axiom tested from its
definition, run classes counted by merging runs that differ by an exchange of
adjacent letters) on every table of two small boxes, on pseudo-random tables and
lock programs of up to four axes, on named systems and on every refusal.

Licensed under either Apache License 2.0 or the MIT license.
