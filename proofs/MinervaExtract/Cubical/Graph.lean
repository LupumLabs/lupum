import Cubical.GraphChordal
import Cubical.GraphDiamond

/-! # Pair graphs, the chordality check, the diamond check

The graph group of the extracted kernel: one `@[step]` triple per generated function
(`Cubical.GraphPair`, `Cubical.GraphChordal`, `Cubical.GraphDiamond`), and
`chordal_sound` and `diamond_free_spec`. Import this file. Names are in namespace `cubical`.

## Triples

Each holds on every input, except `row_at_spec` (needs `Admitted` and `i < K`; `graph_at`
calls it under its loop guard) and `graph_at_spec` (needs `Admitted`; every caller has it from
its own `admit`). Graph entries are read row by row, `(adj.val[i]!).val[j]!`.

* `table.row_at_spec`: entry `k` of the row is `PairAdj (shift (vert x)) i k`.
* `table.graph_at_spec`: entry `(i, j)` is `PairAdj ((denote extent marks).shift (vert x)) i j`.
* `table.pair_graph_spec`: `Ok adj` iff `Admitted`, then as `graph_at`; `Err` gives
  `¬ Admitted`.
* `table.chordal_spec`: `Ok b` iff `Admitted`, then `b = true → Chordal (denote extent marks)`
  (soundness only); `Err` gives `¬ Admitted`.
* `table.joined_spec`: `r = true ↔ Joined adj a b c` (all in range, a common neighbour `d`).
* `table.common_edge_spec`: `r = true ↔ CommonEdge adj a b` (in range, a common neighbour `c`
  joined with `a`, `b`).
* `table.diamond_free_from_spec`: `r = true ↔ DiamondFreeFrom adj a` (`a < K`, and no
  `b ≠ a` with `adj[a][b]` false has a common edge with `a`).
* `table.diamond_free_graph_spec`: `r = true ↔ DiamondFreeGraph adj` (every `a < K`).
* `table.diamond_free_spec`: `Ok b` iff `Admitted`, then `b = true ↔ DiamondFree (denote extent
  marks)`; `Err` gives `¬ Admitted`.

The loops have their own specs (`table.*_loop_spec`). Pure bridges: `pairAdj_shift_iff`
(`PairAdj` of the shifted system is legality of `x + 1_{a}`, `x + 1_{b}`, `x + 1_{a, b}`),
`pairAdj_masks_iff` (the same through the masks `2 ^ i`, `2 ^ j` and their union),
`chordalAt_of_perfectOrder`, `diamondFreeGraph_iff` (on a pair graph, the graph check is
`DiamondFreeAt`), `chordal_of_chordalBelow` and `diamondFree_iff_below` (a scan of every cell
of the box is a statement about every legal vector). -/
