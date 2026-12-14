import Cubical.FoundationsMask

/-! # Foundations of the cube kernel

The foundations group: pure facts about `Cubical.Model` (`Cubical.FoundationsPure`) and one
`@[step]` triple per generated function of the group (`Cubical.FoundationsIndex`,
`Cubical.FoundationsMask`). Import this file. Names are in namespace `cubical`.

## Triples

Each holds on every input (so the function returns `ok`), except the three `_at` helpers,
which assume `Admitted extent marks`; every caller has it from its own `admit`. Bool results
are stated as `b = true ↔ P`; refusals as a match on `core.result.Result`.

* `table.cells_spec`: `Ok n`, `n = size`, iff `K ≤ 16 ∧ size ≤ Usize.max`; else `Err Axes`
  (when `16 < K`) or `Err Size` (when `K ≤ 16`, `Usize.max < size`).
* `table.admit_spec`: `Ok n`, `n = size`, iff `Admitted`; else `¬ Admitted` and `Axes`,
  `Size`, `Length`, the first check that fails.
* `table.inside_spec`: `b = true ↔ InBox extent (vert v)`.
* `table.place_spec`: `some (next, wider)` with `next = sum + digit * stride` and
  `wider = stride * (e + 1)`; `none` only when one of them or `e + 1` exceeds `usize`.
* `table.offset_spec`: `some c` gives `c = pos extent (vert v)` (any vertex); `none` gives
  `¬ (InBox ∧ size ≤ Usize.max)`.
* `table.index_spec`: `Ok c`, `c = pos`, iff `K ≤ 16 ∧ size ≤ Usize.max ∧ InBox`; else
  `Axes`, `Size`, or `Vertex` (box fits, vertex outside).
* `table.digits_spec`: `vert v = digitsOf extent c`, and for `c < size`, `InBox` and
  `pos extent (vert v) = c`.
* `table.decode_spec`: `Ok v` with `InBox`, `pos = c` iff `K ≤ 16 ∧ size ≤ Usize.max ∧
  c < size`; else `Axes`, `Size`, or `Vertex` (`size ≤ c`).
* `table.legal_at_spec` (needs `Admitted`): `b = true ↔ (denote extent marks).legal (vert v)`.
* `table.legal_spec`: `Ok b` iff `Admitted`, then `b = true ↔ legal (vert v)`; `Err` gives
  `¬ Admitted`. `legal_spec` is the statement against the denoted system.
* `table.fits_spec`: `b = decide (mask < 2 ^ K)`.
* `table.has_spec`: `b = mask.testBit i` (false from bit 32 on).
* `table.bit_spec`: `m = if i < 32 then 2 ^ i else 0`.
* `table.span_spec`: `s = if K ≤ 16 then 2 ^ K else 0`.
* `table.lower_spec`: `some d` iff `mask < 2 ^ K ∧ ∀ i ∈ axes K mask, 0 < vert t i`, and then
  `vert d = down (vert t) (axes K mask)`.
* `table.raise_spec`: `some u` iff `mask < 2 ^ K ∧ ∀ i ∈ axes K mask, vert x i < Usize.max`,
  and then `vert u = up (vert x) (axes K mask)`.
* `table.below_at_spec` (needs `Admitted`): `b = true ↔ mask < 2 ^ K ∧
  (∀ i ∈ axes K mask, 0 < vert t i) ∧ legal (down (vert t) (axes K mask))`.
* `table.above_at_spec` (needs `Admitted`): `b = true ↔ mask < 2 ^ K ∧
  legal (up (vert x) (axes K mask))`.
* `table.below_spec`, `table.above_spec`: `Ok b` iff `Admitted`, then as the `_at` forms;
  `Err` gives `¬ Admitted`.
* `table.card_spec`: `c = ones a` (`card_axes`: `(axes K a).card = ones a` for `a < 2 ^ K`).
* `table.odd_spec`: `b = true ↔ Odd (ones a)`.
* `table.origin_spec`: `b = true ↔ vert t = fun _ => 0`.

`post_of_ok` reads a triple at an `ok` equation. The loop specs are `@[local step]`.
-/
