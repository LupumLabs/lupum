import Cubical.CountTable

/-! # Legal cubes and the table of the count recursion

The count group: one `@[step]` triple per generated function of `table.cube_at`,
`cube_below`, `term`, `accumulate`, `narrow`, `euler_sum`, `euler_value`, `euler_at` and
`euler_table` (`Cubical.CountCube`, `Cubical.CountSum`, `Cubical.CountTable`), and
`cube_below_spec` and `euler_table_sound`. Import this file. Names are in namespace
`cubical`; helpers in `cubical.count`.

## Model

* `cellValue extent out x`: `(out.val[pos extent x]!).val`, the buffer value at the cell of `x`.
* `eulerTerm S g t A`: `(-1) ^ (A.card + 1) * g (down t A)` on a nonempty legal cube, else 0.
* `eulerRec S g t`: the right side of the count recursion at `t` reading the table `g` (one or
  zero at the origin, the alternating sum elsewhere). `isEulerTable_iff`: `IsEulerTable S f ↔
  ∀ t, f t = eulerRec S f t`. `eulerRec_eq_sum`: off the origin it is `∑ A, eulerTerm`.
  `eulerRec_congr`: it reads `g` only at legal vectors of smaller cell.
* `count.sum_range_axesN`: `∑ c ∈ range (2 ^ n), g (axesN n c) = ∑ A, g A` (the masks below
  `2 ^ n` enumerate the sets of axes once each; `axes K a = count.axesN K.val a.val`).
* `TableBelow extent marks out c`: every vector of the box with a cell below `c` holds
  `eulerRec (denote extent marks) (cellValue extent out)`. `Refused extent marks out out'`:
  some `x` in the box has `TableBelow` below its cell, a value not fitting `i64`, and the cells
  from its own on equal those of `out`.

## Triples

Each holds on every input except where marked: (A) assumes `Admitted extent marks`, (A, L) also
`out.val.length = size extent`; every caller has both from its own `admit` and length check.

* `table.cube_at_spec` (A): `b = true ↔ a.val < 2 ^ K ∧ Cube (denote extent marks) (vert t)
  (axes K a)`.
* `table.cube_below_spec`: `Ok b` iff `Admitted`, then as `cube_at`; `Err` gives `¬ Admitted`.
* `table.term_spec`: `some v` gives `a.val < 2 ^ K`, `t` positive on `axes K a`, the cell of
  `down (vert t) (axes K a)` in the buffer and `v` its value; `none` gives the failure of these
  or of `InBox` of the bottom or `size ≤ Usize.max`.
* `table.accumulate_spec`: `some s`, `s = sum ± value`; `none` iff that leaves `i128`.
* `table.narrow_spec`: `Ok v`, `v = sum`; else `Overflow`, and `sum` does not fit `i64`.
* `table.euler_sum_spec` (A, L): `Ok v`, `v = ∑ A, eulerTerm (denote extent marks)
  (cellValue extent out) (vert t) A`, or `Overflow` exactly when that does not fit `i64`.
* `table.euler_value_spec` (A, L): `Ok v`, `v = eulerRec (denote extent marks)
  (cellValue extent out) (vert t)`, or `Overflow` exactly when that does not fit `i64`.
* `table.euler_at_spec`: `Ok v` gives `Admitted`, the length, and `v` the recursion as for
  `euler_value`; `Err` gives `¬ Admitted`, or `Length` with the wrong length, or `Overflow`
  with the recursion not fitting `i64`. `table.euler_at_below_spec`: the same with the
  recursion reading any `g` that agrees with the buffer at the vectors of the box below `t`.
* `table.euler_table_spec`: `Ok ()` gives `Admitted`, the length, an output of `size` cells and
  `TableBelow .. (size extent)`; `Err` gives `¬ Admitted` or `Length` with the buffer
  unchanged, or `Overflow` with `Refused`.

The loop specs (`table.cube_at_loop_spec`, `table.euler_sum_loop_spec`,
`table.euler_table_loop_spec`) are `@[local step]`. `isEulerTable_of_tableBelow` turns
`TableBelow .. (size extent)` into `IsEulerTable` of the buffer extended by zero. -/
