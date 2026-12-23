# Borrowed inventory traversal

This note records the source experiment that exposed the outer cursor loop and
both iterator wrappers. The maintained replay now uses that boundary; see its
[checked laws and remaining obligations](README.md).

## Source change

`DotMap` construction of an empty map and passive reads no longer require
`DotStore` or `Clone`. Only lookup requires `Ord`. Borrowed `IntoIterator` shares
the same unrestricted read boundary. Nonempty construction and mutation retain
their existing store laws and bounds. No storage, order, or refusal behavior
changes.

`DotFunIter::next` directly matches the borrowed map entry, copying its `Dot` and
retaining its value borrow. The previous `Option::map` closure does not translate
under the pinned toolchain. A trial using `?` also fails in Aeneas
`InterpBorrowsCore.ml:1498`; explicit matching translates. No owned snapshot or
additional allocation is introduced.

## Experiment

Use the pinned Charon/Aeneas binaries and arguments from `extract.sh`, with these
changes to the Charon boundary:

- Include `minerva::metis::causal_store::dot_map`.
- Remove the opacity for `cursor_binding_inventory`.
- Remove the opacity for `minerva::metis::dot_fun::iter::_::next` after the explicit
  match change.
- Retain opaque `extend_text_bindings`.

The Alma source is an archive of `7f83087a5e87b15421889536609d2df0d6d8322e`.
Its isolated sibling dependency points to the candidate Minerva worktree; the
frozen application and dependency checkouts are untouched. This intentionally
does not satisfy the maintained clean-pin replay gate.

With the outer traversal exposed, the original `bb849919` dependency fails in
Charon because `DotStore` GATs cannot be lifted. The candidate read bounds permit
translation of the actual outer constructor. With the explicit inner match,
both Charon and Aeneas succeed without either iterator opacity. Generated code
contains both iterator steps and `cursor_binding_inventory`, including its loop,
calls to the cursor-entry constructor, and early refusal. The external templates
still contain the native BTreeMap operations. Templates are not installed as
axioms, and emission alone is not a Lean type-check or correctness proof.

Local evidence is under `/Volumes/helio/build/dot-map-reads-d5200d3e/`:
`baseline/`, `alma-cursor/`, `alma-concrete-iterators/` (the failed `?` trial), and
`alma-match-iterator/`. The complete extraction command is recorded in
`alma-concrete-iterators/command.json`; only its destination changes for the
explicit-match run.

## Adoption

The traversal source change is committed as `ed724177`. Alma's dependency intake
supplies the source pin for the maintained replay. Raw artifacts, signatures, and
canonical type sharing retain their existing checks. The generated iterator step
replaces its handwritten model. `Minerva.Verification.Helly.Alma.Inventory` proves outer-loop
termination, duplicate refusal, and exact successful support, deriving output
order from construction. The proof-local cursor-stage parameter is removed.
Text formation, native collection adequacy, and owner lifecycle preservation
remain separate obligations.
