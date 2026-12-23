# Intuit

`intuit` evaluates intuitionistic propositional formulas over finite models,
within limits that the caller sets for each call. A model is a finite set of
worlds ordered by "may later become", with atoms that stay true once they are
true. A formula is forced at a world when it holds there in the intuitionistic
sense, which takes every later world into account, so a query has three
answers: the formula is forced, its negation is forced, or neither. Running out
of a resource is always a refusal, never an answer.

```toml
[dependencies]
intuit = "0.2.0"
```

The crate has no feature flags. It is `no_std`, never allocates, and depends
only on `thiserror` without its default features.

## Example

```rust
use intuit::{Formula, Frame, Limits, Model, Node, Truth};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits { worlds: 2, atoms: 1, nodes: 1, cells: 4, work: 100 };
    // Two worlds; world 0 can become world 1. Rows of the accessibility table.
    let frame = Frame::new(2, &[true, true, false, true], limits)?;
    // One atom, false at world 0 and true at world 1.
    let model = Model::new(frame, 1, &[false, true], limits)?;
    let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
    let query = model.query(formula, 0)?;
    assert_eq!(query.required_cells(), 2);
    let result = query.evaluate(&mut [false; 2], limits)?;
    assert_eq!(result.truth(), Truth::Neither);
    Ok(())
}
```

The atom is absent at world 0 but true at a later world, so neither the atom
nor its negation is forced at world 0.

## Guarantees and limits

`Frame`, `Model` and `Formula` validate borrowed, immutable tables: the
accessibility relation must be reflexive and transitive, atoms must persist
along it, and a formula is a flat list of `Node`s whose operands precede their
users. Malformed input is a typed `Rejection` that says what failed, such as
the world that breaks reflexivity or the atom that does not persist.
Operations that build, evaluate or check take
`Limits { worlds, atoms, nodes, cells, work }` per call and check the sizes
before doing any work; `work` counts charged operations, not
elapsed time, and each operation documents what it charges. Scratch storage
belongs to the caller: `Query::required_cells()` says how much evaluation needs
(one cell per formula node per world), excess storage is never touched, and a
refusal may leave a partially written prefix but returns no result. Building a
query separates structural rejection from resource refusal; evaluating a
checked query can only refuse resources. A `Judgement` keeps its query and does
not borrow the scratch, so the buffer can be reused at once.

Answers are relative to the supplied table. Applying them to an external
system needs separate evidence that the table covers it.

Beyond plain evaluation, the crate works with partial observations:

| Area | Entry points |
| --- | --- |
| Recorded observations and reachability | `Rows`, `Rows::reachability`, `Presentation`, `Reachability::closed_cone` |
| Checking a proposed completion of an observation | `Completion`, `CompletionQuery::refute` with a `Claim` |
| Checking one proposed counterexample to universal negation, and materializing it as candidate tables | `Presentation::frontier_query`, `FrontierQuery::check`, `FrontierWitness::materialize` |
| Checking certificates for universal claims | `Formula::encode_cnf`, `Cnf::rup_proof`, `Cnf::check_negation`, `FrontierQuery::dense_layout`, `FrontierQuery::boundary_formula` |
| Checking phase-bounded evidence for a separate weighted atom-acquisition model | `Formula::check_symbolic` |
| Producing bounded dense certificates | `DenseLayout::saturate`, `DenseSaturation::produce_cases` |
| Moving a classification along a map between models | `Judgement::check_transport` |

They follow the same discipline as evaluation: limits passed to the calls that
do the work, caller-owned storage, typed rejections and refusals, and results
that retain the exact inputs they concern. `FrontierQuery::check` returning `None` means
only that the proposal is not a witness; it establishes no universal answer.
The dense producers build exclusion and reason tables within explicit limits;
the other certificate formats must be produced elsewhere and are only checked
here.

## Related crates

`intuitif` selects the first acceptable proposal from a caller-ordered list
using these frontier checks. `belle` interprets its own formulas and theorems
in Intuit models. `issy` re-exports this crate as `issy::intuit` behind its `intuit` feature.

## Evidence

Construction, evaluation, completion checking, refutation, frontier witnesses,
CNF encoding, RUP replay and the dense and boundary certificate checkers are
translated to Lean with Charon and Aeneas. The Lean development in
`MinervaExtract.Intuit` and `Minerva.Verification.Intuit` states and proves
their exact acceptance conditions, work and storage behavior, and the soundness
of their conclusions against the semantic model of intuitionistic forcing in
`MinervaOrder`. The symbolic checker is extracted too, but
`Minerva.Verification.Intuit.SymbolicForcing` relates its answers to forcing
only for a weighted observer execution that satisfies its `GlobalMenu` and
`Uniform` laws, with matching source membership and credit, for a query inside
the retained phase. These results assume the translation is faithful to the
compiled Rust and do not cover Rust ownership. Property tests compare evaluation against an
independent recursive forcing evaluator on generated preorders, valuations and
formulas. The
[assurance notes](https://github.com/almanaculum/wills/blob/intuit-v0.2.0/intuit/ASSURANCE.md)
in the repository describe each operation's contract and costs and list the
theorems behind them.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
