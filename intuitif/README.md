# Intuitif

`intuitif` picks the first acceptable proposal from a list. The caller supplies
a question about a partially observed finite model, an `intuit::FrontierQuery`,
and a list of proposed observations, `Probe`s, in order of preference. A
`Search` checks one proposal per step with Intuit and stops at the first one
that yields a witness, or reports `NoMatch` after the last. Each step reserves
its work in advance, so the caller always knows the most a search can cost.

```toml
[dependencies]
intuitif = "0.2.0"
intuit = "0.2.0" # for the example, which builds the query with Intuit
```

The crate has no feature flags. It is `no_std`, never allocates, and depends
only on `intuit` 0.2.0.

## Example

```rust
use intuit::{Formula, Limits, Node, RowPrefix, Rows};
use intuitif::{Catalog, CatalogLimits, Probe, StepOutcome};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // An observation with one unfinished world where atom 0 is false so far.
    let limits = Limits { worlds: 1, atoms: 1, nodes: 1, cells: 1, work: 64 };
    let prefixes = [RowPrefix { end: 0, exhausted: false }];
    let rows = Rows::new(&prefixes, &[], limits)?;
    let mut closure = [false];
    let observation = rows.reachability(&mut closure, limits)?
        .with_valuation(1, &[false], limits)?;
    let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
    let subject = observation.frontier_query(formula, 0)?;

    // Two proposed valuations of atom 0 for a fresh successor of world 0.
    let profiles = [false, true];
    let probes = [Probe { source: 0, offset: 0 }, Probe { source: 0, offset: 1 }];
    let catalog = Catalog::new(subject, &probes, &profiles,
        CatalogLimits { probes: 2, work: 2 })?;

    let check_limits = Limits { work: 4, ..limits };
    let reservation = catalog.full_scan_reservation(check_limits)?;
    assert_eq!(reservation, 10);
    let mut scratch = [true];
    let search = catalog.search(check_limits, reservation);
    let StepOutcome::Continue(next) = search.step(&mut scratch)? else {
        panic!("the first proposal is not a witness");
    };
    assert_eq!(next.remaining_work(), 5);
    let StepOutcome::Selected(selected) = next.step(&mut scratch)? else {
        panic!("the second proposal is a witness");
    };
    assert_eq!(selected.index(), 1);
    assert_eq!(selected.witness().values(), &[true]);
    assert_eq!(selected.usage().reserved_work(), 10);
    Ok(())
}
```

## Guarantees and limits

`Catalog::new` admits at most `CatalogLimits::probes` entries and charges one
unit of `CatalogLimits::work` per entry, checking both bounds before it scans.
It validates every probe's source world and profile range; ranges may overlap.
Whether a proposal is compatible with the observation is left to Intuit during
the search.

`Catalog::search(check_limits, allowance)` returns a `Search` that cannot be
copied or cloned. `Search::step` consumes it, checks at most one entry and
returns `StepOutcome::Continue` with the rest of the search, `Selected` with
the witness, or `NoMatch` after the last entry. Before each attempt it reserves
`check_limits.work + 1` units from the allowance, because Intuit does not report
the work spent on a rejected proposal; an attempt that finds nothing, or fails
in Intuit, keeps its whole reservation. If the allowance cannot cover the next
reservation, or the sum overflows, the step returns `SelectionError::Refused`
before calling Intuit; an Intuit failure returns `SelectionError::Checker`.
`Catalog::full_scan_reservation` computes `(check_limits.work + 1)` times the
number of entries, or zero for an empty catalog, and returns
`intuit::Refusal::Overflow` if the per-step sum or that product does not fit in
`usize`. Using it as the allowance rules out reservation refusals, though
Intuit can still refuse within its own limits.

`NoMatch` means only that no offered entry yielded a witness; it does not prove
the negation of the question. A witness shows that some admissible completion
of the observation does not force the formula's negation at the query root.
For a pending source that completion adds a fresh successor carrying the
proposed values; for a sealed terminal source the proposed values must match
the existing world, and nothing is added. The observed worlds keep their
valuations, the witness does not show that the formula holds at the root, and
a selected probe grants no authority to perform the observation it describes.
Scratch buffers belong to the caller: a refusal may leave partial writes in
them, and no result borrows them, so the same buffers can be reused for a
retry.

## Related crates

`intuit` evaluates the formulas and owns the observation types. `belle`
interprets its formulas and theorems in Intuit models. `issy` re-exports this
crate as `issy::intuitif` behind its `intuitif` feature.

## Evidence

Catalog admission, the search step and the example owners in
`examples/support` are translated to Lean with Charon and Aeneas. The Lean
development in `Minerva.Verification.Intuitif` states and proves the bounded
admission, the reservation accounting of each
step, that a selection retains the exact entry and witness, and, by
composition with Intuit's frontier theorems, that a selected witness yields an
admissible completion in which the formula's negation is not forced. These results assume the translation is faithful to the compiled
Rust. The packaged examples, run with `cargo run --example <name>` from the
crate directory, exercise refusal and retry, observation owners and finite row
inspection. The
[assurance notes](https://github.com/almanaculum/wills/blob/intuitif-v0.2.0/intuitif/ASSURANCE.md)
in the repository walk through each example and its proof boundary.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
