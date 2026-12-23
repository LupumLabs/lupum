# Affectio

`affectio` describes computations that run at most once against an exclusive
resource, and moves them between Boolean contexts without running them. A
`Computation` owns one suspended callback; `bind`, `map`, `reindex` and `run`
consume it, and nothing clones it. The `desc` module adds a small first-order
interpreter whose resources live in a `Store` and are reached through
single-use handles.

```toml
[dependencies]
affectio = "0.2.0"
affectus = "0.2.0" # for the example, which builds a cube map
```

The crate has no feature flags. It is `no_std` and needs `alloc`. Its only
dependency is `affectus` 0.2.0.

## Example

```rust
use affectio::Computation;
use affectus::{Coordinate::Axis, CubeMap};

fn main() {
    // A computation over two Boolean coordinates that writes to a resource.
    let plan = Computation::defer(|xy: [bool; 2], writes: &mut Vec<bool>| {
        let value = xy[0] && xy[1];
        writes.push(value);
        value
    });
    // Pull it back along the diagonal: it now reads one coordinate twice.
    let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
    let plan = plan.reindex(diagonal);

    let mut writes = Vec::new();
    assert!(plan.run([true], &mut writes));
    assert_eq!(writes, [true]);
}
```

Nothing runs until `run`, which takes one context point and a `&mut` borrow of
the resource and consumes the computation.

## Guarantees and limits

`Computation<'a, Context, R, A>` has no `Clone` or `Copy`, even when its
callback and result would allow them, so a suspended computation runs at most
once. It may be dropped without running. `bind` and `map` compose without
invoking callbacks, and `bind` hands the same context point to both stages. The
context must be `Copy`: points are duplicable, resources are not. The only way
to change the context is `reindex` along a sealed `Substitution`, which this
crate implements for `affectus::CubeMap<S, T>` and nothing else, so a
downstream crate cannot add, for example, a reversal of coordinates.

The boundary controls when its stored callbacks run, not every host effect.
Allocation, destructors, panics, globals and interior mutability inside a
callback remain ordinary Rust, and `run` offers no rollback or exactly-once
I/O. Each combinator boxes one callback when it composes, and `map` boxes one
more when it runs; a long chain of compositions nests calls when it runs, and
the crate imposes no depth limit.

In `desc`, a `Program` is inert syntax over Boolean coordinates and a `Store`
owns resources. Each resource has an epoch, a written Boolean prefix, a
logical allowance and a live flag. A step refuses before writing when the
allowance is exhausted or the epoch is at `u64::MAX`; otherwise it appends one
bit and then returns, refuses with the written state, or faults. `Store::run`
consumes the generation of an admitted `Handle` and returns a renewed handle
unless the run faults, also when a step refuses. A stale or foreign handle, or
an environment of the wrong length, is refused and consumes nothing.
Store identities come from a process-wide 32-bit counter that never wraps:
after 4,294,967,295 stores, `Store::new` returns `Refusal::Exhausted`. The
returned outcome keeps every returned packet with its complete view, so its
size grows quadratically with the number of successful appends.

`desc::prepared::Prepared` prepares one step with fallible reservations and
leaves the store unchanged if preparation fails or is dropped; `commit` then
moves the prepared buffers into place without allocating or deallocating.
`Limits { prefix, trace }` bound the resulting prefix and cumulative trace in
entries; they are not a heap budget. `desc::prepared::bank` prepares from
backing acquired in advance.

## Related crates

`affectus` defines the cube maps along which computations are reindexed.
`affect` re-exports `Computation` and `Substitution` from this crate, with
`affectus`, under one import path; use `affectio::desc` directly for the
interpreter. To attach
an Agda contract to a pure function called inside an action, use
`#[issy::settle]` from the `issy` crate with its `macros` feature.

## Evidence

The Agda module `Affectio.State` states and proves unit, associativity and
compatibility with reindexing along arbitrary maps for a constant-state model;
no proof connects it to the Rust code. The `desc` interpreter and the prepared
commit are translated to Lean with Charon and Aeneas, and the Lean development
in `MinervaExtract.Desc` and `Minerva.Verification.Desc` states and proves
store, ownership and substitution properties of that translated model.
Allocation, native preparation and the identity counter lie outside those
proofs. Rust tests check the monad laws through ordered effect traces, inject
each reservation failure and measure zero heap activity during commit, and
compile-fail doctests reject cloning, reuse and foreign substitutions. The
[assurance notes](https://github.com/almanaculum/wills/blob/affectio-v0.2.0/affectio/ASSURANCE.md)
in the repository give the details and the commands that rerun the checks.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
