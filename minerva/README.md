# Minerva

Minerva provides materials for causal concurrency in Rust: hybrid logical
clocks, causal delivery, exact sets of observed events, and replicated data
types (CRDTs) built on them. It separates mechanism from policy. The crate
validates structure, preserves causal invariants, returns typed refusals and
makes its resource bounds explicit; trust, retry, conflict resolution,
reclamation and membership policy stay with the caller.

```toml
[dependencies]
minerva = "0.3.141"
```

For targets without `std`, use
`minerva = { version = "0.3.141", default-features = false }`. The core is
`no_std` and needs `alloc`.

| Feature | Effect |
| --- | --- |
| `rand` (default) | Adds entropy to contention backoff. Pulls in `std`; disable default features for bare targets. |
| `std` | Enables the `chronos` OS time sources. |
| `instrumentation` | Exposes bounded structural measurements. |
| `timing` | Adds wall-time measurements and enables `instrumentation` and `std`. |

## Modules

- `kairos` provides thread-safe and single-threaded hybrid logical clocks.
  `Clock`'s own state updates are constructor-certified lock-free:
  construction refuses targets whose 128-bit atomic might lock, and
  `Lockable<Clock<_>>` opts into the portable locking fallback explicitly.
  Minting also calls the supplied time source, whose progress the clock does
  not control. Each 128-bit stamp packs physical time, logical time, a
  caller-defined tag and station identity.
- `metis` provides causal delivery, exact dot sets (a dot names one event of
  one replica), stability tracking, causal stores, sequence CRDTs and recorded
  membership. Its witness types distinguish checked state from raw input at
  compile time.
- `presentation` admits finite presentations of transition models, using the
  path types of `potentia` 0.2.0.
- `chronos` provides OS-backed time sources with the `std` feature.

## Example

One replica writes to a sequence, the other absorbs the write, and both read
the same order:

```rust
use minerva::kairos::{LocalClock, TickCounter};
use minerva::metis::{Anchor, Composer, DotSet, Locus, Rhapsody, Vouched};

fn main() {
    let clock = LocalClock::new(TickCounter::new(), 1).unwrap();
    let mut ada = Composer::<Rhapsody>::new(1);
    let mut bea = Composer::<Rhapsody>::new(2);

    // Ada writes one element. The write mints a dot: the element's identity.
    let rank = clock.now(0u16);
    let (_dot, _delta) = ada.compose(|assigned| {
        let mut rhapsody = Rhapsody::new();
        assert!(rhapsody.weave(assigned, Locus { anchor: Anchor::Origin, rank }));
        (rhapsody, DotSet::new())
    });

    // Bea absorbs what Ada owes her. Both replicas read the same order.
    let owed = ada.owed_to(bea.state().context());
    let _ = bea.absorb(Vouched::trust(1, &owed));
    assert_eq!(ada.state().store().order(), bea.state().store().order());
}
```

The package includes `docs/journey/first-document.typ`, a Typst chapter that
extends this example to concurrent edits, removal and garbage collection under
an explicit claim.

## Status

The public API is not stable; see `CHANGELOG.md` for release notes and
migration steps. The `Kairos` field layout and the version 1 wire frames are
the compatibility surfaces that a release would call out if it changed them.
Version 2 membership frames ship dormant: a consumer selects that family only
through a complete registry profile, and Minerva never activates it by
convention.

## Related crates

- [`rhapsode`](https://docs.rs/rhapsode): higher-level replicated plain text, registers, observed sets, and causal application records built over Minerva (with Python and Node.js bindings).
- [`rhapsody`](https://docs.rs/rhapsody): standalone Rust owned register and observed-set frontends over Minerva.
- [`fora`](https://docs.rs/fora): deterministic causal message boards (mailboxes, threads, labels, and retrieval) built over Minerva.
- [`issy`](https://docs.rs/issy): companion workspace entry point (`minerva::metis` re-exports `Spoiler` and companion types from `issy::bisimulation` with default features disabled).

## Evidence

The crate uses only safe Rust and has `#![forbid(unsafe_code)]`. Property
tests, fuzz targets, Kani models, Creusot proofs, Miri runs and mutation tests
cover the applicable invariants. Selected operations are translated to Lean
with Charon and Aeneas, and the Lean development states and proves them against
their mathematical definitions, for example the `VersionVector` merge in
`MinervaExtract.VersionVector`. The runs that a `DotSet` holds since 0.3.141 are
tested, not proved: the Lean theorems about `DotSet`, and about what rests on
it, are of the storage before.
The package includes the runtime tests and their fixtures; in the unpacked
crate, `cargo test --all-features` and `cargo test --no-default-features` run
them. The
[assurance notes](https://github.com/LupumLabs/lupum/blob/main/minerva/ASSURANCE.md)
in the repository describe the repository checks, what each kind of evidence
covers and its limits.

API documentation is on [docs.rs](https://docs.rs/minerva).

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
