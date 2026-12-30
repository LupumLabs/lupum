# Rhapsody

Deterministic replicated registers, sets and maps for Rust, and the causal store they are built on. Built directly over [`minerva`](https://docs.rs/minerva), `rhapsody` is `#![no_std]` with `alloc`, `#![forbid(unsafe_code)]`, synchronous, and performs no I/O. Replicas edit independently, exchange changes in any order, and converge under explicit memory bounds.

```toml
[dependencies]
rhapsody = "0.3"
```

## Role in the LUPUM Ecosystem

`rhapsody` is the pure causal state and replicated-collection kernel shared across the LUPUM stack:

- **`minerva`** underneath provides causal order, dots, and compact causal contexts.
- **`rhapsody`** (this crate) builds the bounded, zero-I/O causal store (`domain::Domain`, `domain::DotRuns`) and replicated collections (`MultiValueRegister`, `ObservedSet`, `ObservedMap`) with transactional previews and incremental receive deltas, without fixing a wire format or runtime.
- **[`rhapsode`](https://docs.rs/rhapsode)** composes on `rhapsody` to add portable byte frames, replicated plain text, crash-safe durable journals, and bindings for Python, Node.js, Ruby, and WebAssembly.
- **[`fora`](https://docs.rs/fora)** builds deterministic causal mailboxes, threads, labels, and retrieval directly on `rhapsody` and `minerva` using wire frames of its own.
- **Deterministic and Wasm `lupum` components** embed `rhapsody` directly when they need bounded multi-writer state without dragging in a runtime, filesystem, or fixed framing layer.

Use `rhapsode` if you want byte frames, replicated text, durable files, or cross-language bindings. Use `rhapsody` directly if you own the wire format or run in a constrained `no_std` or Wasm host.

## Quick Start

```rust
use rhapsody::{
    ObservedMap, Scope, Writer,
    collections::{CollectionError, CollectionLimits, Read},
};

fn main() -> Result<(), CollectionError> {
    // All replicas of one object share a scope, and each writer has a station of its own.
    let scope = Scope { object: 42, domain: 7, generation: 0 };
    let limits = CollectionLimits::default();
    let replica = |station| ObservedMap::new(scope, Writer::assume_exclusive(station), limits);
    let (mut ada, mut bea) = (replica(1), replica(2));
    // Keys and values are byte strings, or records that you encode as bytes yourself.
    let (title, text) = (b"title".to_vec(), |text: &str| text.as_bytes().to_vec());

    // Both write the same key before either hears from the other.
    let from_ada = ada.put(title.clone(), text("Draft"))?;
    let from_bea = bea.put(title.clone(), text("Notes"))?;
    ada.receive(from_bea.change())?;
    bea.receive(from_ada.change())?;
    assert_eq!(ada.get(&title), Read::Concurrent { versions: 2 });

    // A later write settles it. Suppose that its change is lost.
    ada.put(title.clone(), text("Final"))?;

    // A claim says what a replica holds, and the answer brings whatever it lacks.
    bea.receive(&ada.changes_since(&bea.claim())?)?;
    assert_eq!(bea.get(&title).value(), Some(&text("Final")));

    // Read them all, and look one up by any borrowed form of its key.
    assert!(bea.iter().all(|(_, read)| read.versions() == 1));
    assert!(bea.contains(b"title".as_slice()));
    Ok(())
}
```

## Incremental Receive Deltas

When a host maintains a UI view or secondary index, `ObservedSet::receive_delta` and `ObservedMap::receive_delta` merge an incoming change and report only the keys whose observable state changed, in ascending key order:

```rust
use rhapsody::{
    ObservedMap, ObservedSet, Scope, Writer,
    collections::{CollectionError, CollectionLimits, MapKeyChange},
};

fn main() -> Result<(), CollectionError> {
    let limits = CollectionLimits::default();

    // ObservedSet::receive_delta reports keys that entered or left the set.
    let set_scope = Scope { object: 9, domain: 1, generation: 0 };
    let mut set_a = ObservedSet::new(set_scope, Writer::assume_exclusive(1), limits);
    let mut set_b = ObservedSet::new(set_scope, Writer::assume_exclusive(2), limits);
    let add = set_a.insert(b"urgent".to_vec())?;
    let delta = set_b.receive_delta(add.change())?;
    assert_eq!(delta.added, vec![b"urgent".to_vec()]);
    assert!(delta.removed.is_empty());
    // Re-delivering the same change is idempotent and emits an empty delta.
    assert!(set_b.receive_delta(add.change())?.is_empty());

    // ObservedMap::receive_delta reports the post-merge state of each affected key.
    let map_scope = Scope { object: 10, domain: 1, generation: 0 };
    let mut map_a = ObservedMap::new(map_scope, Writer::assume_exclusive(1), limits);
    let mut map_b = ObservedMap::new(map_scope, Writer::assume_exclusive(2), limits);
    let put_a = map_a.put(b"status".to_vec(), b"open".to_vec())?;
    let _put_b = map_b.put(b"status".to_vec(), b"review".to_vec())?;
    let delta = map_b.receive_delta(put_a.change())?;
    assert_eq!(delta.changes.len(), 1);
    assert_eq!(delta.changes[0].key, b"status".to_vec());
    assert_eq!(delta.changes[0].change, MapKeyChange::Concurrent { versions: 2 });

    let settle = map_b.put(b"status".to_vec(), b"closed".to_vec())?;
    let settled = map_a.receive_delta(settle.change())?;
    assert!(matches!(
        &settled.changes[0].change,
        MapKeyChange::One { value, .. } if value == b"closed"
    ));

    let clear = map_b.remove(b"status".as_slice())?;
    let cleared = map_a.receive_delta(clear.change())?;
    assert_eq!(cleared.changes[0].change, MapKeyChange::Removed);
    Ok(())
}
```

## What It Holds

- **`collections::MultiValueRegister`** keeps every concurrent value until a write that has seen them replaces them.
- **`collections::ObservedSet`** removes the additions it has seen, so a concurrent insertion survives.
- **`collections::ObservedMap`** combines the two: keys go as those of a set do, and each holds the versions of a register.
- **`domain::Domain`** stores immutable records of your own under one shared history. Every mutation is a `Preview` that shows its exact effect and moves nothing until you commit it.
- **`domain::DotRuns`** is a set of events held as unbroken runs, so its cost follows the gaps and not the length of the history.

Every operation is checked against its limits before anything moves. A refusal is a typed error and leaves the replica as it was.

## Your Own Format

Every change, claim and snapshot shows its parts and can be made from them again. For records that have one encoding as bytes, implement `domain::Canonical`; byte strings and map entries do. The frames of `rhapsode` are built this way, while `fora` defines its own frames directly over `domain::Domain`.

`prepare` checks a batch and returns its change before it is committed. If encoding or storing that change fails, drop the batch, and nothing has happened.

## What You Must Provide

- **Exclusive stations.** Never let two writers share a station ID, and never resume a station from anything but its latest state.
- **Claims.** A change can be lost, and until a claim is answered a replica can still show what that change replaced. Exchange claims regularly, and not changes alone.
- **Trusted peers.** A scope routes changes and authenticates nothing. A forged change can remove anything.
- **Two checks of a bare `Domain`.** Registers, sets and maps make them for you. If a change names an event of your own station past `seen().latest(station)`, your writer has resumed from older state, so look for that before you commit. And an exact claim gives the number of live records of each station and a 64-bit sum over them: replicas that have retired different records do not notice it if both agree, and a peer can forge that.
- **Bounds on size.** Limits count the entries kept, not the bytes of keys and values, nor what an incoming change holds. Bound both where you decode. History is never forgotten: each station takes room for good, and each gap until it is filled.

## Formal Verification

The underlying `minerva` causal primitives carry Kani harnesses (including
[`minerva/src/metis/rhapsody/wire/snapshot/proofs.rs`](https://github.com/LupumLabs/lupum/blob/main/minerva/src/metis/rhapsody/wire/snapshot/proofs.rs)
and [`minerva/src/metis/rhapsody/refound/mod.rs`](https://github.com/LupumLabs/lupum/blob/main/minerva/src/metis/rhapsody/refound/mod.rs)),
dual-homed Creusot cores documented in
[`proofs/README.adoc`](https://github.com/LupumLabs/lupum/blob/main/proofs/README.adoc),
and Lean 4 / Charon-Aeneas proof libraries under
[`proofs/Minerva/`](https://github.com/LupumLabs/lupum/tree/main/proofs/Minerva)
and [`proofs/MinervaExtract/`](https://github.com/LupumLabs/lupum/blob/main/proofs/MinervaExtract/README.md).

The crate is `#![no_std]` with `alloc`, `#![forbid(unsafe_code)]` and synchronous. It requires Rust 1.98 or later and 64-bit atomics.

Licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
