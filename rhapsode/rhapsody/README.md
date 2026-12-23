# Rhapsody

Owned conflict-free replicated data types (CRDTs) for Rust over [`minerva`](https://docs.rs/minerva): `MultiValueRegister<V>` and `ObservedSet<K>`.

Edit collections locally and exchange owned changes, claims, or snapshots in any delivery order without assembling causal contexts by hand. For replicated plain text, `Domain` records, durable text checkpoints, or Python/Node.js bindings, see [`rhapsode`](https://docs.rs/rhapsode) (which re-exports this crate under `rhapsode::collections`).

```toml
[dependencies]
rhapsody = "0.2"
```

- **`#![no_std]` + `alloc`**, `#![forbid(unsafe_code)]`, synchronous, transport-neutral (requires 64-bit atomics).
- **`MultiValueRegister<V>`**: retains concurrent assignments as readable versions; assigning again supersedes only the versions this replica has observed.
- **`ObservedSet<K>`**: removes observed additions while preserving concurrent additions from peers.
- **Checked atomic receives**: scope, retained bindings, and `Limits` are validated before publishing a merge; refusals leave owned state unchanged.

## Quickstart

Replicas of one object share an `Identity` and use distinct writer stations (`Writer::assume_exclusive`):

```rust
use rhapsody::{Identity, Limits, MultiValueRegister, RegisterRead, Writer};

fn main() -> Result<(), rhapsody::Error> {
    let id = Identity::new(42, 7, 0);
    let replica = |station| {
        MultiValueRegister::new(id, Writer::assume_exclusive(station), Limits::default())
    };
    let (mut alice, mut bob) = (replica(1), replica(2));

    let a = alice.assign("draft")?;
    let b = bob.assign("reviewed")?;
    alice.receive(b.change())?;
    bob.receive(a.change())?;
    assert_eq!(alice.read(), RegisterRead::Concurrent { versions: 2 });

    // Resolving after observing both versions converges on a single value.
    let resolution = alice.assign("ready")?;
    bob.receive(resolution.change())?;
    assert!(matches!(bob.read(), RegisterRead::One { value: &"ready", .. }));
    Ok(())
}
```

A register edit's change carries the whole register as seen by its writer, so the writer's latest change supersedes any earlier lost ones. A set edit's change carries that edit alone; use `claim` and `changes_since` to repair arbitrary gaps (`changes_since` attempts a `SyncMode::FullState` fallback when a delta exceeds its visit budget or output context ceilings, and still returns `Error::LimitExceeded` if the full state itself does not fit):

```rust
use rhapsody::{Identity, Limits, ObservedSet, SyncLimits, Writer};

fn main() -> Result<(), rhapsody::Error> {
    let id = Identity::new(99, 8, 0);
    let replica = |station| {
        ObservedSet::new(id, Writer::assume_exclusive(station), Limits::default())
    };
    let (mut tags, mut peer) = (replica(1), replica(2));

    tags.insert("reviewed")?;
    tags.insert("pending")?;
    tags.remove(&"pending")?;

    let response =
        tags.changes_since(&peer.claim(), SyncLimits::new(10_000, Limits::default()))?;
    peer.receive(response.change())?;
    assert_eq!(peer.iter().copied().collect::<Vec<_>>(), ["reviewed"]);
    Ok(())
}
```

## Portable Wire Frames (`wire`)

The [`wire`](https://docs.rs/rhapsody/latest/rhapsody/wire/) module encodes and decodes changes, claims, and snapshots for byte-string values and keys (`Vec<u8>`, `Box<[u8]>`, `Rc<[u8]>`, `Arc<[u8]>`), matching the v1 format shared with `rhapsode`'s Python and Node.js packages (documented in `WIRE.md`, bundled in the crate package).

```rust
use rhapsody::{
    Identity, Limits, ObservedSet, Writer,
    wire::{WireLimits, decode_set_change, encode_set_change},
};

fn main() -> Result<(), rhapsody::wire::WireError> {
    let id = Identity::new(99, 8, 0);
    let limits = Limits::default();
    let mut source = ObservedSet::new(id, Writer::assume_exclusive(1), limits);
    let mut peer = ObservedSet::new(id, Writer::assume_exclusive(2), limits);

    let key = b"reviewed".to_vec();
    let applied = source.insert(key.clone())?;
    let frame = encode_set_change(applied.change())?;

    let incoming = decode_set_change(&frame, WireLimits::new(4096, 128, limits))?;
    peer.receive(&incoming)?;
    assert!(peer.contains(&key));
    Ok(())
}
```

## Caller Responsibilities

- **Exclusive stations and recovery:** Do not share a station ID across concurrent writers or resume a station from stale state.
- **Authentication and transport:** `Identity` is routing metadata, not authentication. Authenticate peers before passing frames to `receive`.
- **Stable values and limits:** Keep value and key semantics stable (even under interior mutability). Entry limits bound retained causal entries rather than arbitrary payload byte sizes.

## Documentation, Requirements & License

- API reference: [docs.rs/rhapsody](https://docs.rs/rhapsody)
- Wire format specification: `WIRE.md` (bundled in the crate package)
- Requires Rust 1.98 or later.
- Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
