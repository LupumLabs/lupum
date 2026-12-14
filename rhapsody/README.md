# Rhapsody

Rhapsody is a Rust implementation of conflict-free replicated data types
(CRDTs): collections that can be edited on separate replicas and merged
consistently. Valid changes can arrive in different orders or more than once.
Your application still decides how to resolve conflicting values.

The ownership-oriented frontend keeps causal state and event allocation behind
collection-like operations. Assign a value, insert or remove a key, then deliver
the returned owned change to another replica. Successful edits are already
applied locally; callers do not assemble causal contexts themselves.

Two collections are available:

- `MultiValueRegister<V>` keeps concurrent assignments as readable versions.
  Assigning again replaces precisely the versions that replica has observed.
- `ObservedSet<K>` removes observed additions while preserving concurrent
  additions the removing replica has not seen.

Replicas of one object share an `Identity` and use distinct writer stations.
`Writer::assume_exclusive` records your assertion that no other active writer
uses that station for this object.

```rust
use rhapsody::{Identity, Limits, MultiValueRegister, RegisterRead, Writer};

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

// Resolve the versions Alice has now observed.
let resolution = alice.assign("ready")?;
bob.receive(resolution.change())?;
assert!(matches!(bob.read(), RegisterRead::One { value: &"ready", .. }));
# Ok::<(), rhapsody::Error>(())
```

For repeated synchronization, exchange a peer's claim for the changes it needs.
The response reports whether it used a delta or a compact full-state transfer.

```rust
use rhapsody::{Identity, Limits, ObservedSet, SyncLimits, Writer};

let id = Identity::new(99, 8, 0);
let replica = |station| {
    ObservedSet::new(id, Writer::assume_exclusive(station), Limits::default())
};
let (mut tags, mut peer) = (replica(1), replica(2));

tags.insert("reviewed")?;
tags.insert("pending")?;
tags.remove(&"pending")?;

let response = tags.changes_since(
    &peer.claim(), SyncLimits::new(10_000, Limits::default()),
)?;
peer.receive(response.change())?;
assert_eq!(peer.iter().copied().collect::<Vec<_>>(), ["reviewed"]);
# Ok::<(), rhapsody::Error>(())
```

Collections also support atomic local edit batches, locally applied event receipts,
cloneable record snapshots, and checked resource-policy changes. Receive checks
scope, comparable retained bindings, and resource limits before publishing a
merge. Refusal leaves owned causal state unchanged.

## Details

Rhapsody is synchronous, `no_std + alloc`, and transport-neutral. Applications
choose encoding, authentication, persistence, and scheduling. Identity is routing
data, not authentication; exclusive writers, correct snapshot recovery, truthful
causal evidence, and stable payload/key meaning remain caller responsibilities.
Entry limits do not measure arbitrary payload bytes or total peak memory.

[Minerva](../minerva/README.md) supplies the causal stores and merge rules. Its public
kernels remain available for expert composition; frontend owners offer immutable
kernel inspection, checked imports, and consuming exports. Read the
[API source](src/lib.rs), or generate the local reference with
`cargo doc -p rhapsody --no-deps --open`, for synchronization budgets, recovery,
binding checks, and batching contracts.
