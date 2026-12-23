# Rhapsode

Replicated plain text, multi-value registers, observed sets, and causal application records for Rust, built on [`minerva`](https://docs.rs/minerva). Edit locally and exchange changes, claims, or snapshots with peers in any delivery order.

```toml
[dependencies]
rhapsode = "0.2"
```

- **`#![no_std]` + `alloc`**, `#![forbid(unsafe_code)]`, synchronous, transport-neutral (requires 64-bit atomics).
- **Cross-language wire frames** shared with the [Python](https://pypi.org/project/rhapsode/) and [Node.js](https://www.npmjs.com/package/rhapsode) packages.
- **Explicit element bounds** (`Limits::at_most`) checked before allocation to cap retained elements; choose a cap appropriate to available memory rather than relying on the one-million-element default.

## Features

| Feature | Default | Purpose |
| --- | --- | --- |
| `collections` | Yes | Re-exports `MultiValueRegister`, `ObservedSet`, and `collections::wire` from [`rhapsody`](https://docs.rs/rhapsody). Disable default features for `Text`, `DurableText`, and `domain` alone. |
| `std` | No | Adds the Unix `durable::FileStore` atomic checkpoint backend. |

## Replicated Text (`Text`)

`Text` manages a plain-text CRDT indexed by Unicode scalar offsets. Each edit returns a `Change` proportional to the edit rather than the document. Duplicate delivery is idempotent; missing causal dependencies return `Error::Premature` without mutating state, and one `claim` / `changes_since` round trip repairs any gap.

```rust
use rhapsode::{
    Text,
    text::{DocumentId, Error, Limits, Writer},
};

fn main() -> Result<(), Error> {
    let document = DocumentId(42);
    let limits = Limits::at_most(10_000);
    let mut ada = Text::new(document, Writer::assume_exclusive(1), limits);
    let mut bea = Text::new(document, Writer::assume_exclusive(2), limits);

    let typed = ada.insert(0, "café")?;
    bea.receive_change(&typed)?;
    let a = ada.insert(4, "!")?;
    let b = bea.insert(4, " ☕")?;

    ada.receive_change(&b)?;
    bea.receive_change(&a)?;
    assert_eq!(ada.text(), bea.text());
    assert_eq!(ada.len(), 7);

    // One claim round trip repairs missed edits without per-peer buffering.
    let mut carol = Text::new(document, Writer::assume_exclusive(3), limits);
    carol.receive_change(&ada.changes_since(&carol.claim())?)?;
    assert_eq!(carol.text(), ada.text());
    Ok(())
}
```

`Snapshot::to_bytes`, `Change::to_bytes`, `Claim::to_bytes`, and `Update::from_bytes` encode and decode canonical CRC-32-checked frames. See `WIRE.md` (bundled in the crate package) and [docs.rs/rhapsode](https://docs.rs/rhapsode) for the v1 frame layout and `MAX_BYTES` transport caps.

## Registers and Observed Sets (`collections`)

Enabled by default via [`rhapsody`](https://docs.rs/rhapsody). `MultiValueRegister` retains concurrent writes until a subsequent assignment supersedes observed versions; `ObservedSet` preserves concurrent additions against removals. `collections::wire` exchanges v1 byte frames with the Python and Node.js packages.

```rust
# #[cfg(feature = "collections")]
# fn main() -> Result<(), Box<dyn std::error::Error>> {
use rhapsode::{
    MultiValueRegister, ObservedSet,
    collections::{Identity, Limits, RegisterRead, Writer, wire},
};

let id = Identity::new(42, 7, 0);
let limits = Limits::default();
let mut ada = MultiValueRegister::new(id, Writer::assume_exclusive(1), limits);
let mut bea = MultiValueRegister::new(id, Writer::assume_exclusive(2), limits);

let a = ada.assign(b"draft".to_vec())?;
let b = bea.assign(b"review".to_vec())?;
let frame = wire::encode_register_change(a.change())?;

let policy = wire::WireLimits::new(4096, 128, limits);
bea.receive(&wire::decode_register_change(&frame, policy)?)?;
ada.receive(b.change())?;
assert_eq!(ada.read(), RegisterRead::Concurrent { versions: 2 });

let mut tags = ObservedSet::new(Identity::new(43, 7, 0), Writer::assume_exclusive(1), limits);
tags.insert("reviewed")?;
assert!(tags.contains(&"reviewed"));
# Ok(())
# }
# #[cfg(not(feature = "collections"))]
# fn main() {}
```

## Application Records (`domain::Domain`)

`Domain` replicates immutable application-defined records under one causal history. Records stay live until retired and never resurrect. Every mutation yields a `Preview` first so applications can inspect incoming state, derive cascading retirements deterministically, and update secondary indices between `ready` and infallible `commit`.

```rust
use rhapsode::domain::{Domain, Dot, Error, Limits, Print, Record, Standing, Writer};

#[derive(Clone, PartialEq, Eq)]
enum Card {
    Task(&'static str),
    Note(Dot),
}

impl Record for Card {
    fn print(&self) -> Print {
        match self {
            Self::Task(title) => Print::of(&[b"task", title.as_bytes()].concat()),
            Self::Note(on) => Print::of(format!("note {on}").as_bytes()),
        }
    }
}

fn main() -> Result<(), Error> {
    let mut ada = Domain::new(Limits::default());
    let mut bea = ada.clone();
    let (task, preview) = ada.write(&Writer::assume_exclusive(1), Card::Task("ship"), [])?;
    let written = preview.change();
    preview.commit()?;
    bea.preview(&written)?.commit()?;

    // Ada retires the task while Bea concurrently attaches a note.
    ada.retire([task])?.commit()?;
    let (note, preview) = bea.write(&Writer::assume_exclusive(2), Card::Note(task), [])?;
    let noted = preview.change();
    preview.commit()?;

    // Derived retirement: retire notes whose target task is already gone.
    let mut preview = ada.preview(&noted)?;
    if preview.standing(task) == Standing::Gone {
        preview.retire(note);
    }
    preview.commit()?;

    bea.preview(&ada.changes_since(&bea.claim()))?.commit()?;
    assert_eq!(bea.live_len(), 0);
    assert!(ada == bea && !ada.lags(&bea.claim()));
    Ok(())
}
```

## Durable Fixed-Quota Writers (`DurableText`)

`DurableText` binds a `Text` replica to a `durable::Manifest` (shared base plus per-station insertion quotas) and an atomic compare-and-commit `Store` (with a Unix `FileStore` under `--features std`). Every edit is persisted together with a retry journal before returning. After `Stale` or `OutcomeUnknown`, the handle becomes inactive; reload the writer from its authoritative store with `DurableText::open` before checking `receipt` with the original operation ID or retrying.

```rust,no_run
# #[cfg(all(feature = "std", unix))]
# fn main() -> Result<(), Box<dyn std::error::Error>> {
use std::{num::NonZeroU32, path::Path};
use rhapsode::{
    DurableText,
    durable::{FileStore, Manifest, OperationId},
    text::{DocumentId, Limits, Writer},
};

let manifest = Manifest::empty(
    DocumentId(43),
    [(1, 100), (2, 100)].into(),
    Limits::at_most(200),
    1000,
)?;
let dir = Path::new("/var/lib/editor/document-43/station-1");
let store = FileStore::open(dir, 1_048_576)?;
let mut ada = DurableText::create(&manifest, Writer::assume_exclusive(1), store)?;

let id = OperationId::new(NonZeroU32::new(1).ok_or("op id")?);
let view = ada.view_version();
let accepted = ada.insert(id, view, 0, "café")?;
drop(ada);

let store = FileStore::open(dir, 1_048_576)?;
let mut ada = DurableText::open(&manifest, Writer::assume_exclusive(1), store)?;
assert_eq!(ada.receipt(id, view, &(0..0), "café")?, Some(accepted));
# Ok(())
# }
# #[cfg(not(all(feature = "std", unix)))]
# fn main() {}
```

## Host Responsibilities

- **Exclusive writer stations:** Assign distinct station IDs per active writer on a document, collection, or domain. Persist local state before publishing changes; never resume a station from stale state (if a peer reports a newer local prefix, `Text` returns `Error::WriterAhead` and `DurableText` halts allocation until recovered).
- **Authenticated transport:** Checksums detect accidental corruption only. Authenticate peers and bind them to the right document or manifest before absorbing frames.
- **Explicit limits:** `Limits::default()` allows up to one million retained loci (including tombstones). Choose a smaller cap with `Limits::at_most` for servers and browsers.

## Documentation, Requirements & License

- API reference: [docs.rs/rhapsode](https://docs.rs/rhapsode)
- Wire format specification: `WIRE.md` (bundled in the crate package)
- Requires Rust 1.98 or later.
- Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
