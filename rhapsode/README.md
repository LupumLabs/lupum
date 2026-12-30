# Rhapsode

Replicated plain text, registers, sets, maps and causal records for the [LUPUM](https://github.com/LupumLabs/lupum) ecosystem, built on [`rhapsody`](https://docs.rs/rhapsody) and [`minerva`](https://docs.rs/minerva).

Edit replicas independently, offline or across processes, and exchange compact `RHAP` byte frames in any order. Replicas that hold the same history hold the same state, and one round trip fetches whatever a text, register, set or map has lost, if its limits admit that. Transport, authentication and storage policy stay with your application.

- **Five targets, one format:** Rust (`#![no_std]` + `alloc`, optional `std`), [Python](https://pypi.org/project/rhapsode/), [Node.js](https://www.npmjs.com/package/rhapsode), [Ruby](https://rubygems.org/gems/rhapsode) and freestanding WebAssembly (`rhapsode/wasm` bundled in the `rhapsode` npm package, compiled without embedded panic strings; hosts still recover from traps by re-initializing) exchange the same frames, and shared conformance suites hold all five to identical results.
- **Bounded:** every type has limits on what it retains. A replica in memory refuses whatever exceeds them with a typed error and stays as it was. A failed edit of `DurableText` may already be stored, see [below](#durable-text-durabletext). Cap the [length of a frame](#frames) too, before it is decoded.
- **Editor-ready and crash-safe:** incremental deltas (`receive_delta`), viewport slices (`slice`), `DocumentId`-scoped sticky anchors (`Anchor`), UTF-16/UTF-8/line-column coordinates (`text::coords`), generation rollover (`compact_snapshot`), and atomic append-journal checkpoints (`DurableText` + `FileStore`).
- **Records of your own, in Rust only:** a [`Domain`](#application-records-domaindomain) replicates them under one causal history, and leaves two checks to you.
- **`#![no_std]` + `alloc`**, `#![forbid(unsafe_code)]`, synchronous, transport-neutral (requires 64-bit atomics).

## Role in the LUPUM Ecosystem

`rhapsode` is LUPUM's collaborative plain-text, replicated-collection, compact wire-frame, and crash-safe durable journaling crate:

- **Built on `rhapsody` and `minerva`:** `minerva` supplies the core sequence and causal dot mechanics; `rhapsody` supplies the `no_std`, I/O-free causal domain store and replicated collections; `rhapsode` adds `Text`, `DurableText`, `RHAP` framing, editor helpers, and polyglot bindings.
- **Serves LUPUM hosts and runtimes:** provides deterministic replicated documents and state buffers for LUPUM editors, `wolfgang` workspaces, browser and edge WebAssembly apps (`rhapsode/wasm`), and polyglot harnesses (`lupum-plugin`, `maximus`).
- **Cleanly decoupled from sibling crates:** `rhapsode` does not own causal messaging or transport (`fora`, `polis`), general-purpose WAL or storage engines (`plethos`), or security and redaction policy (`beowulf`). Applications compose `rhapsode` frames over whichever transport, auth, and storage layers they choose.

> **Standalone Use & Dependencies (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`):**
> Use `rhapsode` standalone via `cargo add rhapsode@0.3.0` (or `pip`/`npm`/`gem install rhapsode`) for replicated plain text, registers, sets, maps, and portable byte frames.
> Sibling dependencies (all `MIT OR Apache-2.0`): `rhapsody` (zero-I/O causal replicated collections) and `minerva` (hybrid logical clocks and causal dot sets), plus `thiserror`.

## Install

```toml
# Rust 1.98 or newer
[dependencies]
rhapsode = "0.3"
```

```sh
pip install rhapsode          # CPython 3.10 or newer
npm install rhapsode          # Node.js 20.5+ (native N-API) and rhapsode/wasm (browsers, Workers, Deno, Bun, Node.js)
gem install rhapsode          # CRuby 4.0 or newer, compiled on installation
```

This page is about the Rust crate. Each of the other packages has a README of its own (`py/`, `ts/`, `rb/`, `wasm/`).

## Quick Start

Every type that lives in memory works the same way. A **writer** edits and gets a **change** to send. Changes may be lost, repeated or reordered. A **claim** says what a replica holds, and `changes_since(claim)` answers with the rest. A **snapshot** is the whole state. An edit of [`DurableText`](#durable-text-durabletext) returns a receipt instead, and its peers get the change by their claims.

```rust
use rhapsode::{
    Text, Writer,
    text::{DocumentId, TextError, TextLimits},
};

fn main() -> Result<(), TextError> {
    let document = DocumentId(42);
    let limits = TextLimits::default();
    let mut ada = Text::new(document, Writer::assume_exclusive(1), limits);
    let mut bea = Text::new(document, Writer::assume_exclusive(2), limits);

    let typed = ada.insert(0, "café")?;
    bea.receive(&typed)?;
    let a = ada.insert(4, "!")?;
    let b = bea.insert(4, " ☕")?;

    ada.receive(&b)?;
    bea.receive(&a)?;
    assert_eq!(ada.text(), bea.text());
    assert_eq!(ada.len(), 7);

    // One claim round trip repairs missed edits without per-peer buffering.
    let mut carol = Text::new(document, Writer::assume_exclusive(3), limits);
    carol.receive(&ada.changes_since(&carol.claim())?)?;
    assert_eq!(carol.text(), ada.text());
    Ok(())
}
```

`Text` counts positions in Unicode scalars, and a change is as large as its edit, not as the document. A change that builds on history the replica lacks is refused as `TextError::Premature`, and a claim fetches that history. There is no need to buffer.

## Editor Helpers, Deltas, and Rollover

Editors and UI mirrors do not need to copy the full document on every remote edit:

- `Text::receive_delta` (and `DurableText::receive_delta`) returns sequential scalar `TextDelta` splices (deletes in descending order, then inserts in ascending order) that transform the pre-merge visible text into the post-merge text. `ObservedSet::receive_delta` and `ObservedMap::receive_delta` return structured key deltas.
- `Text::slice` (and `DurableText::slice`) extracts a half-open scalar range without materializing the rest of the document.
- `Text::anchor_at` and `Text::resolve_anchor` maintain `DocumentId`-scoped sticky `Anchor` positions (`Bias::Left` or `Bias::Right`, serializable as 38-byte tokens with `to_bytes` / `from_bytes`).
- `rhapsode::text::coords` translates between Unicode scalar offsets, UTF-16 code units, UTF-8 byte offsets, and 0-based `(line, column)` pairs.
- `Text::compact_snapshot` / `Snapshot::compact_into` rolls live text into a fresh `DocumentId` with zero tombstones once writes on the old generation are frozen and drained.

```rust
use rhapsode::{
    Text, Writer,
    text::{Bias, DocumentId, TextDelta, TextLimits, coords},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let doc = DocumentId(42);
    let limits = TextLimits::default();
    let mut ada = Text::new(doc, Writer::assume_exclusive(1), limits);
    let mut bea = Text::new(doc, Writer::assume_exclusive(2), limits);

    let init = ada.insert(0, "hi 🐺\nworld")?;
    bea.receive(&init)?;

    // Anchor sticks to the start of "world" across concurrent edits before it.
    let cursor = bea.anchor_at(5, Bias::Right)?;
    let edit = ada.insert(0, "say ")?;
    let deltas = bea.receive_delta(&edit)?;
    assert_eq!(deltas, vec![TextDelta::Insert { offset: 0, text: "say ".into() }]);
    assert_eq!(bea.resolve_anchor(cursor)?, Some(9));
    assert_eq!(bea.slice(9..14)?, "world");
    assert_eq!(coords::scalar_to_utf16(&bea, 9)?, 10);

    // Roll live text into a fresh generation without old tombstones.
    let fresh = bea.compact_snapshot(DocumentId(43), 0, limits)?;
    assert_eq!(fresh.document(), DocumentId(43));
    Ok(())
}
```

## Registers, Sets and Maps (`collections`)

- `MultiValueRegister` holds one value. Concurrent assignments are all kept until a writer that has seen them assigns again.
- `ObservedSet` holds keys. A removal ends the additions that its writer has seen, so a concurrent addition survives it.
- `ObservedMap` holds a register under each key, and keys come and go as in a set.

Values are anything `Canonical` and `Clone`, such as byte strings. Keys must be `Ord` too, and are looked up by any borrowed form, such as `&[u8]` for a `Vec<u8>`. A `for` loop over `&set` yields its keys, and one over `&map` each key with its `Read`.

```rust
use rhapsode::{
    ObservedMap, Scope, Writer,
    collections::{CollectionLimits, Frame, FrameLimits, MapChange, MapEdit, Read},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let scope = Scope { object: 42, domain: 7, generation: 0 };
    let limits = CollectionLimits::default();
    let [mut ada, mut bea] =
        [1, 2].map(|station| ObservedMap::new(scope, Writer::assume_exclusive(station), limits));
    let title = b"title".to_vec();

    // A frame carries each change, within limits that all replicas share.
    let frames = FrameLimits::default();
    let frame = ada.put(title.clone(), b"draft".to_vec())?.change().to_bytes(frames)?;
    bea.receive(&MapChange::from_bytes(&frame, frames)?)?;

    // Neither knows of the other's edit, so both values stay.
    let a = ada.put(title.clone(), b"final".to_vec())?;
    let b = bea.put(title.clone(), b"review".to_vec())?;
    ada.receive(b.change())?;
    assert_eq!(ada.get(&title), Read::Concurrent { versions: 2 });

    // The change to Bea was lost. Her claim brings it.
    drop(a);
    bea.receive(&ada.changes_since(&bea.claim())?)?;
    assert_eq!(bea.get(&title), Read::Concurrent { versions: 2 });

    // A prepared batch changes nothing until it commits, and then it cannot fail.
    let edit = ada.prepare(vec![MapEdit::Put(title.clone(), b"agreed".to_vec())])?;
    let frame = edit.change().to_bytes(frames)?;
    edit.commit();
    bea.receive(&MapChange::from_bytes(&frame, frames)?)?;
    assert_eq!(bea.get(&title).value(), Some(&b"agreed".to_vec()));
    Ok(())
}
```

## Application Records (`domain::Domain`)

`Domain` replicates immutable application-defined records under one causal history. Records stay live until retired and never resurrect. Every mutation yields a `Preview` first so applications can inspect incoming state, derive cascading retirements deterministically, and update secondary indices between `ready` and infallible `commit`. Records that implement `Canonical` travel in `Frames`. A host with a format of its own can take every value apart and rebuild it.

A `Domain` leaves two checks to you that text, registers, sets and maps make themselves:

- **A writer that fell behind.** If a change names an event of your own station past `seen().latest(station)`, your writer has resumed from older state. Look for that before you commit.
- **Digests that agree.** An exact claim gives the number of live records of each station and a 64-bit sum over them. Replicas that have retired different records do not notice it if both agree, and a peer can forge that.

```rust
use rhapsode::domain::{
    Domain, DomainError, DomainLimits, Dot, Fingerprint, Record, Standing, Writer,
};

#[derive(Clone, PartialEq, Eq)]
enum Card {
    Task(&'static str),
    Note(Dot),
}

impl Record for Card {
    fn fingerprint(&self) -> Fingerprint {
        match self {
            Self::Task(title) => Fingerprint::of(&[b"task", title.as_bytes()].concat()),
            Self::Note(on) => Fingerprint::of(format!("note {on}").as_bytes()),
        }
    }
}

fn main() -> Result<(), DomainError> {
    let mut ada = Domain::new(DomainLimits::default());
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
    assert!(ada == bea && !ada.is_behind(&bea.claim()));
    Ok(())
}
```

## Durable Text (`DurableText`)

`DurableText` binds a `Text` replica to a `durable::Manifest`, which holds the shared base and an insertion quota for each station, and to a `Store` that keeps its checkpoint. A commit names the checkpoint that it builds on, and the store refuses it if another took its place. An edit returns once it is stored with its receipt, so it can be retried under the same operation ID.

A store replaces the whole checkpoint or appends the record of one edit to it. `FileStore`, on Unix with the feature `std`, does both and syncs each commit. After `Stale` or `OutcomeUnknown` the writer is inactive. Call `reload`, and ask for the `receipt` of the operation before you retry.

```rust,no_run
#[cfg(all(feature = "std", unix))]
fn open_durable() -> Result<(), Box<dyn std::error::Error>> {
    use std::{num::NonZeroU32, path::Path};
    use rhapsode::{
        DurableText, Writer,
        durable::{FileStore, Manifest, OperationId},
        text::{DocumentId, TextLimits},
    };

    let manifest = Manifest::empty(
        DocumentId(43),
        [(1, 100), (2, 100)].into(),
        TextLimits::default().with_max_retained(200),
        1000,
    )?;
    let dir = Path::new("/var/lib/editor/document-43/station-1");
    let store = FileStore::open(dir, 1_048_576)?;
    let mut ada = DurableText::create(manifest.clone(), Writer::assume_exclusive(1), store)?;

    let id = OperationId::new(NonZeroU32::new(1).ok_or("op id")?);
    let view = ada.view_version();
    let accepted = ada.insert(id, view, 0, "café")?;
    drop(ada);

    let store = FileStore::open(dir, 1_048_576)?;
    let mut ada = DurableText::open(manifest, Writer::assume_exclusive(1), store)?;
    assert_eq!(ada.receipt(id, view, &(0..0), "café")?, Some(accepted));
    Ok(())
}
```

## Frames

`to_bytes` and `from_bytes` write and read the changes, claims and snapshots of a text, and with the trait `collections::Frame` those of a register, set or map. For a `Domain`, `Frames::records` has a method for each. A change is also read from the frame of a snapshot, so a replica receives both in the same way. `peek` tells the type, kind and object of a frame before anything is decoded.

```rust
use rhapsode::{
    Family, ObservedSet, Scope, Text, Writer,
    collections::{CollectionLimits, Frame, FrameLimits, SetChange},
    peek,
    text::{Change, DocumentId, TextLimits},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let document = DocumentId(42);
    let scope = Scope { object: 43, domain: 0, generation: 0 };
    let (limits, frames) = (TextLimits::default(), FrameLimits::default());
    let [(mut note, mut tags), (mut note_copy, mut tags_copy)] = [1, 2].map(|station| {
        let writer = || Writer::assume_exclusive(station);
        let tags = ObservedSet::new(scope, writer(), CollectionLimits::default());
        (Text::new(document, writer(), limits), tags)
    });

    let typed = note.insert(0, "café")?.to_bytes()?;
    let tagged = tags.insert(b"menu".to_vec())?.change().to_bytes(frames)?;
    for frame in [typed, tagged] {
        // Nothing is verified yet. This only finds the replica that the frame is for.
        let header = peek(&frame)?;
        let changed = match header.family {
            Family::Text if header.scope.object == document.0 => {
                note_copy.receive(&Change::from_bytes(&frame, limits)?)?
            }
            Family::Set if header.scope == scope => {
                tags_copy.receive(&SetChange::from_bytes(&frame, frames)?)?
            }
            _ => return Err("not one of ours".into()),
        };
        assert!(changed);
    }
    assert_eq!(note_copy.text(), "café");
    assert!(tags_copy.contains(b"menu".as_slice()));
    Ok(())
}
```

A frame names its type and kind, and ends in a CRC-32. There is one format, and until 1.0 a new minor version of this package may change it, see [Limits](#limits). Cap what a transport buffers by `TextLimits::max_bytes` for a text and `FrameLimits::max_bytes` for a register, set or map. For application records the cap is yours to choose, as the argument of `Frames::records`, and a preview copies new records before it counts them. A few bytes can stand for many removed characters, so what a text takes in memory depends on its `TextLimits`, not on the length of its frames. [`WIRE.md`](https://docs.rs/crate/rhapsode/0.3/source/WIRE.md) has the layout.

## Runnable Examples

Two self-contained examples ship with the crate (run inside `rhapsode/` from a
monorepo checkout, or directly inside a crate checkout):

```sh
(cd rhapsode && cargo run -p rhapsode --example sync_hub)
(cd rhapsode && cargo run -p rhapsode --features std --example durable_recovery)
```

- `examples/sync_hub.rs`: multiplexes `Text`, `ObservedMap`, and `ObservedSet` over one queue with `peek()`, repairs dropped/reordered frames via `Premature` -> `claim()` -> `changes_since()`, and handles `WriterBehind`.
- `examples/durable_recovery.rs`: exercises `DurableText` + `FileStore` contention (`Stale`), ambiguous commits (`OutcomeUnknown`), `reload()` + `receipt()` idempotence, and peer sync on Unix (on non-Unix platforms it prints a prerequisite notice and exits cleanly).

## Limits

What the library does not do, and what it needs from you:

- **One writer for each station.** Give every active writer of a document, collection or domain a station of its own. Store its state before you publish its changes, and never resume a station from older state. If a peer knows the writer of a text, register, set or map better than it does itself, that is refused as `WriterBehind`, and `DurableText` stops until it has recovered. A `Domain` does not check this.
- **Authenticated peers.** A checksum detects accidental damage only. Authenticate peers, and tie them to the right document or manifest.
- **The same minor version and limits everywhere.** Replicas that exchange frames, and a process that opens a checkpoint, must run the minor version that wrote them. Nothing checks this for you. A replica with lower limits refuses what its peers admit, and can stay behind for good.
- **Claims, not changes alone.** Until a claim is answered, a set or map that missed a change can still show what that change had replaced or removed.
- **Removed text still counts.** Its characters are kept as tombstones, never collected, and count toward the limit. `TextLimits::default()` admits 100,000 characters and `TextLimits::MAX` a million, so choose a limit that suits the memory at hand and the edits to come. Use `compact_snapshot` / `Snapshot::compact_into` to roll live text into a fresh document generation once writes on the old generation are frozen and drained.
- **Entries, not bytes of memory.** The limits of a replica count characters, records, stations, gaps, keys and versions. `FrameLimits` cap the frames, and with them the length of each value or key. A replica does not: it can commit a longer one, which then fits no frame. So encode the change of a prepared edit before you commit it, as above.
- **Plain text.** There is no formatting, and no Unicode normalization.
- **Files on Unix only.** `FileStore` needs advisory locks, a durable `fsync` and an atomic rename. It has been tested against failed and interrupted writes, not against a real power cut.

## Features

| Feature | Default | Purpose |
| --- | --- | --- |
| `std` | No | Adds `durable::FileStore`, which keeps checkpoints in files on Unix. |

## Documentation and License

- API reference: [docs.rs/rhapsode](https://docs.rs/rhapsode)
- The engine of registers, sets, maps and records, without frames or files: [`rhapsody`](https://docs.rs/rhapsody)
- Repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum), under `rhapsode/`
- Formal proofs for the underlying `minerva` / `rhapsody` causal cores: [`proofs/README.adoc`](https://github.com/LupumLabs/lupum/blob/main/proofs/README.adoc) and [`proofs/MinervaExtract/README.md`](https://github.com/LupumLabs/lupum/blob/main/proofs/MinervaExtract/README.md)
- Wire format: [`WIRE.md`](https://docs.rs/crate/rhapsode/0.3/source/WIRE.md), also in the crate
- Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://opensource.org/licenses/LICENSE-2.0), at your option.
