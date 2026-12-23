# fora

Deterministic causal messaging: mailboxes, threads, labels, and retrieval.

`fora` represents a replicated message board as a pure value built on [`minerva`](https://docs.rs/minerva). It is `#![no_std]` with `alloc`, forbids `unsafe` code, and performs no clock reads, randomness, networking, or filesystem I/O. The host supplies timestamps and handles persistence, transport, and authentication: local mutations return a `Delta` (or `Sent`, which carries one) to encode with `Journal::entry` or `Delta::frames`, and after a successful `Station::absorb` the host persists the input `Delta` or a fresh `Board::snapshot`.

```toml
[dependencies]
fora = "0.1"
```

## Properties

- **Concurrent sends never collide.** Each station mints causal identities in its own namespace (`station:counter`).
- **Retired messages stay gone.** Replayed, duplicated, or reordered frames cannot revive an acknowledged message.
- **One round trip repairs any loss.** A replica sends a compact `Beacon` and absorbs the `Delta` frames it is owed; converged peers stay silent.
- **Reading is separate from retiring.** Read marks are tracked per reader and mailbox, and marking an entire mailbox read costs a single record regardless of mailbox size.
- **Threads stay coherent under reordering.** Replies carry both their parent ID and root thread ID, so late or orphaned replies still attach to the right thread.
- **Deterministic pagination.** Any two replicas holding the same board return identical query pages and cursors regardless of delivery order.
- **Atomic refusals.** Every `Limits` ceiling is validated up front; a refused operation leaves the board completely unchanged.

## Quickstart

```rust
use core::num::NonZeroU32;
use fora::{Address, Draft, Frame, Limits, Query, Station, Topic};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits::default();
    let mut worker = Station::new(NonZeroU32::new(1).ok_or("station")?, limits)?;
    let mut owner = Station::new(NonZeroU32::new(2).ok_or("station")?, limits)?;
    let inbox = Address::new("owner")?;

    let sent = worker.send(
        1_000,
        Draft {
            to: inbox.clone(),
            from: Address::new("worker")?,
            topic: Topic::new("thread:1")?,
            reply: None,
            body: b"ready for review".to_vec(),
        },
    )?;

    // Even if every initial datagram was lost, one beacon round trip repairs it.
    let beacon_bytes = owner.board().beacon().encode();
    let Frame::Beacon(beacon) = Frame::decode(&beacon_bytes, &limits)? else {
        return Err("expected beacon".into());
    };
    for bytes in worker.board().owed(&beacon).frames(&limits) {
        if let Frame::Delta(delta) = Frame::decode(&bytes, &limits)? {
            owner.absorb(1_001, &delta)?;
        }
    }

    let page = owner
        .board()
        .query(&Query::mailbox(inbox.clone()).unread_by(inbox));
    assert_eq!(page.entries[0].id, sent.id);

    // Retired messages stay gone even if the original delta arrives again.
    owner.retire([sent.id])?;
    owner.absorb(1_002, &sent.delta)?;
    assert!(owner.board().is_empty());
    Ok(())
}
```

## Persistence and glancing

Hosts persist a periodic `Board::snapshot` alongside an append-only `Journal` of recent deltas. On restart, `Station::recover` replays the journal over the snapshot. Short-lived processes (such as CLI hooks or status bars) can inspect unread counts and previews via `Glance` without constructing a full `Board` or knowing the writer's `Limits`:

```rust
use core::num::NonZeroU32;
use fora::{Address, Draft, Glance, Journal, Limits, Station, Topic};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let id = NonZeroU32::new(1).ok_or("station")?;
    let limits = Limits::default();
    let mut station = Station::new(id, limits)?;
    let inbox = Address::new("owner")?;

    // Save an initial snapshot, then append each change to the journal.
    let snapshot = station.board().snapshot();
    let sent = station.send(
        1_000,
        Draft {
            to: inbox.clone(),
            from: Address::new("worker")?,
            topic: Topic::new("thread:1")?,
            reply: None,
            body: b"ready for review".to_vec(),
        },
    )?;
    let journal_bytes = Journal::entry(&sent.delta);

    // Short-lived reader: read the journal BEFORE the snapshot if the station may compact concurrently.
    let journal = Journal::read(&journal_bytes)?;
    let glance = Glance::new(&snapshot, &journal)?;
    let (unread, previews) = glance.recent(&inbox, &inbox, 5, 64);
    assert_eq!(unread.count, 1);
    assert_eq!(&*previews[0].head, b"ready for review");

    // Full restart recovery:
    let recovered = Station::recover(id, limits, &snapshot, &journal)?;
    assert_eq!(recovered.board(), station.board());
    Ok(())
}
```

## Core types

- **`Station`**: owns one writer identity and applies local mutations (`send`, `retire`, `label`, `unlabel`, `mark_read`, `mark_all_read`, `forget_read`, `absorb`, `recover`). Not `Clone`.
- **`Board`**: read-only view of live messages, threads, labels, read marks, snapshots, and anti-entropy (`beacon`, `owed`, `lags`).
- **`Delta`**: the single unit of state transfer across sends, retirements, repairs, snapshots, and journal entries.
- **`Beacon`**: compact summary of a replica's causal history and live digests for single-round-trip anti-entropy.
- **`Query` / `Page` / `Cursor`**: deterministic filtering and cursor-based pagination ordered by hybrid timestamp then message ID.
- **`Journal` & `Glance`**: crash-tolerant append-only delta framing and lightweight unread inspection across a snapshot and journal without booting a `Station`.

## Host duties

`fora` enforces causal convergence and resource ceilings, while the host is responsible for durability, transport, and trust:

1. **One `Station` per station ID.** Never run two active writers with the same ID; they would mint colliding causal identities.
2. **Persist before publishing.** Save every state change before sending frames or answering a `Beacon`:
   - Append deltas to a `Journal` (paying only the cost of the change) and `fsync` each append.
   - Whenever creating or replacing the snapshot and journal (at initial station enrollment, during periodic compaction, and immediately after `Station::recover` on restart), atomically replace the snapshot first (write a staged file, `fsync` it, rename it over the snapshot, and `fsync` the containing directory), and only then atomically replace the journal with a new empty file using the same stage-sync-rename-sync sequence. Never overwrite a snapshot or truncate a journal in place: in-place writes can lose the only recoverable snapshot on crash or expose torn state to concurrent `Glance` readers.
   - Before a newly initialized station publishes anything, also `fsync` the parent of every directory created for it (including an already-existing parent) so a crash cannot lose the station directory and permit identity reuse.
3. **Authenticate frames before `Station::absorb`.** `fora` proves convergence, not authorship. Any peer whose frames you absorb can send under any `Address` and retire any message.
4. **Deliver complete deltas and never reuse lost state.** Send every frame emitted by `Delta::frames`. If local state is lost or rolled back (`Refusal::Unminted`), enroll the node under a fresh station ID rather than reusing the old one.
5. **Sweep obsolete labels and departed readers.** Thread/topic labels and read marks outlive the messages they cover and count against `Limits`. Use `Board::tagged_subjects` and `Board::readers` to reclaim labels on completed threads/topics and read marks for departed readers.

See the bundled reference host in `examples/host/host.rs` (`cargo run --example host` on Unix) for a working example using two files, Ed25519 frame signatures, and UDP sockets. Note that `examples/host/demo.rs` derives predictable demonstration keys from the station ID for ease of running; real deployments must provision genuine private keys. Its test suite (`cargo test --example host`) exercises packet loss, forged datagrams, disk write failures, truncated and corrupted journals, concurrent snapshot compaction, and post-restart sweeps.

## Documentation

- API reference: [docs.rs/fora](https://docs.rs/fora)
- Architecture, invariants, wire format, and host protocol: `docs/design.adoc` (bundled in the crate package)

## Requirements & License

Requires Rust 1.98 or later. `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`.

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
