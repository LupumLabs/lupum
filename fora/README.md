# fora

Deterministic causal messaging for offline-capable systems and agent networks: mailboxes, threads, labels, read marks, and crash-safe persistence.

`fora` is a replicated message board without a server. Each program keeps a full copy and exchanges compact frames over any transport, however lossy, until all copies agree. Use it for a bounded group of programs or agents that authenticate each other and must keep working while disconnected. It is not built for untrusted open networks, work queues, or unbounded archives.

Built on [`minerva`](https://docs.rs/minerva) and [`rhapsody`](https://docs.rs/rhapsody), `fora` is a pure `#![no_std]` + `alloc` state machine with `#![forbid(unsafe_code)]`. It performs no clock reads, randomness, networking, or filesystem I/O. Your host supplies timestamps, transport, authentication, and storage; `fora` enforces causal convergence, save-before-send ordering, and strict resource limits.

```toml
[dependencies]
fora = "0.3"
```

> **Standalone Use & Dependencies (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`):**
> Use `fora` standalone via `cargo add fora@0.3.0` for deterministic, bounded causal message boards, threads, labels, and search.
> Sibling dependencies (all `MIT OR Apache-2.0`): `rhapsody` (zero-I/O causal replicated store) and `minerva` (hybrid logical clocks and causal dot sets), plus `thiserror`.

## Role in the LUPUM Ecosystem

`fora` lives in [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (`MIT OR Apache-2.0`) alongside its causal foundations and sibling state libraries:

- **Causal foundations:** [`minerva`](https://docs.rs/minerva) provides hybrid logical clocks (`Kairos`) and dot sets; [`rhapsody`](https://docs.rs/rhapsody) provides the `#![no_std]` causal domain store (`DotRuns`, `Run`, transactional previews) that `fora` builds on.
- **Sibling replicated state:** [`rhapsode`](https://docs.rs/rhapsode) handles collaborative plain text, registers, sets, and maps; `fora` handles structured mailboxes, threads, labels, read marks, and beacon sync.
- **Higher-level consumers & policy:** [`polis`](https://github.com/LupumLabs/wolfgang) (in `LupumLabs/wolfgang`) coordinates multi-agent threads and governance over causal messaging; hosts compose `fora` directly with `plethos` for append-only storage and `wolves` for capability and information-flow policy.

## Why `fora`

- **Collision-free concurrent writes:** Each station mints causal message IDs in its own namespace (`station:counter`).
- **Save-before-send by construction:** Mutations never hand back outbound network frames directly. A station yields a `Saving` buffer to write and `fsync` first; outbound deltas (`Saving::done`) and anti-entropy answers (`Station::saved`) are emitted only after durability is confirmed.
- **Permanent retirements:** Replayed, duplicated, or reordered frames can never resurrect a retired message.
- **Single-round-trip sync:** A peer sends a compact `Beacon` and absorbs the `Delta` frames it is missing; converged peers owe each other nothing.
- **Compact read state:** Read marks are tracked per reader and mailbox. Marking an entire mailbox read costs one record; when encoded, its size scales with live read messages and must fit in a single frame.
- **Threads survive reordering:** Replies carry both parent ID and root thread ID, so late or out-of-order replies attach to the right thread.
- **Deterministic pagination & atomic refusals:** Any two replicas holding the same board list messages in identical order and cut identical pages regardless of arrival order. Every `Limits` check runs up front, leaving the station untouched on refusal.

## Quick Start

```rust
use core::num::NonZeroU32;
use fora::{Address, BoardId, Delta, Draft, Frame, Limits, Query, Save, Station, Topic};

/// Persists pending state and returns outbound changes.
/// A real host writes and fsyncs `Saving::bytes()` before calling `done()`.
fn save(station: &mut Station) -> Delta {
    match station.save() {
        Save::Nothing => Delta::empty(station.board_id()),
        Save::Entry(entry) => entry.done(),
        Save::Snapshot(whole) => whole.done(),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let board = BoardId::from_bytes(*b"example-board-01");
    let limits = Limits::default();
    let mut worker = Station::new(board, NonZeroU32::new(1).ok_or("station")?, &limits)?;
    let mut owner = Station::new(board, NonZeroU32::new(2).ok_or("station")?, &limits)?;
    let inbox = Address::new("owner")?;

    // Every new station persists an initial snapshot before speaking to peers.
    let _ = save(&mut worker);
    let _ = save(&mut owner);

    let sent = worker.send(
        1_000,
        Draft {
            to: inbox.clone(),
            from: Address::new("worker")?,
            topic: Topic::new("thread:1")?,
            kind: 0,
            reply: None,
            body: b"ready for review".to_vec(),
        },
    )?;
    let news = save(&mut worker);

    // Even if the initial datagram is dropped, one beacon round trip repairs it.
    let beacon_bytes = owner.saved().ok_or("unsaved")?.beacon().encode();
    let Frame::Beacon(beacon) = Frame::decode(board, &beacon_bytes, &limits)? else {
        return Err("expected beacon".into());
    };
    let owed = worker.saved().ok_or("unsaved")?.owed(&beacon)?;
    for bytes in owed.frames(&limits) {
        if let Frame::Delta(delta) = Frame::decode(board, &bytes, &limits)? {
            owner.absorb(1_001, &delta)?;
        }
    }

    let unread = Query::mailbox(&inbox).unread_by(&inbox);
    let first = owner.board().query(unread).next();
    assert_eq!(first.map(|entry| entry.id), Some(sent.id));

    // Retirement propagates like any other delta and stays permanent across late replays.
    owner.retire([sent.id])?;
    let gone = save(&mut owner);
    worker.absorb(1_002, &gone)?;
    owner.absorb(1_002, &news)?;
    assert!(owner.board().is_empty() && worker.board().is_empty());
    Ok(())
}
```

## Persistence & Lightweight Inspection (`Glance`)

Hosts persist a periodic snapshot alongside an append-only `Journal` of entries and restore full state on restart via `Station::recover`. `Station::save` indicates which write is due next.

Short-lived readers (CLI hooks, status bars, editor badges) can use `Glance` to list unread messages straight from snapshot and journal bytes without booting a `Station`, building a full `Board`, or knowing the writer's `Limits`. `Glance` borrows message bodies directly from those bytes without copying or writing to disk. When polling an unchanged snapshot alongside a growing journal, call `Glance::with_journal` on a cached base `Glance` to layer only the journal (`0 B` allocated on an empty journal). Always cap read sizes on snapshot and journal files, and fail on oversized files rather than truncating them (truncating a journal mimics a crash tail and silently hides recent messages).

```rust
use core::num::NonZeroU32;
use fora::{Address, BoardId, Draft, Glance, Journal, Limits, Save, Station, Topic};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let board = BoardId::from_bytes(*b"example-board-01");
    let id = NonZeroU32::new(1).ok_or("station")?;
    let limits = Limits::default();
    let mut station = Station::new(board, id, &limits)?;
    let inbox = Address::new("owner")?;

    // Stage and fsync the initial snapshot, rename into place, fsync the directory,
    // and install an empty journal the same way before calling `done()`.
    let whole = station.snapshot();
    let snapshot = whole.bytes().to_vec();
    let _ = whole.done();

    let _ = station.send(
        1_000,
        Draft {
            to: inbox.clone(),
            from: Address::new("worker")?,
            topic: Topic::new("thread:1")?,
            kind: 0,
            reply: None,
            body: b"ready for review".to_vec(),
        },
    )?;

    // Append each entry to the journal and fsync before calling `done()`.
    let Save::Entry(entry) = station.save() else {
        return Err("a snapshot is due".into());
    };
    let journal_bytes = entry.bytes().to_vec();
    let news = entry.done();
    assert_eq!(news.frames(&limits).len(), 1);

    // Concurrent readers must read the journal BEFORE the snapshot so a concurrent
    // compaction cannot skip entries between the two reads.
    let journal = Journal::read(&journal_bytes)?;
    let base = Glance::new(board, &snapshot, &Journal::default())?;
    let glance = base.with_journal(&journal)?;
    let unread = glance.unread(&inbox, &inbox);
    assert_eq!(unread.len(), 1);
    assert_eq!(unread[0].body, b"ready for review");

    // Full recovery on restart:
    let recovered = Station::recover(board, id, &snapshot, &journal, &limits)?;
    assert_eq!(recovered.board(), station.board());
    Ok(())
}
```

## Core Types

- **`BoardId`**: 16-byte domain-separation identifier carried in every frame, snapshot, and journal header and checked end to end across `Station`, `Board`, `Delta`, `Beacon`, `Glance`, and `Frame::decode`.
- **`Station`**: owns one writer identity and applies mutations (`send`, `supersede`, `retire`, `label`, `unlabel`, `mark_read`, `mark_all_read`, `forget_read`, `sweep`, `absorb`, `recover`) plus O(1) cached `beacon()` (`0 B` on repeated quiet polls). Intentionally not `Clone`.
- **`Absorbed`**: incremental change summary returned by `Station::absorb` (`arrived`, `retired`, `mailboxes`, `topics`, `readers`) so live UIs update in O(1) without rescanning boards.
- **`Batch`**: atomic group of writes created by `Station::batch` and committed with `Batch::commit`; dropping it leaves state unchanged. Uncommitted batches cannot be saved or sent.
- **`Draft` & `Message`**: opaque-body messages carrying an immutable `kind: u16` tag (default `0`) and optional causal `reply: Option<Reply>` (`Message::in_reply_to`, `Board::reply_to`, `Draft::new` / `with_kind` / `with_reply`).
- **`Save` & `Saving`**: `Station::save` returns `Save::Nothing`, `Save::Entry`, or `Save::Snapshot` (required on startup and after any failed save). `Saving::into_snapshot` upgrades an entry to a full snapshot when compacting. `Saving::done` confirms durability and returns the outbound `Delta` covering local writes and retirements (large saves may defer removals to beacon repair; absorbed peer state only emits newly excluded mail on read marks).
- **`Saved`**: read-only anti-entropy handle (`beacon`, `owed`, `owed_authored`) returned by `Station::saved()` only when `Station::save()` is `Save::Nothing`.
- **`Board`**: read-only view of live messages, threads, labels, read marks, O(log N) `mailbox_len`/`topic_len`, snapshot restoration, and explicit zero-residue epoch rollover (`Board::reseed`).
- **`Delta`**: unified transfer unit for sends, retirements, anti-entropy repairs, snapshots, and journal entries. Encodes all frames (`frames`) or bounded chunks (`frames_from`), and exposes read-only claim iterators (`messages`, `labels`, `read_marks`, `withheld_dots`, `retired_runs`) for authorization preflight.
- **`Beacon`**: compact range-based summary with a 128-bit incremental whole-board digest shortcut (O(1) quiet rounds) and contradiction fallback. Always fits inside one frame of its sender's `max_frame_bytes`.
- **`Query`**: deterministic filter ordered by hybrid timestamp, then message ID (`Board::query` for full iteration; `Board::page` returning a `Page` and continuation `Cursor`).
- **`Journal` & `Glance`**: crash-tolerant append-only delta log and lightweight reader over snapshot + journal bytes (`with_journal`, `unread`, `unread_newest`, `unread_counts`, `unread_in_topic`, `unread_in_thread`, and bounded min-heap `topic_tail`).

## Host Responsibilities

`fora` enforces causal convergence and resource ceilings. The host owns identity, durability, trust, and pacing:

### Identity & Durability
- **One active `Station` per station ID.** Never run two writers under the same station ID, and never reuse an ID after storage loss or rollback (`Refusal::Unminted`); enroll the node under a fresh station ID instead.
- **Keep `Saving::bytes()` disk-only and private until `fsync`.** Never transmit `Saving::bytes()` or expose `Sent::id` externally before `Saving::done()` succeeds; a crash before `fsync` can erase uncommitted writes and allow ID reuse.
- **First-start directory sync.** Before calling the first `done()` on a newly created station, `fsync` the parent of every directory created for it so a crash cannot drop the directory.
- **Journal append vs atomic snapshot compaction.** Append each `Save::Entry` and `fsync` before `done()`. If writing fails, drop `Saving` without replaying the mutation; it remains in memory and `Station::save()` will require a `Save::Snapshot` until one succeeds. For `Save::Snapshot` and `Saving::into_snapshot` compaction (run whenever the journal outgrows the last snapshot), write a staged file, `fsync`, atomically rename over the snapshot, `fsync` the directory, and replace the journal with a fresh empty file via the same stage-sync-rename-sync sequence before calling `done()`. Never overwrite a snapshot or truncate a journal in place.

### Authentication & Trust
- **Authenticate and authorize peers before `Station::absorb`.** `BoardId` isolates boards on the wire, not peer identities. Any peer whose frames you absorb can post under any `Address` and retire any message. Wrap frames in authenticated envelopes covering `(board_id, sender, recipient, monotonic_seq, frame)` and check per-peer capabilities using the zero-copy `Delta` inspection iterators (`Delta::messages`, `Delta::labels`, `Delta::read_marks`, `Delta::withheld_dots`, `Delta::retired_runs`), for example by composing with `plethos` Ed25519 envelopes and `wolves` capability policy (see [composition-with-plethos-and-wolves.adoc](https://github.com/LupumLabs/lupum/blob/main/fora/docs/composition-with-plethos-and-wolves.adoc)).
- **Share one clock unit and epoch.** Pass timestamps to `send` and `absorb` in the same unit across all stations. `Limits::default()` assumes nanoseconds and tolerates 5 minutes of forward skew; peers refuse messages stamped further ahead until their clocks catch up.

### Beacons, Chunking & Pacing
- **Heartbeat beacons continuously.** Send each peer a `Beacon` on a regular schedule even when quiet (`Station::beacon()` allocates `0 B` on unchanged boards). Never rely on a later `Saving::done()` to re-deliver dropped or deferred changes; beacon repair is the authoritative catch-up path, and read mail can temporarily appear unread until repair completes.
- **Deliver complete deltas and chunk with forward progress.** Ship every frame from `Delta::frames`. When chunking with `Delta::frames_from`, retain the returned continuation dot per peer in memory (initially and after restart, start from your own station's first dot so multiple responders do not duplicate the same prefix). Vary frame send order across rounds (such as random shuffling) so congested sockets or rate limits do not drop the same slice repeatedly.
- **Pace replies and scope fan-out.** Answer at most one beacon per peer per heartbeat; if a peer refuses a frame, unthrottled replies will loop. In large fleets, gossip each beacon to a small random subset of peers. In hub-and-spoke topologies with direct-origin (non-relay) workers, answer the hub's beacon with `Saved::owed_authored` so workers emit only their own station's claims.

### Recovery & Reclamation
- **Quarantine files only on real corruption.** Check `is_damage()` on `DecodeError` and `RestoreError`. When `is_damage()` is false (`WrongBoard`, `Version`, `Limits`), the file may be intact and only require another build, `BoardId`, or higher `Limits`. Before `1.0`, a sound file from another `0.x` minor version can also appear damaged, so preserve refused files across upgrades.
- **Reclaim obsolete metadata and epoch residue.** Labels and read marks persist beyond retired messages and count toward `Limits`. Reclaim them atomically via `Station::sweep` / `Batch::sweep` (whose predicates receive `&Board` for zero-clone `mailbox_len`, `topic_len`, and `unread_count` checks), use `Station::supersede` for single-slot status updates, and roll over accumulated `DotRuns` residue or departed station slots onto a fresh `BoardId` via `Board::reseed`.

## Examples

- **`examples/host`**: bundled UDP + Ed25519 reference host (`cargo run --example host` / `cargo test --example host`) exercising packet loss, forged/replayed datagrams, disk failures, compaction, and simulated power cuts.
- **`examples/workload_bench.rs`**: deterministic local workload benchmark (`cargo run --release --example workload_bench`) exercising large snapshots, incremental `Glance::with_journal` polling, and `supersede` / `reseed` cycles.

## Documentation & Requirements

- API reference: [docs.rs/fora](https://docs.rs/fora)
- Architecture, wire format, and host protocol: [design.adoc](https://github.com/LupumLabs/lupum/blob/main/fora/docs/design.adoc)
- Upgrading from 0.2 (or 0.1.x) to 0.3: [migration-0.2-to-0.3.adoc](https://github.com/LupumLabs/lupum/blob/main/fora/docs/migration-0.2-to-0.3.adoc)
- Composing `fora` with `plethos` and `wolves`: [composition-with-plethos-and-wolves.adoc](https://github.com/LupumLabs/lupum/blob/main/fora/docs/composition-with-plethos-and-wolves.adoc)
- Real-time editor integration blueprint (60/120fps polling, O(1) `Absorbed`, status slots, clearance mapping): [editor-integration.adoc](https://github.com/LupumLabs/lupum/blob/main/fora/docs/editor-integration.adoc)
- Repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)
- Formal proofs for the underlying `minerva` causal layer: [`proofs/README.adoc`](https://github.com/LupumLabs/lupum/blob/main/proofs/README.adoc) and [`proofs/MinervaExtract/README.md`](https://github.com/LupumLabs/lupum/blob/main/proofs/MinervaExtract/README.md)
- Requires Rust 1.98 or later (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`) and a target with 64-bit atomics (required by `minerva`).

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
