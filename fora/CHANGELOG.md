# Changelog

## 0.3.0 (2026-12-30)

**0.3.0 supersedes the unreleased 0.2.0 preparation and changes the wire format, so upgrade all
stations of a network together, and start each with a new ID, no files, and no queued frames.**
Every frame, snapshot, and journal entry now carries a 16-byte `BoardId` (frame kinds 5, 6, and 7),
beacons use row summaries with a 128-bit whole-board digest, read marks are mailbox-scoped, and
message records carry an immutable `kind: u16` tag. The format `VERSION` stays `1` before 1.0, so
files from 0.1.0 are not rejected by version number alone. Keep rejected files: to carry old mail
forward, read it with a 0.1.0 build and send it again. See `docs/migration-0.2-to-0.3.adoc` for
direct `0.1.x -> 0.3` upgrade instructions.

### A station speaks only of what is saved

A crash after sending an unsaved write lets a station give the same identity to another message. A
station now gives out nothing to ship before it is saved. The host still has to call `done` only once
the bytes are on disk, and to send nothing out of the bytes themselves.

- Writes return no `Delta`. `retire`, `label`, `unlabel`, `mark_read`, `mark_all_read`, and
  `forget_read` return `Result<(), Refusal>`, and `Sent` has no `delta`.
- `Station::save` says what the disk lacks: `Save::Nothing`, `Save::Entry` with everything unsaved,
  written or absorbed, or `Save::Snapshot` of the whole board. Store the bytes, and after a snapshot
  empty the journal too. Then call `Saving::done` for the `Delta` to ship.
- A snapshot is due at first, after a restart, and after a save that failed. `Saving::into_snapshot`
  converts an entry into a snapshot when a journal has grown too long.
- `beacon`, `owed`, and `owed_authored` live on `Saved`, returned by `Station::saved` while nothing
  is unsaved. `Station::beacon(&mut self)` caches the latest beacon for O(1) quiet polls.

| 0.1.0 | 0.3.0 |
|---|---|
| `Journal::entry(&sent.delta)` | `station.save()`, then the `bytes()` of an `Entry` |
| `board().snapshot()`, to store it | `station.snapshot()`, then `bytes()` |
| `sent.delta.frames(&limits)` | `saving.done().frames(&limits)` |
| `board().beacon()`, `board().owed(&beacon)` | `station.saved()`, then `beacon()` / `owed(&peer)?` |
| `board.query(&query).entries` | `board.query(query)`, or `board.page(query, most).entries` |
| `Unread::peek(&snapshot, &me, &me)?.count` | `Glance::new(board_id, &snapshot, &Journal::default())?.unread_newest(&me, &me)` |
| `Station::restore(id, limits, &snapshot)` | `Station::recover(board_id, id, &snapshot, &Journal::default(), &limits)` |

### Changed

- **Board isolation (`BoardId`):** Every entry point takes a `BoardId` and fails closed on mismatch
  (`DecodeError::WrongBoard` / `Refusal::WrongBoard`): `Station::new`, `Station::recover`,
  `Board::restore`, `Glance::new`, `Frame::decode`, `Delta::empty` (replacing `Delta::default`),
  `Delta::join`, `Saved::owed`, and `Board::is_behind`. `Saved::owed` and `Board::is_behind` return
  `Result<_, Refusal>`.
- **Dependencies:** Depends on `rhapsody 0.3` and `minerva 0.3.141`. `Board::seen` returns
  `DotRuns` and `Query::unseen_by` takes it (exporting `DotRuns` and `Run` in place of `DotSet`).
- **Argument order & limits:** `&Limits` come last (`Station::new`, `Board::restore`,
  `Station::recover`, `Frame::decode`). `Station::restore` is removed; pass `&Journal::default()`
  to `Station::recover`. `LimitsError` is an enum and enforces `max_read_runs >= max_messages_per_box`.
  `Limits::max_context_exceptions` is `max_gaps` (`Limit::Gaps`), and `Limit` formats as its field
  name.
- **Immutable message `kind: u16`:** `Draft`, `Message`, and `Unread` carry `pub kind: u16`;
  `Unread` also exposes `to` and `reply`.
- **Incremental absorb reporting:** `Station::absorb` returns `Result<Absorbed, Refusal>` with
  `arrived`, `retired`, `mailboxes`, `topics`, and `readers`, and refuses rolled-back self-IDs with
  `Refusal::Unminted` before any other refusal.
- **Queries & names:** `MessageId::station` returns `NonZeroU32`. `Board::query` takes `Query` by
  value and returns a lazy iterator; `Board::page` paginates (`Query::limit` removed). `Query`
  borrows names and takes timestamps directly. `Query::labelled`/`unlabelled` are `labeled`/`unlabeled`;
  `Board::unread` is `unread_count`.
- **Beacons & read marks:** `Beacon` uses bounded rows plus a 128-bit whole-board digest so it
  always fits one frame (`Beacon::seen`, `Beacon::default`, `DecodeError::Context`, and
  `DecodeError::ContextExceptions` are gone; use `Board::is_behind`). Read marks cover only their
  mailbox.
- **Streaming `Glance` & zero-alloc preflight:** `Glance<'a>` borrows snapshot and journal bytes
  without copying bodies, layers journal deltas in a two-layer overlay, and intersects unread
  messages via a lockstep read-run cursor. `Frame::decode`, `Journal::read`, `Board::restore`, and
  `Station::recover` preflight ceilings with zero heap allocation before decoding.
- `==` on two stations compares unsaved state and snapshot-due state; compare `board()` to ignore
  persistence state.

### Added

- `BoardId` and O(1) zero-allocation `Frame::board_id(bytes)`.
- `Station::batch` / `Batch::commit` for atomic multi-write transactions.
- `Station::supersede` / `Batch::supersede` for atomic replace-in-place without temporary mailbox
  headroom.
- `Station::sweep` / `Batch::sweep` with `&Board` predicates, plus `Board::mailbox_len`,
  `Board::topic_len`, `Board::has_read`, and `Board::reply_to`.
- `Board::reseed(next_board_id, station, &limits)` for explicit zero-residue epoch rollover onto a
  fresh `BoardId` (`Refusal::SameBoard` if reused).
- `Station::beacon(&mut self)` (O(1) cached quiet beacon) and `Saved::owed_authored(&peer)`
  (order-independent direct-origin sync).
- `Glance::with_journal`, `Glance::unread_newest`, `Glance::unread_counts`,
  `Glance::unread_in_topic`, `Glance::unread_newest_in_topic`, `Glance::unread_in_thread`,
  `Glance::unread_newest_in_thread`, and bounded min-heap `Glance::topic_tail`.
- `Delta::frames_from` for bounded multi-round repairs, and zero-copy authorization preflight
  iterators (`Delta::messages`, `Delta::labels`, `Delta::read_marks`, `Delta::withheld_dots`,
  `Delta::retired_runs`).
- `Draft::new`, `Draft::with_kind`, `Draft::with_reply`, `Message::in_reply_to`, `Entry::answer`,
  `DecodeError::is_damage`, `RestoreError::is_damage`, `AsRef<str>`/`TryFrom<&str>` on names,
  `FromStr` on `ThreadId`, `Copy` on `Sent`, and `Hash` on `Limit`.
- Documentation: `docs/migration-0.2-to-0.3.adoc`, `docs/composition-with-plethos-and-wolves.adoc`,
  and `docs/editor-integration.adoc`.

## 0.1.0 (2026-12-23)

First release.
