# Rhapsode for Ruby

Replicated Unicode text, registers, sets and maps for the
[LUPUM](https://github.com/LupumLabs/lupum) ecosystem across Ruby, Rust,
Python, Node.js and WebAssembly. This gem is the Rust crate
[`rhapsode`](https://crates.io/crates/rhapsode) (built on `rhapsody` and
`minerva`) with a Ruby API.

Edit replicas independently, offline or across processes, and exchange immutable
`RHAP` byte frames in any order. Replicas that hold the same history hold the
same state, and one round trip fetches whatever was lost, if the limits admit
it. The Rust, [Python](https://pypi.org/project/rhapsode/),
and [Node.js / WebAssembly](https://www.npmjs.com/package/rhapsode)
(`rhapsode` and `rhapsode/wasm`) packages exchange the same frames. Transport, authentication
and storage stay with the application.

## Install

```sh
gem install rhapsode
```

This compiles the extension. It needs CRuby 4.0 or newer, Rust 1.98 or newer, a C
toolchain with libclang, and access to crates.io.

## Quick Start

Every type that lives in memory works the same way. An edit returns a change to
send. A `claim` says what a replica holds, and `changes_since(claim)` answers with
the rest. A `snapshot` is the whole state. An edit of `DurableText` returns a
receipt instead, and its peers get the change by their claims.

```ruby
require "rhapsode"

ada = Rhapsode::Text.new(42, exclusive_station: 1)
ada.insert(0, "café")
bea = Rhapsode::Text.restore(ada.snapshot, exclusive_station: 2)
change = ada.insert(ada.length, "!")
ada.receive(bea.insert(bea.length, " ☕"))
bea.receive(change)
raise unless ada.text == bea.text

ada.delete(0, 1) # never delivered
bea.receive(ada.changes_since(bea.claim))
raise unless ada.text == bea.text
```

## Text

Edits return change bytes for peers. `receive(frame)` accepts changes and
snapshots and ignores duplicates. `Premature` means a change
arrived before the history it builds on. Send `claim` to a peer and receive its
`changes_since(claim)` instead of buffering. Send claims periodically to repair
lost changes.

Offsets and `length` count Unicode scalars, as `String#length` does. They are
never negative. `delete(start, stop)` and `replace(start, stop, text)` use
half-open ranges. Text comes out as UTF-8, keeping NUL and normalization. Text
in another encoding is transcoded, and invalid bytes raise `EncodingError`. One
edit takes at most 1,000,000 characters from a String of at most 9,000,000 bytes.

## Registers, Sets and Maps

```ruby
a = Rhapsode::MultiValueRegister.new(43, exclusive_station: 1)
b = Rhapsode::MultiValueRegister.new(43, exclusive_station: 2)
x, y = a.assign("draft"), b.assign("review")
a.receive(y.change)
b.receive(x.change)
raise unless a.read.kind == :concurrent
raise unless a.versions.map(&:value) == %w[draft review]
b.receive(a.assign("ready").change)
raise unless b.read.value == "ready"

tags = Rhapsode::ObservedSet.new(44, exclusive_station: 1)
tags.insert("reviewed")
peer = Rhapsode::ObservedSet.restore(tags.snapshot, exclusive_station: 2)
tags.remove("reviewed")
peer.insert("reviewed")
tags.receive(peer.changes_since(tags.claim))
raise unless tags.include?("reviewed")

page = Rhapsode::ObservedMap.new(46, exclusive_station: 1)
page.put("title", "Draft")
copy = Rhapsode::ObservedMap.restore(page.snapshot, exclusive_station: 2)
page.receive(copy.put("title", "Final").change)
raise unless page.get("title").value == "Final"
```

- A register, set or map is a replica of one object, named by a
  `Rhapsode::Scope.new(object:, domain:, generation:)` of unsigned 128, 128 and
  64 bits. An Integer is the object of that number in domain 0 and generation 0.
- Keys and values are Strings of at most 4,096 bytes, and a key of a map and its
  value have at most 4,092 together. Their encoding is ignored, and they come back
  frozen and binary, so call `dup.force_encoding` before comparing text beyond
  ASCII.
- `read` of a register, and `get(key)` of a map, have the kind `:empty`, `:one`
  or `:concurrent` and a version count. Only `:one` supplies an element and
  value. `versions` and `versions(key)` list all of them. `inspect` of a record
  shows how many bytes there are, not the bytes.
- An assign or clear replaces every version that it has observed. A set or map
  does so for one key: an `insert`, `put` or `remove` ends the additions or
  versions observed, and one made apart survives it. `size` counts keys, `keys`
  orders them by their bytes, and `additions(key)` of a set returns surviving
  identities. Both are `Enumerable`: a set yields its keys, and a map each key with
  what `get` reads for it, as they were when `each` began. An enumerator begins
  with its first item. A map has no `[]`, because a put returns the change to send
  and a get can be concurrent.
- `apply_batch` takes an Array of `[:assign, "v"]` and `[:clear]` for a register,
  `[:insert, "k"]` and `[:remove, "k"]` for a set, or `[:put, "k", "v"]` and
  `[:remove, "k"]` for a map. It makes all of the edits or none. Only the state
  that they leave must fit the limits.
- An edit returns its `change` bytes and `events`, one identity for each event
  in order. To replace what a key had before the batch takes two, one for its end
  and then one for what is added. What the batch itself added ends without an
  event. An edit that changes nothing for others, such as the removal of an absent
  key, takes none. A refused edit consumes no events. A batch has no ceiling of its
  own, and its items are copied before it is judged, so cap what you take from
  others.
- `Rhapsode.peek(frame)` returns a `Header` with the `family` of a frame,
  `:register`, `:set`, `:map`, `:text` or `:records`, its `kind` and its `scope`,
  so that one transport can serve many replicas. It verifies nothing. A text has
  no domain or generation, so its scope has 0 for both. Route by `family` first.
- `receive` returns whether the replica changed. A change tells what its own edit
  ended, not what earlier ones did. So a set or map that lost one can show an
  older value, or a key after its removal, until a claim is answered. A
  register's change carries the state that it leaves, so it makes up for the
  writer's lost ones. To clear an empty register is no edit, and its empty change
  makes up for nothing. Exchange claims, not changes alone.
- `changes_since(claim)` returns a change with all that the claimant lacks. It
  suits that replica alone. Send a `snapshot` to any other.

## Durable Text on Unix (`DurableText`)

```ruby
require "rhapsode"
require "tmpdir"

manifest = Rhapsode::Manifest.new(document: 45, quotas: { 1 => 100, 2 => 100 },
                                  operation_limit: 1_000, max_retained: 200)
station = { exclusive_station: 1, max_checkpoint_bytes: 1 << 20 }
Dir.mktmpdir do |directory|
  view = saved = nil
  Rhapsode::DurableText.create(directory, manifest, **station) do |writer|
    view = writer.view_version
    saved = writer.insert(1, view, 0, "café")
  end
  Rhapsode::DurableText.open(directory, manifest, **station) do |writer|
    raise unless writer.receipt(1, view, 0, 0, "café") == saved
  end
end
```

- An edit is synced to disk before it is visible. Give each station its own
  private directory on storage with advisory locks, durable `fsync` (a synced
  append keeps its full length, and an interrupted one the bytes before it) and
  crash-atomic rename, and never roll it back. Sync the parent of a new
  directory first, or a crash can lose it. Keep the directory at its resolved
  path while a handle is open. `checkpoint`, `.checkpoint.tmp` and `.lock` are
  reserved there.
- Call `create` once, then `open` with an equal `Manifest`, which all stations
  share. It names the document, how many characters each station may insert, and
  an optional `base:` snapshot that all start from. The base and all quotas must
  fit in `max_retained`.
- A commit extends the checkpoint or replaces it whole, and holds the GVL, so slow
  storage stalls all threads.
  `max_checkpoint_bytes` caps the checkpoint (at most 256 MiB). A commit over it
  raises `OutcomeUnknown` on every attempt, until you `open` with a higher cap.
- Number operations from 1 without gaps, up to `operation_limit` (at most
  1,000,000). `next_operation` is the next number, or nil after the last. Keep the
  `ViewVersion`, range and exact text until the edit is confirmed. An exact retry
  returns the same `Receipt`. A different edit under its number raises
  `OperationReused`.
- After `Stale` or `OutcomeUnknown`, call `reload` before `next_operation` or
  `receipt`. If the receipt is nil, the edit was not made. Choose its offsets again
  if the view changed. A `receive` has no receipt, so reload and receive the same
  frame again.
- `LoadFailed` from `reload` or `open` may pass, so retry it a few times. It lasts
  while storage is unavailable, or while the checkpoint, which another handle can
  grow, is over `max_checkpoint_bytes`. Then `open` with a higher cap.
- After an uncertain `create`, call `open`, and repeat `create` only if a fresh
  directory reports `MissingCheckpoint`.
- On `ChecksumMismatch` after a power loss, restore the latest bytes or retire
  the station.
- The checkpoint keeps the exact text of every edit made here for retries, even
  after that text is deleted.
- Handles on one directory, including copies made by `fork`, never issue the same
  identity. One commit wins and the other handles are stale. A block closes its
  writer. Otherwise call `close`, which can be repeated.
- `snapshot`, `claim`, `changes_since` and `receive` exchange the frames of
  `Text`. `receive` commits too, and returns whether anything was new.

## Limits

What the gem does not do, and what it needs from you:

- One writer for each station. Use a unique unsigned 128-bit document or object ID
  for each history, and give each active writer an exclusive unsigned 32-bit
  station across processes. A snapshot carries no authority to write. Restore it
  under a fresh station or from that station's latest durable state, and persist
  before publishing if that station must survive a restart.
- Authenticated peers. Checksums detect accidental damage only. Accept histories
  and claims only from peers that you trust to tell the truth.
- The same minor version and limits everywhere. Replicas that exchange frames, and
  a process that opens a checkpoint, must run the minor version that wrote them.
  Nothing checks this for you.
- Removed text still counts. `max_retained` is 100,000 characters by default and
  at most `Rhapsode::Text::MAX_RETAINED`, 1,000,000, removed ones included.
  Deletion never refunds any. A merged history can exceed the limit even when each
  snapshot fits. All replicas of a document need the same limit. Bound transport
  reads to `42 * max_retained + 35` bytes, 4,200,035 by default.
- Pass `limits: Rhapsode::CollectionLimits.new(...)` at construction or restore. Adjust
  ceilings with `set_limits`.

  | Ceiling | Bounds | Default | Maximum |
  | --- | --- | --- | --- |
  | `max_live` | versions or additions of all keys | 16,384 | 16,384 |
  | `max_stations` | stations with a known event | 1,024 | 4,096 |
  | `max_runs` | unbroken runs of known events | 65,536 | 65,536 |
  | `max_keys` | present keys, of which a register has none | 16,384 | 16,384 |
  | `max_versions` | versions or additions of one key | 1,024 | 16,384 |

  Give all replicas of an object the same ceilings. Frames have at most
  70,336,571 bytes. Peak memory can exceed these limits.
- `DurableText` needs Unix and is undefined elsewhere. It has been tested against
  failed and interrupted writes, not against a real power cut.
- The gem has been tested only with Ruby 4.0.10 on arm64 macOS.

## Errors

Rescue `Rhapsode::Error` and inspect `code`, a String that all packages share.
The other readers are nil unless they describe that refusal.

| Codes | Readers |
| --- | --- |
| `InvalidRange` | `start`, `end`, `length` |
| `Premature` | `station`, `counter` |
| `WriterBehind` | `station`, `held`, `incoming` |
| `HistoryGap`, `CounterExhausted` | `station` |
| `LimitExceeded` | `limit`, `required` (or more), and but for a text `resource`: `:live`, `:stations`, `:runs`, `:keys` or `:versions` |
| `ScopeMismatch` of a register, set or map | `expected`, `received` |
| `Conflict` of a register, set or map | `element` |

`WriterBehind` requires recovery. After `ChangeUnavailable` the edit stands. Do
not repeat it. Peers can still fetch it with a claim. After `DeltaUnavailable`
from `receive_delta` (including on `DurableText`), the merge or commit already
stands; replaying the same frame returns an empty delta, so callers maintaining
an external mirror must rebuild it from the replica's current state. After
`OutcomeUnknown` the commit may already be in place (and on
`DurableText#receive_delta`, if the commit succeeded, replaying the frame after
`reload` returns an empty delta, so external mirrors must also be rebuilt after
recovery). Any other refused call leaves its writer unchanged, except that
`WriterBehind`, `Stale`, `OutcomeUnknown` and a failed `reload` disable a
`DurableText` on purpose until `reload` succeeds.

`compact_snapshot(next_document, seed_station:, max_retained: nil)` builds a
zero-tombstone snapshot for a fresh generation ID. Before calling
`compact_snapshot` for an authoritative rollover, complete any pending durable
recovery via `reload`, freeze writes on the old generation, drain every
participating writer's acknowledged frontier via `claim` / `changes_since`, and
fence or reconcile unreachable writers. Discard and rebuild any compacted
snapshot constructed before that barrier completes. Share the one post-barrier
compacted base across peers under a reserved non-writing `seed_station`
(enrolled at quota `0` in a durable `Manifest`), and invalidate or re-anchor
old generation anchors.

## Editor and Delta Helpers

`Text` and `DurableText` also provide:

- `slice(start, end)` to read a half-open Unicode scalar range as a UTF-8 String.
- `receive_delta(frame)` to merge a change or snapshot and return sequential
  `Rhapsode::TextDelete(start, end)` / `Rhapsode::TextInsert(offset, text)`
  records (ordered so applying each splice in sequence transforms the pre-merge
  visible text into the post-merge visible text).
- `anchor_at(offset, bias = :left)` and `resolve_anchor(anchor)` for 38-byte
  opaque document-scoped sticky anchors (`:left` / `:right` or `"left"` / `"right"`).
- Coordinate helpers: `utf16_length`, `utf8_length`, `line_count`,
  `scalar_to_utf16(offset)`, `utf16_to_scalar(offset)`, `scalar_to_utf8(offset)`,
  `utf8_to_scalar(offset)`, `offset_to_line_col(offset)` (returning
  `Rhapsode::LineCol(line, column)`), and `line_col_to_offset(line, column)`.

`ObservedSet#receive_delta(frame)` returns `Rhapsode::SetDelta(added, removed)`
and `ObservedMap#receive_delta(frame)` returns `Rhapsode::MapDelta(changes)`
whose entries are `Rhapsode::MapKeyDelta(key, change)` (`Rhapsode::Read`).

Arguments are never coerced: `to_int` and `to_str` are not called. Wrong types
raise `TypeError`, numbers out of range `RangeError`, and oversized Strings or
bad keywords `ArgumentError`. The directory of a `DurableText` is a String or
answers `to_path`.

## Ownership

- A writer cannot be duplicated: `dup`, `clone`, `Marshal`, `allocate` and
  subclassing raise `TypeError`. `fork` still copies one. If it is in memory
  only, just one of the two processes may go on editing.
- A frozen writer can be read but raises `FrozenError` when edited. A frozen
  `DurableText` also refuses `reload` and `changes_since`, which can disable it.
- Calls hold the GVL throughout, so threads may share a replica, and a long call
  delays them all.
- Use the gem from the main Ractor. Writers cannot be shared or moved. Frames
  and records are frozen and shareable.
- An edit takes effect before all of its result is built. An exception in
  between, as from `Timeout`, a signal or a failed allocation, loses the result
  but not the edit. Check the state before retrying. Peers can still fetch the
  edit with a claim.

## Build and Verify

From `rb` in the repository, with Rust 1.98.0:

```sh
rake test     # the working tree
rake package  # the gem, installed in an empty directory
```

`gem build rb/rhapsode.gemspec` from the repository root writes the source gem.
It includes the Rust core and no third-party code, so it carries only
the project's own licenses. A precompiled gem would also need notices for the
crates it links.

Licensed under MIT or Apache-2.0.
