# Rhapsode for Ruby

Replicated Unicode text, multi-value registers and observed sets backed by Rust.
Edit independently and exchange immutable bytes with other Ruby replicas or the
Python and Node.js packages. Applications choose transport, authentication and
storage.

`DurableText`, the crash-safe file store of the other packages, is not in this
gem yet. Persist `snapshot` yourself until it is.

## Install and edit

`gem install rhapsode` compiles the extension. It needs CRuby 4.0 or newer, Rust
1.98 or newer, a C toolchain with libclang, and access to crates.io. It has been
tested only with Ruby 4.0.10 on arm64 macOS.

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

Edits return change bytes for peers. `receive(frame)` accepts changes and
snapshots and ignores duplicates. `ERR_RHAPSODE_PREMATURE` means a change
arrived before the history it builds on. Send `claim` to a peer and receive its
`changes_since(claim)` instead of buffering. Send claims periodically to repair
lost changes.

Use a unique unsigned 128-bit document or object ID per history. Assign an
exclusive unsigned 32-bit station to each active writer across processes. A
snapshot carries no authority. Restore under a fresh station or from that
station's latest durable state. Persist before publishing if that station must
survive a restart. Authenticate peers and require truthful histories and sync
claims. Structural checks and checksums cannot establish either.

Offsets and `length` count Unicode scalars, as `String#length` does. They are
never negative. `delete(start, stop)` and `replace(start, stop, text)` use
half-open ranges. Text comes out as UTF-8, keeping NUL and normalization. Text
in another encoding is transcoded, and invalid bytes raise `EncodingError`. One
edit takes at most 1,000,000 characters from a String of at most 9,000,000 bytes.
The default and maximum `max_retained` is 1,000,000 positions including
tombstones. Deletion never refunds positions. A merged history can exceed the
limit even when each snapshot fits. Bound transport reads to 90,000,050 bytes,
or 28,000,036 for claims.

## Synchronize byte collections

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
tags.receive(peer.changes_since(tags.claim).change)
raise unless tags.include?("reviewed")
```

- The identity includes optional unsigned `domain:` (128 bits) and `generation:`
  (64 bits), both zero by default. Keys and values are Strings of at most 4,096
  bytes. Their encoding is ignored, and they come back frozen and binary, so
  call `dup.force_encoding` before comparing text beyond ASCII. A register read
  has kind `:empty`, `:one` or `:concurrent` and a version count. Only `:one`
  supplies an element and value. Assign and clear supersede all observed versions.
- Every insert adds a binding. Removal affects only observed additions. `size`
  counts distinct keys, `keys` orders them lexicographically and
  `additions(key)` returns surviving identities.
- Use `apply_batch([[:assign, "v"], [:clear]])` for registers or
  `apply_batch([[:insert, "k"], [:remove, "k"]])` for sets. The Array holds up to
  `max_operations:` (default and maximum 1,024). Each intermediate state must
  fit. Refused edits consume no events. Local receipts provide `change` bytes
  and `events` in edit order. `receive` reports `identity` and `changed?`.
- Pass `limits: Rhapsode::Limits.new(...)` at construction or restore. Adjust
  ceilings with `set_limits`. Defaults are 16,384 `live_bindings`, 1,024
  `context_stations` and 65,536 `context_exceptions`. Only the station ceiling
  can be raised, to 4,096. Frames are capped at 72 MiB. Peak memory can exceed
  these limits.
- `changes_since(claim, delta_dot_visits: 65_536, output: nil)` returns a
  `:delta` or `:full_state` response under the supplied output limits or the
  owner's limits. The visit cap is 1,048,576. Use zero to prefer full state if a
  sparse delta exceeds the peer's exception budget. A `:delta` is complete only
  for the replica that made the claim. A `:full_state` suits any replica.

## Errors

Rescue `Rhapsode::Error` and inspect `code`, a String that all packages share.
The other readers are nil unless they describe that refusal.

| Codes, after `ERR_RHAPSODE_` | Readers |
| --- | --- |
| `INVALID_RANGE` | `start`, `end`, `length` |
| `CAPACITY` | `limit`, `required` (or more) |
| `PREMATURE` | `station`, `counter` |
| `WRITER_AHEAD` | `station`, `held`, `incoming` |
| `HISTORY_GAP`, `COUNTER_EXHAUSTED` | `station` |
| `LIMIT_EXCEEDED` | `resource`, `limit`, `required` |
| `IDENTITY_MISMATCH` | `expected`, `received` |
| `BINDING_CONFLICT` of a register or set, `UNCOVERED_BINDING` | `element` |

`WRITER_AHEAD` requires recovery. After `CHANGE_UNAVAILABLE` the edit stands. Do
not repeat it. Peers can still fetch it with a claim.

Arguments are never coerced: `to_int` and `to_str` are not called. Wrong types
raise `TypeError`, numbers out of range `RangeError`, and oversized Strings or
bad keywords `ArgumentError`. A refused call changes nothing.

## Ownership

- A writer cannot be duplicated: `dup`, `clone`, `Marshal`, `allocate` and
  subclassing raise `TypeError`. `fork` still copies one, and only one of the two
  processes may go on editing.
- A frozen writer can be read but raises `FrozenError` when edited.
- Calls hold the GVL throughout, so threads may share a replica, and a long call
  delays them all.
- Use the gem from the main Ractor. Writers cannot be shared or moved. Frames
  and records are frozen and shareable.
- An edit or `receive` takes effect before its result is built. An exception in
  between, as from `Timeout`, a signal or a failed allocation, loses the result
  but not the edit. Check the state before retrying. Peers can still fetch the
  edit with a claim.

## Build and verify

From `rb` in the repository, with Rust 1.98.0:

```sh
rake test     # the working tree
rake package  # the gem, installed in an empty directory
```

`gem build rb/rhapsode.gemspec` from the repository root writes the source gem.
It includes the required Rust crates and no third-party code, so it carries only
the project's own licenses. A precompiled gem would also need notices for the
crates it links.

Licensed under MIT or Apache-2.0.
