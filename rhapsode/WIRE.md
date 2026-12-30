# Rhapsode Wire Format

Until 1.0 there is one format, and its version byte stays `0x01`. The package version tells of a change: only a new minor version, such as 0.4 after 0.3, may bring one. Replicas that exchange frames must run the same minor version. No decoder can check that, since the byte is the same.

All integers are big-endian and of fixed width. Each state has a single canonical encoding; non-canonical spellings are refused. `tests/fixtures/frames.json` in the repository holds golden vectors that every language binding reproduces.

## Envelope

| Offset | Bytes | Field |
| --- | --- | --- |
| 0 | 4 | Magic, ASCII `RHAP` |
| 4 | 1 | Version `0x01` |
| 5 | 1 | Family |
| 6 | 1 | Kind |
| 7 | 16 or 40 | Scope. A text: `DocumentId` as `u128`. Any other family: object `u128`, domain `u128`, generation `u64` |
| then | n | Body |
| end | 4 | CRC-32/ISO-HDLC over all preceding bytes, as `u32` |

| Family | Code | | Kind | Code |
| --- | --- | --- | --- | --- |
| Register | 1 | | Change | 1 |
| Set | 2 | | Claim | 2 |
| Map | 3 | | Snapshot | 3 |
| Text | 4 | | Abridged claim (records only) | 4 |
| Records | 5 | | Checkpoint (text only, never sent) | 5 |

There is no field for the total length. The transport delimits frames, and a body must end exactly where the checksum begins.

### Order of checks

A decoder checks a frame in this order and reports the first failure.

| Step | Check | Refusal |
| --- | --- | --- |
| 1 | The magic is present, and the length is at most the greatest that the decoder reads: for a text, `max_claim_bytes` of `TextLimits::MAX` if it decodes claims and else `max_bytes`; for a register, set or map, `FrameLimits::max_bytes`; for records, the cap of `Frames::records` | `InvalidFormat` |
| 2 | If the version is known, and the family is the decoder's and has the kind, the length is within the bound of that kind. For the expected kind of a text, it is also within what `TextLimits` admit | `InvalidFormat`, `LimitExceeded` |
| 3 | The checksum | `ChecksumMismatch` |
| 4 | The version, the family, and the kind within its family | `UnknownVersion`, `UnknownFamily`, `UnknownKind` |
| 5 | The decoder is for this family and kind | `Unexpected` |
| 6 | The body | `InvalidFormat`, or a `TextError` |

Damage is therefore never reported as another version, family or kind. Nothing is allocated before step 6.

### Routing

`peek`, in every language, reads the family, kind and scope of a frame and verifies nothing, so a host can find the replica that the frame is for and decode it under the limits of that one. The scope of a text is its `DocumentId` alone, and `peek` reports domain 0 and generation 0 beside it. Those name no domain, so route by the family first.

The decoder of a change also reads a snapshot, in the order above. That the snapshot of a text is complete is checked by its own decoder only. Received as a change, one that is not is judged like any other: it is refused if it builds on history that the replica lacks or contradicts what it holds, and else applied. A snapshot of records, or of a register, set or map, withholds no record. Both decoders refuse one that does as `InvalidFormat`, even if the replica holds that record.

## Text frames

Every declared size is validated against what remains of `TextLimits` before allocating.

Cap transport reads at `TextLimits::max_bytes`. That is 4,200,035 bytes with the default limits and 42,000,035 with the greatest, and no kind of frame is longer.

### Snapshot (family 4, kind 3)

A frame of `n` retained elements takes at most 35 + 42n bytes.

The body is that of a change, below, with every edit since the empty text. Removed elements travel as inserted runs without text, so there are no removed runs and their count is 0. An empty replica would receive the same body as a change, and what it would refuse is no snapshot:

| Rule | Refusal |
| --- | --- |
| The runs are arranged as in any change | `InvalidFormat` |
| The counters of each station start at 1 | `HistoryGap` |
| Every anchor is in the frame | `Unplaced` |
| Ticks start at 1 and leave no gap, only tick 1 anchors at the origin, and an anchor's tick is below its dependent's | `InvalidRank` |

### Change (family 4, kind 1)

A frame that names `n` elements takes at most 35 + 42n bytes.

| Body | Encoding |
| --- | --- |
| Inserted runs | `u32` count and rows in increasing order of tick, then station |
| Removed runs | `u32` count and rows in increasing dot order |

#### Inserted run layout

| Field | Encoding |
| --- | --- |
| First dot | `u32` station, nonzero `u64` counter |
| First tick | nonzero `u64` |
| Anchor | `u8` `0` (origin), `1` (after) + dot, or `2` (before) + dot |
| Content | `u8` `1`, `u32` byte length, UTF-8 bytes; or `u8` `0` and `u32` length if already removed |

Later characters in a run follow their predecessor and take the next consecutive counter and consecutive Lamport tick (`first_tick + offset`). Across successive inserted runs from the same station, counters are consecutive and ticks strictly increase. A tick is at least the dot's counter and strictly above the anchor's tick; only tick `1` anchors at the origin. A removed run is `(u32 station, nonzero u64 first_counter, nonzero u32 length)` naming only characters inserted outside the frame. Runs are maximal.

Elements anchored at the origin or after the same element read in decreasing `(tick, station)` order; elements anchored before the same element precede it in increasing order, carrying their subtrees along. Removed elements retain their order tombstones and emit no visible characters.

### Claim (family 4, kind 2)

A frame about `n` retained elements takes at most 35 + 28n bytes. That is `TextLimits::max_claim_bytes`, at most 28,000,035.

| Body | Encoding |
| --- | --- |
| Held prefixes | `u32` count and rows in increasing station order |
| Each row | `u32` station, nonzero `u64` last counter |
| Removed runs | Same layout as `Change`, restricted to held prefixes |

### Checkpoint (family 4, kind 5)

A checkpoint is the file of one durable writer. It is never sent. A decoder of any other frame refuses one that is whole, without records behind it and within that decoder's size limit, as `Unexpected`. It must be opened by the minor version that wrote it, which no decoder can check, so its body is not specified here.

Records of later edits may follow it in the same file, and only its own version says where it ends. So the order of checks differs in one step: another version byte is `UnknownVersion` before any checksum. Damage in the version byte looks the same. Any other damage behind the magic is `ChecksumMismatch`, with one exception: if it turns the kind into that of a text frame, and the file is longer than any such frame, step 2 already refuses it as `InvalidFormat`. Whatever is refused, the file stays as it is.

## Domain frames

A causal domain holds records under dots. Registers, sets and maps are views over one, so they share the bodies below with the records of an application. The types of `collections` write and read their own frames, and `domain::Frames` those of family 5.

| Family | Each live record |
| --- | --- |
| Register (1) | One value. Several are concurrent versions |
| Set (2) | One addition of a key. Several can be of the same key |
| Map (3) | One value of a key: the `u32` byte length of the key, the key, then the value |
| Records (5) | Whatever the application spells |

Keys and values may be empty. `max_item_bytes`, below, holds the length, key and value of a map together.

A decoder returns the scope of a frame with its content and refuses none. The receiver compares it with its own before it uses the rest.

### Frame limits

With `S`, `R`, `L` and `I` for the `max_stations`, `max_runs`, `max_live` and `max_item_bytes` of `FrameLimits`, a frame of a register, set or map has at most this many bytes, runs, and rows, and its runs name at most `S` stations:

| Frame | Bytes | With the default `FrameLimits` | Runs | Rows |
| --- | --- | --- | --- | --- |
| Change, snapshot | 59 + 20(2`R` + `L`) + `L` · max(21, 17 + `I`) | 70,336,571 | 2`R` + `L` | `L`, each item of at most `I` bytes |
| Claim | 59 + 20(`R` + `S`) | 1,392,699 | `R` | `S` |

`S` counts the stations and `R` the runs of the history that a replica holds. A change tells what one history has and another lacks, which has at most as many runs as the two together. Live dots that the receiver has seen may be left out or told alone, and each can split a run in two, so a change can have `L` more. The limits of the receiver do not matter here. They judge the state that a change would leave.

An encoder holds to the same limits. No limit of a replica is on the length of an item, so an edit can leave one that no frame carries. Encode the change of a prepared edit before committing it.

Records frames have only the byte cap given to `Frames::records`. Every count must fit the bytes that follow it, in any family.

### Change (kind 1)

| Body | Encoding |
| --- | --- |
| Runs | `u32` count and rows in increasing dot order |
| Each run | `u32` station, nonzero `u64` first counter, `u64` last counter |
| Live dots | `u32` count and rows in strictly increasing dot order |
| Each live dot | `u32` station, nonzero `u64` counter, then `u8` `1` and an item, or `u8` `0` and the `u64` fingerprint of a record that the claimant has seen |
| Item | `u32` byte length and the encoding of the record |

Runs are maximal: none overlaps the one before it or follows on it. Every live dot lies in a run, and every other dot of the runs is retired.

A record has one encoding, given by `domain::Canonical`. A decoder encodes what it has read again and refuses other bytes, and then a record whose fingerprint is not `Fingerprint::of` its encoding.

### Snapshot (kind 3)

A change with every record that is live, and no fingerprint in place of one.

### Claim (kind 2)

| Body | Encoding |
| --- | --- |
| Runs seen | As in a change |
| Digests | `u32` count and rows in strictly increasing station order |
| Each digest | `u32` station, `u64` number of live dots, `u64` sum |

A station without live dots has no digest. No digest counts more live dots than the runs have of its station.

### Abridged claim (family 5, kind 4)

The `u64` fingerprint of the exact claim that it cuts short (`domain::Holdings::fingerprint`), then the body of a claim. Every run starts at counter 1, so no station has two. A claim to `S` stations takes at most 67 + 40`S` bytes.

## Memory and Trust

The CRC-32 detects accidental corruption only. Applications must authenticate peers and verify that incoming frames belong to the expected generation. `TextLimits` bounds the retained elements of a text rather than enforcing a direct memory budget: because compressed runs can expand into many elements from few bytes, choose a cap via `TextLimits::with_max_retained` appropriate to available memory rather than relying on transport byte caps alone (in the costliest sparse-removal frames measured, receivers spent roughly 1.3 KB per element).

That advice is for texts. A replica of a register, set or map has `CollectionLimits`, which count what it holds, and its frames have `FrameLimits`, which every replica of the object shares. Keep the former at or below the latter, as the defaults are, or a state can outgrow every frame. A host of a domain sets `DomainLimits` and the length of a records frame, and neither follows from the other.
