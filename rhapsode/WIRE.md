# Rhapsode Text Wire Format (v1)

Text frames (`Snapshot`, `Change`, `Claim`) share a single canonical envelope:

- 8-byte tag: 7 ASCII bytes followed by version byte (`0x01`)
- `DocumentId` as big-endian `u128`
- frame body
- trailing `u32` CRC-32/ISO-HDLC over all preceding bytes

All integers are big-endian. Each state has a single canonical encoding; non-canonical spellings are refused. `tests/fixtures/text-v1.txt` in the repository holds golden vectors that every language binding reproduces.

`Update::from_bytes` accepts either a `Snapshot` or a `Change` frame and validates every declared size against remaining `Limits` before allocating.

## Snapshot (`RHAPSNP\x01`)

Cap transport reads at `Snapshot::MAX_BYTES` (90,000,050 bytes) or a smaller application limit.

| Field | Encoding |
| --- | --- |
| Tag | ASCII `RHAPSNP` followed by byte `0x01` |
| Document ID | `u128` |
| Sequence | `u32` byte length and canonical Minerva Rhapsody snapshot v1 bytes |
| Visible characters | `u32` count and rows in strictly increasing dot order |
| Each row | `u32` station, nonzero `u64` counter, `u32` Unicode scalar |
| Checksum | `u32` CRC-32/ISO-HDLC over all preceding bytes |

## Change (`RHAPCHG\x01`)

Cap transport reads at `Change::MAX_BYTES` (42,000,036 bytes) or a smaller application limit.

| Field | Encoding |
| --- | --- |
| Tag | ASCII `RHAPCHG` followed by byte `0x01` |
| Document ID | `u128` |
| Inserted runs | `u32` count and rows in increasing order of tick, then station |
| Removed runs | `u32` count and rows in increasing dot order |
| Checksum | `u32` CRC-32/ISO-HDLC over all preceding bytes |

### Inserted run layout

| Field | Encoding |
| --- | --- |
| First dot | `u32` station, nonzero `u64` counter |
| First tick | nonzero `u64` |
| Anchor | `u8` `0` (origin), `1` (after) + dot, or `2` (before) + dot |
| Content | `u8` `1`, `u32` byte length, UTF-8 bytes; or `u8` `0` and `u32` length if already removed |

Later characters in a run follow their predecessor and take the next consecutive counter and consecutive Lamport tick (`first_tick + offset`). Across successive inserted runs from the same station, counters are consecutive and ticks strictly increase. A tick is at least the dot's counter and strictly above the anchor's tick; only tick `1` anchors at the origin. A removed run is `(u32 station, nonzero u64 first_counter, nonzero u32 length)` naming only characters inserted outside the frame. Runs are maximal.

Elements anchored at the origin or after the same element read in decreasing `(tick, station)` order; elements anchored before the same element precede it in increasing order, carrying their subtrees along. Removed elements retain their order tombstones and emit no visible characters.

## Claim (`RHAPCLM\x01`)

Cap transport reads at `Claim::MAX_BYTES` (28,000,036 bytes) or a smaller application limit.

| Field | Encoding |
| --- | --- |
| Tag | ASCII `RHAPCLM` followed by byte `0x01` |
| Document ID | `u128` |
| Held prefixes | `u32` count and rows in increasing station order |
| Each row | `u32` station, nonzero `u64` last counter |
| Removed runs | Same layout as `Change`, restricted to held prefixes |
| Checksum | `u32` CRC-32/ISO-HDLC over all preceding bytes |

## Memory and Trust

The CRC-32 detects accidental corruption only. Applications must authenticate peers and verify that incoming frames belong to the expected generation. `Limits` bounds retained elements rather than enforcing a direct memory budget: because compressed runs can expand into many elements from few bytes, choose a cap via `Limits::at_most` appropriate to available memory rather than relying on transport byte caps alone (in the costliest sparse-removal frames measured, receivers spent roughly 1.3 KB per element).
