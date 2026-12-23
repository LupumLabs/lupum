# Rhapsody Wire Format (v1)

Each frame encodes a single `change`, `claim`, or `snapshot` carrying one object's `Identity` and causal context. Register values and set keys are opaque byte strings (empty byte strings are allowed). The Rust encoders and decoders accept any `OwnedBytes` representation (`Vec<u8>`, `Box<[u8]>`, `Rc<[u8]>`, or `Arc<[u8]>` on targets with pointer-width atomics); all representations produce identical wire bytes.

## Layout

All integers are unsigned, fixed-width, and big-endian. Fields are concatenated with no padding and no trailing checksum:

| Field | Encoding |
| --- | --- |
| Magic | ASCII `RHAP` |
| Version | `u8` (`1`) |
| Family | `u8` (`1` = register, `2` = observed set) |
| Kind | `u8` (`1` = change, `2` = claim, `3` = snapshot) |
| Object | `u128` |
| Causal domain | `u128` |
| Generation | `u64` |
| Context | One canonical Minerva `DotSet` v1 frame |
| Store | Omitted for claims; otherwise encoded as below |

The causal context begins with version `1` (`u8`) and a station count (`u32`). Each station row holds a station ID (`u32`), a dense prefix floor (`u64`), an exception-run count (`u32`), and that many `(start, length)` pairs (both `u64`). The floor covers counters `1..=floor` inclusive, and runs encode maximal contiguous intervals of exceptions above the floor. Stations must be nonempty and strictly increasing by ID; runs must have positive length, fit within `u64`, and leave a gap of at least one missing counter after the floor or preceding run. The counts delimit the context.

A **dot** is a station (`u32`, where `0` is valid) followed by a nonzero counter (`u64`). An **item** is a byte length (`u32`) followed by that many raw bytes.

- **Register store:** starts with a binding count (`u32`), followed by `(dot, value item)` pairs in strictly increasing `(station, counter)` order. Equal values at distinct dots remain separate bindings.
- **Set store:** starts with a key count (`u32`), followed by entries of `(key item, positive addition count u32, explicit dots in strictly increasing order)`. Keys appear in strictly increasing lexicographic byte order, and no dot may appear under more than one key.

Every live dot in the store must appear in the causal context (the converse is not required). A `change` frame may represent either a delta or a full state. Register edits encode the full register state they leave behind; frames produced by the 0.1.0 Python and Node.js packages (which named only directly superseded versions) remain valid v1 frames. Decoders require an exact family and kind match and reject any trailing bytes. Any incompatible format change requires a new version byte.

## Limits and Trust

Configure `WireLimits` from local resource policy before decoding. Decoders bound total frame bytes, individual item bytes, station rows, expanded context exceptions across all runs, and live bindings across all keys. A dense causal prefix consumes a single station row even at `u64::MAX`. These ceilings bound structural representation rather than total peak memory. Encoding checks v1 field widths against the held record.

Decoding verifies framing, canonical order, and causal coverage only. Applications must still authenticate senders, verify truthful claims and histories, and validate decoded records against live state (passing decoded changes or snapshots converted via `From` to the owner's `receive`, and decoded claims to `changes_since`). Snapshot bytes carry no writer authority or freshness guarantee; recovery requires a valid durable snapshot and an exclusive writer assignment.
