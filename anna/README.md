# anna

Which messages could still start with these bytes? `anna` is the sans-I/O
framing, prefix-recognition, and crash-recovery library in the
[LUPUM](https://lupum.io) stack. It recognizes strict prefixes of binary
records and compact JSON, splits byte streams under explicit ceilings, and
classifies what a crash left at the end of an append-only log.

`anna` is `#![no_std]` with `alloc`, carries zero runtime dependencies, and
forbids `unsafe` code. Callers supply all I/O, locking, and repair actions.
Prefix recognition and format classification perform no heap allocation.
Requires Rust 1.98 or later.

## Install

```toml
[dependencies]
anna = "0.2"
```

There are no Cargo features. `alloc` is always linked, including with
`default-features = false`, while live prefix recognition and format
classification remain allocation-free.

## Modules

- **`lines`** splits a byte stream into lines, holding at most one line up to
  a caller-chosen ceiling. Call `next_line` to borrow an in-buffer line or
  `take_line` to take ownership of a split line without a second copy.
- **`log`** numbers newline-delimited records and distinguishes clean, torn,
  and unended log tails. Always verify an unended record before appending its
  missing newline.
- **`json`** tests whether a byte slice is a strict prefix of a compact JSON
  object.
- **`shape`** validates compact JSON prefixes against a known writer's field
  names, field order, digest syntax, enum values, and length bounds.
- **`sse`** incrementally decodes WHATWG Server-Sent Events under strict line
  and event size ceilings.
- **`content_length`** incrementally reads `Content-Length` frames (for LSP
  and HTTP-framed RPC) under strict header and body ceilings.
- **`binshape`** describes prefix-free binary records using constants, integer
  ranges, masks, tags, bounded strings, and coupled lengths. For any byte slice
  `p`, `is_cut_short(p)` holds if and only if a nonempty suffix can complete
  the record.
- **`discriminate`** reports which candidate binary or compact JSON formats
  can still match an observed prefix, including complete values.
- **`binlog`** reads length-prefixed binary logs, borrowing complete frames
  whenever they lie inside one input chunk. Use `finish_shape` for a
  declarative tail check, `finish` for a predicate, or `try_finish` to surface
  a caller's typed error.

## Stream Guarantees

Given the same verification decisions, rechunking the input stream preserves
every delivered record, byte offset, pending tail, and terminal error. A line
exceeding its ceiling stops `log::Reader` permanently; on `lines::Lines`, call
`drain_overlong` to discard through the next newline before resuming.

## Taking Ownership of a Line

`Lines::new(5)` allows five bytes before the newline. `take_line` hands over
the internal buffer of a split line without copying it again. When a complete
line already sits in the incoming slice, `take_line` copies the bytes while
`next_line` borrows them in place.

```rust
use anna::lines::{LineTooLong, Lines};

fn main() -> Result<(), LineTooLong> {
    let mut lines = Lines::new(5);
    let mut first = &b"hel"[..];
    assert_eq!(lines.take_line(&mut first)?, None);

    let mut rest = &b"lo\nworld\n"[..];
    let greeting = lines.take_line(&mut rest)?.expect("first newline");
    let next = lines.next_line(&mut rest)?.expect("second newline");
    assert_eq!(greeting, b"hello");
    assert_eq!(next, b"world");
    Ok(())
}
```

When a wire ceiling `n <= isize::MAX` counts the trailing newline, pass
`Lines::new(n)` so an unterminated `n`-byte prefix stays pending, then reject
any returned line of length `n` as overlong (the reader has already consumed
its newline).

## Recovering a Newline Log

Supply a tail predicate that accepts only strict prefixes of valid records.
The record format must be prefix-free: a complete JSON object cannot begin a
longer JSON object, whereas `4` could be a finished number or the start of
`42`.

Before truncating or completing a log, verify every complete record and confirm
that the file fits in `u64` bytes. Hold an exclusive lock from the first read
through repair. The writer must append each record and its newline in one write
and sync before acknowledgement, on storage that preserves synced data and
retains only a prefix of an interrupted append.

```rust
use anna::json::cut_short;
use anna::log::{End, Reader, RecordTooLong};

fn main() -> Result<(), RecordTooLong> {
    // Lock the file before reading it, and keep the lock until it is repaired.
    // The writer died partway through its second record.
    let bytes = b"{\"id\":1,\"note\":\"kept\"}\n{\"id\":2,\"no";

    let mut log = Reader::new(64 * 1024);
    let mut input = &bytes[..];
    while let Some(record) = log.next_record(&mut input)? {
        assert_eq!(record.number, 1);
        assert_eq!(record.bytes, br#"{"id":1,"note":"kept"}"#);
    }
    match log.finish(|tail| cut_short(b"{\"id\":", tail))? {
        End::Clean => println!("nothing to repair"),
        End::Torn { keep } => println!("shorten the file to {keep} bytes"),
        End::Unended(record) => println!("verify record {}, then end it", record.number),
    }
    Ok(())
}
```

Storage that loses the tail of an already-synced record can produce the same
bytes as an interrupted append. To catch silent truncation, store the
acknowledged byte length or a digest independently.

## Recovering a Binary Log Across Versions

In this example, the first frame is cut inside a name. Both versions start with
a little-endian payload length, and version 2 adds two flag bytes, so its
shortest payload needs four bytes. A declared length of three leaves only
version 1 possible.

```rust
use anna::binlog::{End, FrameTooLong, Layout, Reader};
use anna::binshape::{BinShape, Content, Word};
use anna::discriminate::{Format, Verdict, classify};

const NAME: BinShape = BinShape::slice(Word::U8, Content::Utf8, 1, 64);
const V1: BinShape = BinShape::frame(Word::Le32, &NAME);
const V2_BODY: BinShape = BinShape::record(&[BinShape::flags(Word::Le16, 1), NAME]);
const V2: BinShape = BinShape::frame(Word::Le32, &V2_BODY);

fn main() -> Result<(), FrameTooLong> {
    let mut tail = &b"\x03\0\0\0\x02a"[..];
    assert!(V1.is_cut_short(tail));
    let verdict = classify(Format::Binary(&V1), Format::Binary(&V2), tail);
    assert_eq!(verdict, Verdict::OnlyFirst);
    let schema = match verdict {
        Verdict::OnlyFirst => &V1,
        Verdict::OnlySecond => &V2,
        Verdict::Ambiguous | Verdict::Neither => return Ok(()),
    };

    let mut log = Reader::new(Layout::u32_le(V2_BODY.longest(), 0));
    let frame = log.next_frame(&mut tail, |f| schema.is_whole(f.bytes()))?;
    assert!(frame.is_none());
    assert_eq!(log.finish_shape(schema)?, End::Torn { keep: 0 });
    Ok(())
}
```

Classify one frame or prefix at a time. `survivors` returns every matching
index across an arbitrary list of binary and compact JSON formats. Verify
complete frames (including any checksums) before trusting a torn tail; the same
durability and locking assumptions apply as for newline logs.

At schema design time, `separate_at_first_byte` certifies in a `const` context
that two formats share only the empty prefix, while `horizon` computes the
longest shared prefix (including whole values) and may allocate. If symbolic
search hits `WorkLimit`, retry with `horizon_with_budget`. Live classification
requires no search budget.

## Preserving a Typed Tail Error

Here every header starts with `R`, a version byte, and a four-byte
little-endian payload length. A reader encountering an unknown version reports
it immediately, even when the header itself is truncated.

```rust
use anna::binlog::{Endian, FinishError, FrameTooLong, Layout, LengthWidth, Reader};

#[derive(Debug, PartialEq)]
struct UnsupportedVersion(u8);

fn check_tail(bytes: &[u8]) -> Result<bool, UnsupportedVersion> {
    match bytes {
        [b'R'] | [b'R', 1, ..] => Ok(true),
        [b'R', version, ..] => Err(UnsupportedVersion(*version)),
        _ => Ok(false),
    }
}

fn main() -> Result<(), FrameTooLong> {
    let layout = Layout::custom(6, 2, LengthWidth::U32, Endian::Little, 0, 1024);
    let mut log = Reader::new(layout);
    let mut input = &b"R\x02"[..];
    let frame = log.next_frame(&mut input, |f| f.header().starts_with(b"R\x01"))?;
    assert!(frame.is_none());
    assert_eq!(
        log.try_finish(check_tail),
        Err(FinishError::Tail(UnsupportedVersion(2)))
    );
    Ok(())
}
```

`try_finish` invokes the checker only when a pending frame's declared length
can still fit the configured ceiling: `Ok(true)` maps to `End::Torn`,
`Ok(false)` to `End::Corrupt`, and `Err(e)` to `Err(FinishError::Tail(e))`. If
a complete header declares an oversized payload, `next_frame` rejects it before
verification and `try_finish` returns `FinishError::TooLong` without calling
the checker.

## Verification and Ecosystem

The framing rules for `lines`, `log`, and `binlog` are proved for their
extracted decision functions in Lean 4 under
[`proofs/MinervaExtract/Anna`](https://github.com/LupumLabs/lupum/tree/main/proofs/MinervaExtract/Anna).
Storage durability, file locking, buffer allocation, and caller-supplied
checksum verification remain outside those proofs. Downstream crates that want
checked integer arithmetic in release builds matching the extracted models
should set `[profile.release] overflow-checks = true` in their workspace root.

- API documentation: [docs.rs/anna](https://docs.rs/anna)
- Source repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
