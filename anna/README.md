# anna

Whole messages out of a stream that may be cut anywhere.

`anna` reads newline-ended messages under a length ceiling and says what a crash left at the end of
an append-only log. It is `#![no_std]` with `alloc`, has no dependencies, forbids `unsafe` code, and
performs no I/O: the caller reads bytes, hands them over in whatever pieces they arrive, and carries
out any repair itself.

```toml
[dependencies]
anna = "0.1"
```

## Modules

- **`lines`**: splits a stream into lines, holding at most one line of bounded length.
- **`log`**: numbers a log's records and tells apart its three possible ends: clean, torn, or
  unended, which is a whole record without its newline if it verifies and damage if it does not.
- **`json`**: whether bytes are a compact JSON object that was cut short.
- **`shape`**: the same for records whose fields are known: their names, order, digests, enum
  values and lengths are all held to what the writer emits. Prefer it where a log has one kind of
  record.

## Properties

- **Pieces do not matter.** One byte at a time or all at once, the same input gives the same result.
- **Memory is bounded.** A message past the ceiling is an error, and stays one.
- **A torn end is never a whole record.** What makes repairing it safe is up to the caller:
  - no whole record is the start of another, as with JSON objects but not with decimal numbers,
    where a crash can leave `4` of `42`;
  - every record before the end verifies;
  - the writer syncs each record, with its newline, before acknowledging it;
  - storage keeps what was synced, and an append stopped partway leaves a prefix of what was being
    written;
  - nothing else writes to the log, or repairs it, from the first byte read until the repair is
    done.

## Recovering a log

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
        // Verify and apply the record. If it is bad, stop: the log is damaged, not torn.
        assert_eq!(record.number, 1);
    }
    match log.finish(|tail| cut_short(b"{\"id\":", tail))? {
        End::Clean => println!("nothing to repair"),
        End::Torn { keep } => println!("shorten the file to {keep} bytes"),
        End::Unended(record) => println!("verify record {}, then end it", record.number),
    }
    Ok(())
}
```

`anna` judges bytes, not history. A tail that could not be the start of a record, such as the zeros
some filesystems leave after a power cut, is never called torn. But a disk that loses the end of a
synced record leaves the same bytes as a crash does, and those are called torn. Where that matters,
keep the length or a digest of what was acknowledged somewhere else.

## Where it fits

Canonical binary values are in [`hce`](https://docs.rs/hce), and secret masking in
[`beowulf`](https://docs.rs/beowulf). `anna` covers the layer below both: where one message ends and
the next begins.

Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
