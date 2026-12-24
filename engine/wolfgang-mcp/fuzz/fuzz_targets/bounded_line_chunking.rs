#![cfg_attr(fuzzing, no_main)]

//! `read_bounded_line`, the runtime's reader of every line either peer sends, against a model
//! that splits the whole stream at once.
//!
//! Invariants asserted:
//! - Chunking is invisible: whatever sizes `fill_buf` hands out, with `Interrupted` errors
//!   between refills, the lines returned equal the model's split of the whole stream.
//! - A line within `max` comes back without its `\n` and one trailing `\r`; a terminated line
//!   that is then empty or all ASCII whitespace is skipped; an unterminated last line comes
//!   back as it is.
//! - A line over `max` (every byte counted, `\r` included) is refused and comes back as its
//!   head: the line from its first non-whitespace byte, at most `OVERSIZED_HEAD` bytes.
//! - A hard read error ends the stream: lines finished before it come back, the line it cuts
//!   is dropped, and every byte before it was consumed.
//! - The end is absorbing, and every byte has been consumed by then.
//!
//! Input: a 9-byte header, then the stream, raw. The header is `max` (u16 LE), four
//! `fill_buf` sizes used in turn (0 hands out all that remains), an `Interrupted` mask over
//! the first eight refills, and the hard-error offset (u16 LE; at or past the end means none).
//!
//! Run: `cargo fuzz run bounded_line_chunking -- -max_len=16384`.

use std::io::{self, BufRead, Read};

use arbitrary::{Arbitrary, Unstructured};
use wolfgang_mcp::fuzz_harness::runtime::{BoundedLine, OVERSIZED_HEAD, read_bounded_line};

#[derive(Arbitrary, Debug)]
struct Input<'a> {
    max: u16,
    chunks: [u8; 4],
    interrupts: u8,
    fail_at: u16,
    // A borrowed slice as the last field takes the rest of the input raw.
    stream: &'a [u8],
}

/// Hands out `data` in scheduled chunks, may fail a refill with `Interrupted`, and fails for
/// good at `fail_at` when that lies inside the data.
struct Chunked<'a> {
    data: &'a [u8],
    pos: usize,
    end: usize,
    chunks: [u8; 4],
    interrupts: u8,
    refills: usize,
    fail_at: usize,
}

impl<'a> Chunked<'a> {
    fn new(data: &'a [u8], chunks: [u8; 4], interrupts: u8, fail_at: usize) -> Self {
        Self {
            data,
            pos: 0,
            end: 0,
            chunks,
            interrupts,
            refills: 0,
            fail_at: fail_at.min(data.len()),
        }
    }
}

impl BufRead for Chunked<'_> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.pos == self.end {
            if self.pos == self.fail_at && self.fail_at < self.data.len() {
                return Err(io::Error::other("injected failure"));
            }
            let refill = self.refills;
            self.refills += 1;
            if refill < 8 && (self.interrupts >> refill) & 1 == 1 {
                return Err(io::ErrorKind::Interrupted.into());
            }
            let size = match self.chunks[refill % 4] {
                0 => usize::MAX,
                size => usize::from(size),
            };
            self.end = self.pos.saturating_add(size).min(self.fail_at);
        }
        Ok(&self.data[self.pos..self.end])
    }

    fn consume(&mut self, amount: usize) {
        self.pos = (self.pos + amount).min(self.end);
    }
}

impl Read for Chunked<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let available = self.fill_buf()?;
        let n = available.len().min(out.len());
        out[..n].copy_from_slice(&available[..n]);
        self.consume(n);
        Ok(n)
    }
}

/// A refused line's head: from its first non-whitespace byte, at most `OVERSIZED_HEAD` bytes.
fn head(raw: &[u8]) -> Vec<u8> {
    let kept = raw.trim_ascii_start();
    kept[..kept.len().min(OVERSIZED_HEAD)].to_vec()
}

/// The stream split once at every `\n`; `cut` says a hard error followed it, so its
/// unterminated rest never comes back.
fn model(stream: &[u8], max: usize, cut: bool) -> Vec<BoundedLine> {
    let mut lines = Vec::new();
    let mut rest = stream;
    while let Some(end) = rest.iter().position(|&b| b == b'\n') {
        let raw = &rest[..end];
        rest = &rest[end + 1..];
        if raw.len() > max {
            lines.push(BoundedLine::TooLong(head(raw)));
            continue;
        }
        let line = raw.strip_suffix(b"\r").unwrap_or(raw);
        if !line.iter().all(u8::is_ascii_whitespace) {
            lines.push(BoundedLine::Bytes(line.to_vec()));
        }
    }
    if !cut && !rest.is_empty() {
        lines.push(if rest.len() > max {
            BoundedLine::TooLong(head(rest))
        } else {
            BoundedLine::Bytes(rest.to_vec())
        });
    }
    lines.push(BoundedLine::Eof);
    lines
}

pub fn oracle(data: &[u8]) {
    let Ok(input) = Input::arbitrary_take_rest(Unstructured::new(data)) else {
        return;
    };
    let max = usize::from(input.max);
    let stream = input.stream;
    let fail_at = usize::from(input.fail_at).min(stream.len());
    let mut reader = Chunked::new(stream, input.chunks, input.interrupts, fail_at);

    let mut got = Vec::new();
    loop {
        let line = read_bounded_line(&mut reader, max);
        match &line {
            BoundedLine::Bytes(bytes) => {
                assert!(bytes.len() <= max, "a line that comes back is within max");
                assert!(
                    !bytes.contains(&b'\n'),
                    "a line that comes back holds no newline"
                );
            }
            BoundedLine::TooLong(kept) => {
                assert!(
                    kept.len() <= OVERSIZED_HEAD,
                    "a refused line keeps at most OVERSIZED_HEAD bytes"
                );
                assert!(
                    !kept.contains(&b'\n'),
                    "a refused line's head holds no newline"
                );
                assert!(
                    kept.first().is_none_or(|b| !b.is_ascii_whitespace()),
                    "a refused line's head starts at its first non-whitespace byte"
                );
            }
            BoundedLine::Eof => {}
        }
        let end = line == BoundedLine::Eof;
        got.push(line);
        if end {
            break;
        }
        assert!(
            got.len() <= stream.len(),
            "every line before the end consumes a byte"
        );
    }
    assert_eq!(
        reader.pos, fail_at,
        "every byte before the end or the hard error was consumed"
    );
    assert_eq!(
        read_bounded_line(&mut reader, max),
        BoundedLine::Eof,
        "the end is absorbing"
    );
    assert_eq!(
        got,
        model(&stream[..fail_at], max, fail_at < stream.len()),
        "the lines equal the model's split of the whole stream, however it was chunked"
    );
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
