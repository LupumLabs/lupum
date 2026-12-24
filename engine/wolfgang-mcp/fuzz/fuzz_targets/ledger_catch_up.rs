#![cfg_attr(fuzzing, no_main)]

//! `Ledger::read_from`, which verifies every rise sibling wrappers share, on chains built as
//! `Ledger::append` writes them and on arbitrary bytes.
//!
//! Invariants asserted:
//! - Round trip: chained rises verify, the evidence is exactly their join over registered
//!   sources (unknown names ignored), and the cursor ends past the last line at its digest.
//! - Line bound: a chained line of exactly `MAX_LINE_BYTES` bytes verifies; any longer one is
//!   tampering.
//! - A forged rise whose `prev` breaks a chain is tampering, whatever follows it.
//! - The chain catches any single-byte change before the last line.
//! - Every read: tampering reports exactly `TAMPERED` and leaves the cursor where it was; a
//!   clean read moves it just past the last newline it was given, at that line's digest, with
//!   evidence iff it read a whole line, and leaves at most `MAX_LINE_BYTES` unread.
//! - Every clean read holds only chained lines: each whole line's `prev` is the digest of the
//!   line before it, the first's the head the read started from.
//! - Catching up in steps as the file grows reaches the same cursor, joined evidence, and
//!   verdict as one read, and once a step tampers every later step does.
//! - Chunking and `Interrupted` change nothing; a hard error part-way completes the read only
//!   when the bytes before it already tamper, and otherwise fails it with the cursor unmoved.
//!
//! Input: bytes starting `{` are a raw ledger, caught up after each of its first 8 lines;
//! anything else is a schedule (steps, chunk sizes, interrupt mask, error offset, flip) and
//! then a tape of pieces: chained rises, rises padded to the line bound, forged rises (later
//! rises chaining past them, or from them as from a ledger cut short), raw bytes.

use std::{
    io::{self, BufRead, Read},
    sync::OnceLock,
};

use arbitrary::Unstructured;
use serde_json::{Value, json};
use wolfgang_mcp::{
    canon::Digest,
    fuzz_harness::ledger::{cursor, detached, read_from},
    ledger::{CatchUp, MAX_LINE_BYTES, TAMPERED},
    policy::{Policy, SourceRegistry},
    receipt::label_json,
};
use wolves::{DataClassification, Integrity, SourceId, SourceSet, Spoor};

/// The crate's mail test policy: sources `ambient`, `mail`, and `web` (ids 0, 1, 2).
const POLICY: &str = r#"{
    "server": {
        "name": "mail",
        "emits": {"confidentiality": "confidential", "integrity": "untrusted"},
        "accepts": {"max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local"}
    },
    "sources": ["mail", "web", "ambient"],
    "floor": {"confidentiality": "internal", "integrity": "trusted", "sources": ["ambient"]},
    "grant": {
        "principal": "agent:test",
        "capabilities": ["tool_invoke", "data_egress"],
        "max_egress_classification": "internal",
        "tool_policy": {"mode": {"mode": "deny_list", "tools": []}, "max_arg_bytes": 65536},
        "budget": {"max_cost_micro_usd": null, "max_tokens": null, "max_tool_calls": null}
    }
}"#;
/// Ledger bytes past which a tape adds no piece; the last piece may run past it by one line.
const MAX_STREAM: usize = 512 * 1024;
/// Catch-up steps per input, besides the last.
const MAX_STEPS: u8 = 8;

fn registry() -> &'static SourceRegistry {
    static REGISTRY: OnceLock<SourceRegistry> = OnceLock::new();
    REGISTRY.get_or_init(|| {
        Policy::from_json(POLICY.as_bytes())
            .expect("the mail test policy compiles")
            .sources()
            .clone()
    })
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

fn digest(bytes: [u8; 32]) -> Digest {
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("sha256:{hex}")
        .parse()
        .expect("64 lowercase hex digits are a digest")
}

fn spoor(confidentiality: u8, trusted: bool, sources: u8) -> Spoor {
    const LEVELS: [DataClassification; 4] = [
        DataClassification::Public,
        DataClassification::Internal,
        DataClassification::Confidential,
        DataClassification::Restricted,
    ];
    let integrity = if trusted {
        Integrity::Trusted
    } else {
        Integrity::Untrusted
    };
    let set = (0..8u8)
        .filter(|&i| (sources >> i) & 1 == 1)
        .filter_map(SourceId::new)
        .fold(SourceSet::EMPTY, SourceSet::with);
    Spoor::new(LEVELS[usize::from(confidentiality % 4)], integrity, set)
}

/// `label` as a reader sees it: sources narrowed to registered ids.
fn registered(label: Spoor) -> Spoor {
    let known = (0..registry().len())
        .filter_map(|i| SourceId::new(u8::try_from(i).ok()?))
        .fold(SourceSet::EMPTY, SourceSet::with);
    Spoor::new(
        label.confidentiality(),
        label.integrity(),
        label.sources().intersect(known),
    )
}

/// A rise line (newline excluded) as `Ledger::append` writes it, with `pad` added as one more,
/// unregistered, source name when given.
fn rise_line(prev: Digest, label: Spoor, pad: Option<&str>) -> Vec<u8> {
    let mut label_value = label_json(label, registry());
    if let Some(pad) = pad {
        label_value["sources"]
            .as_array_mut()
            .expect("label sources are an array")
            .push(json!(pad));
    }
    serde_json::to_vec(&json!({ "prev": prev.to_string(), "spoor": label_value }))
        .expect("a rise serializes")
}

/// A chained rise padded to exactly `len` bytes when it fits, else as short as it gets.
fn padded_line(prev: Digest, label: Spoor, len: usize) -> Vec<u8> {
    let base = rise_line(prev, label, Some("")).len();
    rise_line(prev, label, Some(&"z".repeat(len.saturating_sub(base))))
}

enum Piece {
    Rise(Spoor),
    Padded(Spoor, i8),
    /// A rise with this `prev`; if set, later rises chain from it, not past it.
    Forged(Spoor, Digest, bool),
    Raw(Vec<u8>),
}

fn piece(u: &mut Unstructured<'_>) -> arbitrary::Result<Piece> {
    let kind = u.arbitrary::<u8>()? % 4;
    let label = spoor(u.arbitrary()?, u.arbitrary()?, u.arbitrary()?);
    Ok(match kind {
        0 => Piece::Rise(label),
        1 => Piece::Padded(label, u.arbitrary()?),
        2 => Piece::Forged(label, digest(u.arbitrary()?), u.arbitrary()?),
        _ => {
            let len = usize::from(u.arbitrary::<u8>()?).min(u.len());
            Piece::Raw(u.bytes(len)?.to_vec())
        }
    })
}

struct Built {
    bytes: Vec<u8>,
    /// Every line is a rise chained to the line before it, as writers write them.
    chained: bool,
    /// A forged rise broke the chain while every line before it was chained.
    broken: bool,
    /// Some chained line is longer than `MAX_LINE_BYTES`.
    oversized: bool,
    /// Join of the chained rises over registered sources.
    evidence: Option<Spoor>,
    /// Digest of the line the next rise chains from: the last chained line, or a forged one.
    head: Digest,
    /// Where the last chained line starts.
    last_start: usize,
    /// Chained lines written.
    lines: usize,
}

impl Built {
    fn new(bytes: Vec<u8>, chained: bool) -> Self {
        Self {
            bytes,
            chained,
            broken: false,
            oversized: false,
            evidence: None,
            head: Digest::ZERO,
            last_start: 0,
            lines: 0,
        }
    }
}

fn build(u: &mut Unstructured<'_>) -> Built {
    let mut built = Built::new(Vec::new(), true);
    while !u.is_empty() && built.bytes.len() < MAX_STREAM {
        let Ok(piece) = piece(u) else {
            break;
        };
        let (line, label) = match piece {
            Piece::Rise(label) => (rise_line(built.head, label, None), label),
            Piece::Padded(label, delta) => {
                let len = MAX_LINE_BYTES
                    .checked_add_signed(isize::from(delta % 4))
                    .unwrap_or(MAX_LINE_BYTES);
                (padded_line(built.head, label, len), label)
            }
            Piece::Forged(label, prev, _) if prev == built.head => {
                (rise_line(prev, label, None), label)
            }
            Piece::Forged(label, prev, cut) => {
                built.broken |= built.chained;
                built.chained = false;
                let line = rise_line(prev, label, None);
                if cut {
                    built.head = Digest::of_bytes(&line);
                }
                built.bytes.extend(line);
                built.bytes.push(b'\n');
                continue;
            }
            Piece::Raw(raw) => {
                built.chained &= raw.is_empty();
                built.bytes.extend(raw);
                continue;
            }
        };
        built.oversized |= line.len() > MAX_LINE_BYTES;
        built.last_start = built.bytes.len();
        built.head = Digest::of_bytes(&line);
        built.bytes.extend_from_slice(&line);
        built.bytes.push(b'\n');
        built.lines += 1;
        let seen = registered(label);
        built.evidence = Some(built.evidence.map_or(seen, |e| e.join(seen)));
    }
    built
}

struct Schedule {
    /// File lengths at which a reader catches up, ascending, the last the whole length.
    points: Vec<usize>,
    chunks: [u8; 4],
    interrupts: u8,
    fail_at: usize,
    flip: Option<(usize, u8)>,
}

fn tape(data: &[u8]) -> Option<(Built, Schedule)> {
    let mut u = Unstructured::new(data);
    let count = u.int_in_range(0..=MAX_STEPS).ok()?;
    let mut steps = Vec::new();
    for _ in 0..count {
        steps.push(u.arbitrary::<u16>().ok()?);
    }
    let chunks: [u8; 4] = u.arbitrary().ok()?;
    let interrupts: u8 = u.arbitrary().ok()?;
    let fail_at = u.arbitrary::<u32>().ok()? as usize;
    let flip = u
        .arbitrary::<Option<(u32, u8)>>()
        .ok()?
        .map(|(at, xor)| (at as usize, xor));
    let built = build(&mut u);
    let len = built.bytes.len();
    let mut points: Vec<usize> = steps
        .iter()
        .map(|&s| {
            // In `u64`, so no target's `usize` overflows; the point lies within the stream.
            let len = u64::try_from(len).expect("a stream length fits u64");
            let point = u64::from(s) * len / u64::from(u16::MAX);
            usize::try_from(point).expect("a point within the stream fits usize")
        })
        .collect();
    points.sort_unstable();
    points.push(len);
    Some((
        built,
        Schedule {
            points,
            chunks,
            interrupts,
            fail_at,
            flip,
        },
    ))
}

fn raw_ledger(data: &[u8]) -> (Built, Schedule) {
    let points = data
        .iter()
        .enumerate()
        .filter(|&(_, &b)| b == b'\n')
        .map(|(i, _)| i + 1)
        .take(usize::from(MAX_STEPS))
        .chain([data.len()])
        .collect();
    let schedule = Schedule {
        points,
        chunks: [1, 0, 7, 0],
        interrupts: 0b1010_0101,
        fail_at: data.len() / 2,
        flip: None,
    };
    (Built::new(data.to_vec(), false), schedule)
}

/// What every read must satisfy, moving the cursor from `from` to `to` over `fed`.
fn laws(caught: &CatchUp, from: (u64, Digest), to: (u64, Digest), fed: &[u8]) {
    if caught.tampered {
        assert_eq!(
            caught.evidence,
            Some(TAMPERED),
            "tampering reports exactly the top label"
        );
        assert_eq!(to, from, "a tampered read leaves the cursor where it was");
        return;
    }
    match fed.iter().rposition(|&b| b == b'\n') {
        Some(end) => {
            let mut head = from.1;
            for line in fed[..end].split(|&b| b == b'\n') {
                // The reader's derived `Line` takes the map form or, as serde reads any struct,
                // the sequence form in field order.
                let prev = serde_json::from_slice::<Value>(line).ok().and_then(|v| {
                    let prev = match &v {
                        Value::Array(fields) => fields.first(),
                        _ => v.get("prev"),
                    };
                    prev?.as_str()?.parse::<Digest>().ok()
                });
                assert_eq!(
                    prev,
                    Some(head),
                    "a clean read holds only lines chained from the head it started at"
                );
                head = Digest::of_bytes(line);
            }
            assert_eq!(
                to,
                (from.0 + end as u64 + 1, head),
                "a clean read moves the cursor past the last newline, to that line's digest"
            );
            assert!(
                caught.evidence.is_some(),
                "a clean read of a whole line has evidence"
            );
        }
        None => {
            assert_eq!(
                to, from,
                "a clean read of no whole line leaves the cursor where it was"
            );
            assert_eq!(
                caught.evidence, None,
                "a clean read of no whole line has no evidence"
            );
        }
    }
    let unread = fed.len() as u64 - (to.0 - from.0);
    assert!(
        unread <= MAX_LINE_BYTES as u64,
        "a clean read leaves at most MAX_LINE_BYTES unread"
    );
}

fn check(built: &Built, schedule: &Schedule) {
    let registry = registry();
    let bytes = built.bytes.as_slice();
    let start: (u64, Digest) = (0, Digest::ZERO);

    let mut whole = detached();
    let once = read_from(&mut whole, bytes, registry).expect("a slice never fails");
    let at = cursor(&whole);
    laws(&once, start, at, bytes);
    assert!(
        !built.broken || once.tampered,
        "a forged rise that breaks a chain is tampering"
    );
    if built.chained {
        assert_eq!(
            once.tampered, built.oversized,
            "a chain tampers exactly when a line exceeds MAX_LINE_BYTES"
        );
        if !built.oversized {
            assert_eq!(
                once.evidence, built.evidence,
                "a chain's evidence is the join of its rises over registered sources"
            );
            assert_eq!(
                at,
                (bytes.len() as u64, built.head),
                "a chain's cursor ends past its last line, at that line's digest"
            );
        }
    }

    let mut chunked = detached();
    let reader = Chunked::new(bytes, schedule.chunks, schedule.interrupts, bytes.len());
    let again = read_from(&mut chunked, reader, registry).expect("read_until retries Interrupted");
    assert_eq!(
        (again, cursor(&chunked)),
        (once, at),
        "chunking and Interrupted change nothing"
    );

    let fail_at = schedule.fail_at % (bytes.len() + 1);
    if fail_at < bytes.len() {
        let mut prefix = detached();
        let before =
            read_from(&mut prefix, &bytes[..fail_at], registry).expect("a slice never fails");
        let mut failing = detached();
        let reader = Chunked::new(bytes, schedule.chunks, schedule.interrupts, fail_at);
        match read_from(&mut failing, reader, registry) {
            Ok(caught) => {
                assert!(
                    before.tampered,
                    "a read a hard error cuts completes only by tampering"
                );
                assert_eq!(
                    caught, before,
                    "a read a hard error cuts tampers as the bytes before the error do"
                );
            }
            Err(_) => assert!(
                !before.tampered,
                "tampering before a hard error is reported, not lost to it"
            ),
        }
        assert_eq!(
            cursor(&failing),
            start,
            "a read a hard error cuts leaves the cursor where it was"
        );
    }

    let mut stepped = detached();
    let mut joined: Option<Spoor> = None;
    let mut tampered = false;
    for &point in &schedule.points {
        let from = cursor(&stepped);
        let offset = usize::try_from(from.0).expect("an offset fits in memory");
        let fed = &bytes[offset..point];
        let caught = read_from(&mut stepped, fed, registry).expect("a slice never fails");
        let to = cursor(&stepped);
        laws(&caught, from, to, fed);
        assert!(
            !tampered || caught.tampered,
            "once a step tampers, every later step does"
        );
        tampered |= caught.tampered;
        joined = match (joined, caught.evidence) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (a, b) => a.or(b),
        };
    }
    assert_eq!(
        tampered, once.tampered,
        "steps tamper exactly when one read does"
    );
    if tampered {
        assert_eq!(joined, Some(TAMPERED), "tampering joins to the top label");
    } else {
        assert_eq!(joined, once.evidence, "steps join to one read's evidence");
        assert_eq!(cursor(&stepped), at, "steps end at one read's cursor");
    }

    if let Some((at_byte, xor)) = schedule.flip
        && built.chained
        && !built.oversized
        && built.lines >= 2
        && xor != 0
    {
        let mut changed = bytes.to_vec();
        let i = at_byte % built.last_start;
        changed[i] ^= xor;
        let mut reader = detached();
        let caught =
            read_from(&mut reader, changed.as_slice(), registry).expect("a slice never fails");
        assert!(
            caught.tampered,
            "the chain catches a change to byte {i}, before the last line"
        );
    }
}

pub fn oracle(data: &[u8]) {
    let (built, schedule) = if data.first() == Some(&b'{') {
        raw_ledger(data)
    } else {
        match tape(data) {
            Some(parts) => parts,
            None => return,
        }
    };
    check(&built, &schedule);
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
