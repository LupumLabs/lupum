#![cfg_attr(fuzzing, no_main)]

//! The receipt log through a real file: `settle_tail`, the recovery every append runs first,
//! and `ReceiptLog::append`, driven by a tape of appends, crashes mid-append, settles, foreign
//! bytes, and byte flips.
//!
//! Invariants asserted:
//! - Refusal never mutates: a failed settle or append leaves the file byte-identical.
//! - A settle only cuts a torn tail: the file afterwards is the old one through its last
//!   newline, and the bytes cut could start a record.
//! - A settle's value is verified: it is the chain value the last line carries, and equals the
//!   line before's chain value (zero for the file's only line) chained over the last receipt's
//!   canonical bytes.
//! - Settling is idempotent: a second settle returns the same value and changes nothing.
//! - On any log, foreign bytes and flips included, a settle or append succeeds exactly when a
//!   reading of the bytes apart from `settle_tail` finds the end verified: the window holds the
//!   last record and the one before it, the last links to it (or to zero), and any torn tail
//!   could start a record. An append chains from the chain value that reading finds.
//! - An append keeps every complete line and adds one record holding exactly `chain` and
//!   `receipt`, chained from the head its settle found, its receipt kept canonically; a settle
//!   right after returns its chain value exactly when the 64 KiB window holds it and a whole
//!   line before it (or the file's start).
//! - On a log only the writer and crashes touched, every settle and append succeeds or refuses
//!   exactly as a model predicts, a crash inside any record is cut back to the bytes before it
//!   with the head restored, and the file always equals the model's bytes. A crash inside the
//!   first record leaves a log that refuses: nothing verified proves it a receipt log.
//!
//! Tape: one opcode byte per op (mod 6: append, padded append, crash, settle, foreign bytes,
//! flip), then its operands. The log lives in a fresh scratch directory only this process may
//! enter, removed when the tape ends.

use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

use arbitrary::Unstructured;
use serde_json::{Map, Number, Value, json};
use wolfgang_mcp::{
    canon::{Digest, canonical_bytes},
    fuzz_harness::runtime::{append_receipt, could_start_record, settle_tail},
};

/// `settle_tail`'s read window (its local `WINDOW`): it reads only the last 64 KiB.
const WINDOW: usize = 64 * 1024;
/// Ops per tape.
const MAX_OPS: usize = 24;
/// No appends once the log is this large.
const MAX_FILE: usize = 512 * 1024;

enum Op {
    Append(Value),
    Crash(u32),
    Settle,
    Foreign(Vec<u8>),
    Flip(u16, u8),
}

fn op(u: &mut Unstructured<'_>) -> arbitrary::Result<Op> {
    Ok(match u.arbitrary::<u8>()? % 6 {
        0 => Op::Append(Value::Object(object(u, 2)?)),
        1 => Op::Append(json!({ "pad": "x".repeat(usize::from(u.arbitrary::<u16>()?)) })),
        2 => Op::Crash(u.arbitrary()?),
        3 => Op::Settle,
        4 => {
            let len = usize::from(u.int_in_range(1..=64u8)?).min(u.len());
            Op::Foreign(u.bytes(len)?.to_vec())
        }
        _ => Op::Flip(u.arbitrary()?, u.arbitrary()?),
    })
}

fn value(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Value> {
    let kinds = if depth == 0 { 4 } else { 6 };
    Ok(match u.choose_index(kinds)? {
        0 => Value::Null,
        1 => Value::Bool(u.arbitrary()?),
        2 => Value::Number(number(u)?),
        3 => Value::String(u.arbitrary()?),
        4 => {
            let mut items = Vec::new();
            for _ in 0..u.int_in_range(0..=4u8)? {
                items.push(value(u, depth - 1)?);
            }
            Value::Array(items)
        }
        _ => Value::Object(object(u, depth - 1)?),
    })
}

fn object(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Map<String, Value>> {
    let mut map = Map::new();
    for _ in 0..u.int_in_range(0..=4u8)? {
        let mut key: String = u.arbitrary()?;
        // serde_json's private number token: under `arbitrary_precision` an object keyed by it
        // reads back as a number, and no receipt has such a key.
        if key.starts_with("$serde_json::private::") {
            key.insert(0, '_');
        }
        let item = value(u, depth)?;
        map.insert(key, item);
    }
    Ok(map)
}

fn number(u: &mut Unstructured<'_>) -> arbitrary::Result<Number> {
    Ok(match u.choose_index(4)? {
        0 => Number::from(u.arbitrary::<i64>()?),
        1 => Number::from(u.arbitrary::<u64>()?),
        2 => Number::from_f64(u.arbitrary()?).unwrap_or_else(|| Number::from(0u8)),
        _ => {
            let mut text = String::new();
            if u.arbitrary()? {
                text.push('-');
            }
            digits(u, &mut text)?;
            if u.arbitrary()? {
                text.push('.');
                digits(u, &mut text)?;
            }
            if u.arbitrary()? {
                text.push(*u.choose(&['e', 'E'])?);
                text.push_str(u.choose(&["", "+", "-"])?);
                digits(u, &mut text)?;
            }
            text.parse().unwrap_or_else(|_| Number::from(0u8))
        }
    })
}

fn digits(u: &mut Unstructured<'_>, text: &mut String) -> arbitrary::Result<()> {
    for _ in 0..u.int_in_range(1..=24u8)? {
        text.push(char::from(b'0' + u.int_in_range(0..=9u8)?));
    }
    Ok(())
}

/// A fresh directory only this process may enter, so no link planted beforehand can redirect the
/// log's writes. Dropping it removes it.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let base = std::env::temp_dir();
        let pid = std::process::id();
        let dir = (0u32..)
            .map(|n| base.join(format!("wolfgang-mcp-fuzz-receipts-{pid}-{n}")))
            .find(|dir| fresh_private_dir(dir))
            .expect("a fresh scratch directory can be made");
        Self(dir)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Creates `dir` unless anything, a link included, is already there.
fn fresh_private_dir(dir: &Path) -> bool {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    match builder.create(dir) {
        Ok(()) => true,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
        Err(e) => panic!("the scratch directory cannot be made: {e}"),
    }
}

fn read(path: &Path) -> Vec<u8> {
    fs::read(path).expect("the scratch log reads")
}

fn open(path: &Path) -> File {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .expect("the scratch log opens")
}

/// The chain value a record line (newline excluded) carries.
fn carried(line: &[u8]) -> Digest {
    let record: Value = serde_json::from_slice(line).expect("a verified record is JSON");
    record["chain"]
        .as_str()
        .and_then(|text| text.parse().ok())
        .expect("a verified record carries a digest")
}

/// The last complete line of `file` and the one before it, newlines excluded.
fn last_two(file: &[u8]) -> (Option<&[u8]>, Option<&[u8]>) {
    let Some(end) = file.iter().rposition(|&b| b == b'\n') else {
        return (None, None);
    };
    let body = &file[..end];
    let Some(split) = body.iter().rposition(|&b| b == b'\n') else {
        return (Some(body), None);
    };
    let earlier = &body[..split];
    let start = earlier
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |nl| nl + 1);
    (Some(&body[split + 1..]), Some(&earlier[start..]))
}

/// Whether `settle_tail`'s window (the last `WINDOW` bytes) holds the last complete line and,
/// unless it starts at the file's start, the whole line before it with the newline before that.
/// What settling `file` must return, judged from its bytes apart from `settle_tail`: zero for an
/// empty log; else the last record's chain value, if the window holds it and the record before
/// it, that chain value is the record before it (zero for the file's first line) chained over
/// its receipt, and any bytes after the last newline could start a record. `None` where it must
/// refuse.
fn expected_settle(file: &[u8]) -> Option<Digest> {
    if file.is_empty() {
        return Some(Digest::ZERO);
    }
    if !window_admits(file) {
        return None;
    }
    let kept = file.iter().rposition(|&b| b == b'\n')? + 1;
    if kept < file.len() && !could_start_record(&file[kept..]) {
        return None;
    }
    let record = |line: &[u8]| -> Option<(Digest, Value)> {
        let value: Value = serde_json::from_slice(line).ok()?;
        let chain = value.get("chain")?.as_str()?.parse().ok()?;
        Some((chain, value.get("receipt")?.clone()))
    };
    let (last, earlier) = last_two(&file[..kept]);
    let (chain, receipt) = record(last?)?;
    let anchor = match earlier {
        Some(line) => record(line)?.0,
        None => Digest::ZERO,
    };
    (anchor.chain(&canonical_bytes(&receipt)) == chain).then_some(chain)
}

fn window_admits(file: &[u8]) -> bool {
    let Some(last) = file.iter().rposition(|&b| b == b'\n') else {
        return false;
    };
    let start = file.len().saturating_sub(WINDOW);
    if start == 0 {
        return true;
    }
    let Some(previous) = file[..last].iter().rposition(|&b| b == b'\n') else {
        return false;
    };
    let Some(older) = file[..previous].iter().rposition(|&b| b == b'\n') else {
        return false;
    };
    start <= older
}

/// A log only the writer and crashes touched.
#[derive(Default)]
struct Clean {
    /// Complete records, newline included, each with the head after it.
    records: Vec<(Vec<u8>, Digest)>,
    /// What a crashed writer got out of its record.
    torn: Vec<u8>,
}

impl Clean {
    fn head(&self) -> Digest {
        self.records.last().map_or(Digest::ZERO, |(_, head)| *head)
    }

    fn bytes(&self) -> Vec<u8> {
        let mut bytes: Vec<u8> = self
            .records
            .iter()
            .flat_map(|(line, _)| line.iter().copied())
            .collect();
        bytes.extend_from_slice(&self.torn);
        bytes
    }

    /// What a settle must return: the head when the window admits the log, else a refusal.
    fn settles(&self) -> Option<Digest> {
        let bytes = self.bytes();
        (bytes.is_empty() || window_admits(&bytes)).then(|| self.head())
    }
}

/// Runs `settle_tail` and checks what any settle must satisfy; returns its chain value.
fn settle(path: &Path) -> Option<Digest> {
    let before = read(path);
    let result = settle_tail(&mut open(path));
    let after = read(path);
    assert_eq!(
        result.as_ref().ok(),
        expected_settle(&before).as_ref(),
        "a settle succeeds exactly when the log's end verifies, with its last record's chain value"
    );
    let Ok(chain) = result else {
        assert_eq!(
            after, before,
            "a refused settle leaves the file byte-identical"
        );
        return None;
    };
    let kept = before
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |nl| nl + 1);
    assert_eq!(
        after,
        before[..kept],
        "a settle cuts nothing but the tail after the last newline"
    );
    if kept < before.len() {
        assert!(
            could_start_record(&before[kept..]),
            "a settle cuts only a tail that could start a record"
        );
    }
    match last_two(&after) {
        (Some(last), earlier) => {
            assert_eq!(
                chain,
                carried(last),
                "a settle returns the chain value the last record carries"
            );
            let record: Value = serde_json::from_slice(last).expect("a verified record is JSON");
            let anchor = earlier.map_or(Digest::ZERO, carried);
            assert_eq!(
                chain,
                anchor.chain(&canonical_bytes(&record["receipt"])),
                "the last record's link to the record before it (or to zero) is verified"
            );
        }
        (None, _) => assert_eq!(chain, Digest::ZERO, "an empty log settles to zero"),
    }
    let again = settle_tail(&mut open(path)).ok();
    assert_eq!(
        again,
        Some(chain),
        "settling again returns the same chain value"
    );
    assert_eq!(read(path), after, "settling again changes nothing");
    Some(chain)
}

/// Runs one writer's append and checks what any append must satisfy; returns the record line
/// written (newline included) and its chain value, or `None` if the append was refused.
fn append(path: &Path, receipt: &Value) -> Option<(Vec<u8>, Digest)> {
    let before = read(path);
    let expected = expected_settle(&before);
    let result = append_receipt(path, receipt);
    let after = read(path);
    assert_eq!(
        result.is_ok(),
        expected.is_some(),
        "an append succeeds exactly when the log's end verifies"
    );
    if result.is_err() {
        assert_eq!(
            after, before,
            "a refused append leaves the file byte-identical"
        );
        return None;
    }
    let kept = before
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |nl| nl + 1);
    assert!(
        after.starts_with(&before[..kept]),
        "an append keeps every complete line"
    );
    if kept < before.len() {
        assert!(
            could_start_record(&before[kept..]),
            "an append cuts only a tail that could start a record"
        );
    }
    let line = &after[kept..];
    let Some((&b'\n', record)) = line.split_last() else {
        panic!("an append adds a line ending in a newline");
    };
    assert!(!record.contains(&b'\n'), "an append adds exactly one line");
    let parsed: Value = serde_json::from_slice(record).expect("the writer writes JSON");
    let fields = parsed.as_object().expect("a record is a JSON object");
    assert!(
        fields.len() == 2 && fields.contains_key("chain") && fields.contains_key("receipt"),
        "a record holds exactly chain and receipt"
    );
    let previous = expected.expect("an append that succeeded found the log's end verified");
    let chain = previous.chain(&canonical_bytes(receipt));
    assert_eq!(
        carried(record),
        chain,
        "a record's chain value is the previous head chained over its receipt's canonical bytes"
    );
    assert_eq!(
        canonical_bytes(&parsed["receipt"]),
        canonical_bytes(receipt),
        "a record keeps its receipt, canonically"
    );
    assert_eq!(
        settle(path),
        window_admits(&after).then_some(chain),
        "a fresh record settles exactly when the window holds it and the line before it"
    );
    Some((line.to_vec(), chain))
}

/// A writer dies inside its record: on a clean log the cut lands inside the last record (or the
/// torn tail already there); otherwise anywhere.
fn crash(path: &Path, clean: Option<&mut Clean>, keep: usize) {
    let len = read(path).len();
    if len == 0 {
        return;
    }
    let cut = match clean {
        Some(model) => {
            if model.torn.is_empty() {
                let Some((line, _)) = model.records.pop() else {
                    return;
                };
                model.torn = line[..keep % line.len()].to_vec();
            } else {
                let kept = keep % model.torn.len();
                model.torn.truncate(kept);
            }
            model.bytes().len()
        }
        None => keep % len,
    };
    OpenOptions::new()
        .write(true)
        .open(path)
        .expect("the scratch log opens")
        .set_len(cut as u64)
        .expect("the scratch log truncates");
}

pub fn oracle(data: &[u8]) {
    let scratch = Scratch::new();
    let path = &scratch.0.join("receipts.jsonl");
    fs::write(path, b"").expect("the scratch log is made");
    let mut u = Unstructured::new(data);
    let mut clean = Some(Clean::default());
    for _ in 0..MAX_OPS {
        if u.is_empty() {
            break;
        }
        let Ok(op) = op(&mut u) else {
            break;
        };
        match op {
            Op::Append(receipt) => {
                if read(path).len() > MAX_FILE {
                    continue;
                }
                let prediction = clean.as_ref().map(Clean::settles);
                let written = append(path, &receipt);
                if let (Some(model), Some(prediction)) = (clean.as_mut(), prediction) {
                    match (written, prediction) {
                        (Some((line, chain)), Some(head)) => {
                            assert_eq!(
                                chain,
                                head.chain(&canonical_bytes(&receipt)),
                                "a clean append chains from the model's head"
                            );
                            model.torn.clear();
                            model.records.push((line, chain));
                        }
                        (None, None) => {}
                        (written, _) => panic!(
                            "a clean append succeeds exactly when the model settles (it {})",
                            if written.is_some() {
                                "succeeded"
                            } else {
                                "refused"
                            }
                        ),
                    }
                }
            }
            Op::Crash(keep) => crash(
                path,
                clean.as_mut(),
                usize::try_from(keep).unwrap_or(usize::MAX),
            ),
            Op::Settle => {
                let prediction = clean.as_ref().map(Clean::settles);
                let settled = settle(path);
                if let (Some(model), Some(prediction)) = (clean.as_mut(), prediction) {
                    assert_eq!(
                        settled, prediction,
                        "a clean log settles to its head exactly when the window admits it"
                    );
                    if settled.is_some() {
                        model.torn.clear();
                    }
                }
            }
            Op::Foreign(bytes) => {
                if !bytes.is_empty() {
                    let mut file = OpenOptions::new()
                        .append(true)
                        .open(path)
                        .expect("the scratch log opens");
                    file.write_all(&bytes)
                        .expect("the scratch log takes foreign bytes");
                    clean = None;
                }
            }
            Op::Flip(at, xor) => {
                let mut bytes = read(path);
                if !bytes.is_empty() && xor != 0 {
                    let i = usize::from(at) % bytes.len();
                    bytes[i] ^= xor;
                    fs::write(path, &bytes).expect("the scratch log takes the flip");
                    clean = None;
                }
            }
        }
        if let Some(model) = &clean {
            assert_eq!(
                read(path),
                model.bytes(),
                "a log only the writer and crashes touched holds the model's bytes"
            );
        }
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
