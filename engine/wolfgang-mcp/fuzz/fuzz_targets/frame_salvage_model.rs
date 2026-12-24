#![cfg_attr(fuzzing, no_main)]

//! Structure-aware fuzz target for `frame::salvage`: a generator writes a line from a model of
//! JSON-RPC messages and computes, independently of the reader, the envelopes the line carries.
//!
//! It reaches what raw bytes rarely do: member names spelled with `\u` escapes in either hex
//! case, string ids with surrogate pairs, repeated `id` members that agree or conflict, ids
//! that are `-0`, past `i64`, fractional, exponent-spelled, or zero-led, decoys (`"id"` inside
//! strings and nested objects), nesting past admission's depth ceiling, nested duplicate and
//! reserved keys, batches past `MAX_SALVAGED`, and bytes after the closing bracket.
//!
//! Invariants asserted on every input:
//! * `salvage` returns exactly the model's envelopes and `unseen` flag, whatever follows the
//!   closing bracket, and `recover_id` returns the object's known id (`None` for a batch);
//! * where strict admission parses the line, `Envelope::of_value` over its tree agrees too;
//! * at every chosen cut, the prefix shows nothing the whole line lacks (the prefix laws of
//!   `frame_salvage_agreement`), and a cut between a batch's brackets reports `unseen`.

use arbitrary::{Result, Unstructured};
use serde_json::Value;
use wolfgang_mcp::frame::{
    Envelope, IdEvidence, MAX_SALVAGED, RequestId, Salvage, Shape, recover_id, salvage,
};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH};

/// Admission's grammar with its budgets opened, so only the grammar decides.
const OPEN: JsonLimits = JsonLimits {
    max_depth: MAX_DEPTH,
    max_nodes: usize::MAX,
};
/// Depth the recursive generator stops at; `deep` nests further without recursing.
const MAX_NEST: u32 = 5;
const NAMES: &[&str] = &[
    "id",
    "method",
    "result",
    "error",
    "jsonrpc",
    "params",
    "Id",
    "ids",
    "",
    "\"id\"",
    "$serde_json::private::Number",
];
const TEXTS: &[&str] = &[
    "2.0",
    "tools/call",
    "\"id\":4",
    "{\"id\":1,\"result\":{}}",
    "]}",
    "[{",
    ",\"method\":\"x\"",
    "\\",
    "\u{1F600}",
    "\u{7f}\u{80}\u{ffff}",
    "a\nb\u{0}",
];
const GAPS: &[&[u8]] = &[b"", b" ", b"\t", b"\n", b"\r", b" \r\n\t"];
const EXPONENTS: &[&str] = &["e", "E", "e+", "e-", "E+", "E-"];

/// One generated line and what it carries.
struct Case {
    line: Vec<u8>,
    expected: Salvage,
    batch: bool,
    /// Offsets of a batch's opening and closing brackets. Every value the writer nests is
    /// balanced, so salvage closes the batch only at the latter.
    brackets: Option<(usize, usize)>,
    cuts: Vec<usize>,
}

pub fn oracle(data: &[u8]) {
    let Ok(case) = build(&mut Unstructured::new(data)) else {
        return;
    };
    let whole = salvage(&case.line);
    assert_eq!(
        whole, case.expected,
        "salvage reads the envelopes the line carries"
    );
    let known = if case.batch {
        None
    } else {
        case.expected.envelopes[0].id.clone().known()
    };
    assert_eq!(
        recover_id(&case.line),
        known,
        "recover_id is the object's id, and no batch's"
    );
    let admissible = match strict::parse(&case.line, OPEN) {
        Ok(tree) => {
            assert_eq!(
                of_tree(&tree),
                case.expected,
                "admission's tree reads as the model does"
            );
            true
        }
        Err(_) => false,
    };
    for &cut in &case.cuts {
        let cut_batch = case
            .brackets
            .is_some_and(|(open, close)| open < cut && cut <= close);
        check_prefix(&case.line[..cut], &whole, admissible, cut_batch);
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

fn build(u: &mut Unstructured<'_>) -> Result<Case> {
    let mut w = Writer { u, out: Vec::new() };
    w.gap()?;
    let batch = w.u.ratio(1u8, 3)?;
    let mut brackets = None;
    let expected = if batch {
        let open = w.out.len();
        w.out.push(b'[');
        w.gap()?;
        let start = w.out.len();
        let elements = w.u.int_in_range(0..=12u8)?;
        let mut messages = Vec::new();
        for i in 0..elements {
            if i > 0 {
                w.out.push(b',');
                w.gap()?;
            }
            if w.u.ratio(3u8, 4)? {
                messages.push(w.message()?);
            } else {
                w.value(1, false)?;
            }
            w.gap()?;
        }
        // Repeating the written elements passes MAX_SALVAGED within a short input.
        let once = w.out[start..].to_vec();
        let mut all = messages.clone();
        if elements > 0 {
            for _ in 1..w.u.int_in_range(1..=8u8)? {
                w.out.push(b',');
                w.out.extend_from_slice(&once);
                all.extend(messages.iter().cloned());
            }
        }
        brackets = Some((open, w.out.len()));
        w.out.push(b']');
        Salvage {
            unseen: all.len() > MAX_SALVAGED,
            envelopes: all.into_iter().take(MAX_SALVAGED).collect(),
        }
    } else {
        Salvage {
            envelopes: vec![w.message()?],
            unseen: false,
        }
    };
    // Bytes after the closing bracket are never read.
    let trailing = w.u.int_in_range(0..=8usize)?.min(w.u.len());
    let trailer = w.u.bytes(trailing)?;
    w.out.extend_from_slice(trailer);
    let line = w.out;
    let mut cuts = vec![line.len() / 2, line.len().saturating_sub(1)];
    for _ in 0..w.u.int_in_range(0..=6u8)? {
        cuts.push(w.u.int_in_range(0..=line.len())?);
    }
    Ok(Case {
        line,
        expected,
        batch,
        brackets,
        cuts,
    })
}

struct Writer<'a, 'u> {
    u: &'u mut Unstructured<'a>,
    out: Vec<u8>,
}

impl Writer<'_, '_> {
    fn gap(&mut self) -> Result<()> {
        let gap = *self.u.choose(GAPS)?;
        self.out.extend_from_slice(gap);
        Ok(())
    }

    fn raw(&mut self, text: &str) {
        self.out.extend_from_slice(text.as_bytes());
    }

    fn text(&mut self) -> Result<String> {
        if self.u.ratio(1u8, 2)? {
            Ok((*self.u.choose(TEXTS)?).to_owned())
        } else {
            let text: String = self.u.arbitrary()?;
            Ok(text.chars().take(24).collect())
        }
    }

    fn name(&mut self) -> Result<String> {
        if self.u.ratio(3u8, 4)? {
            Ok((*self.u.choose(NAMES)?).to_owned())
        } else {
            self.text()
        }
    }

    /// Writes `text` as a JSON string, escaping each character at random where JSON allows.
    fn string(&mut self, text: &str) -> Result<()> {
        self.out.push(b'"');
        for c in text.chars() {
            if c == '"' || c == '\\' || c < ' ' || self.u.ratio(1u8, 4)? {
                self.escape(c)?;
            } else {
                self.out
                    .extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
            }
        }
        self.out.push(b'"');
        Ok(())
    }

    fn escape(&mut self, c: char) -> Result<()> {
        let short = match c {
            '"' => Some(b'"'),
            '\\' => Some(b'\\'),
            '/' => Some(b'/'),
            '\u{8}' => Some(b'b'),
            '\u{c}' => Some(b'f'),
            '\n' => Some(b'n'),
            '\r' => Some(b'r'),
            '\t' => Some(b't'),
            _ => None,
        };
        if let Some(letter) = short
            && self.u.arbitrary::<bool>()?
        {
            self.out.extend_from_slice(&[b'\\', letter]);
            return Ok(());
        }
        let upper: bool = self.u.arbitrary()?;
        for unit in c.encode_utf16(&mut [0; 2]).iter() {
            let escaped = if upper {
                format!("\\u{unit:04X}")
            } else {
                format!("\\u{unit:04x}")
            };
            self.out.extend_from_slice(escaped.as_bytes());
        }
        Ok(())
    }

    /// Writes one value; returns what it reads as when it is an `id` member's value.
    fn value(&mut self, depth: u32, object_ok: bool) -> Result<Option<RequestId>> {
        let last = if depth >= MAX_NEST { 8u8 } else { 11 };
        Ok(match self.u.int_in_range(0..=last)? {
            0 => {
                self.raw("null");
                None
            }
            1 => {
                let flag: bool = self.u.arbitrary()?;
                self.raw(if flag { "true" } else { "false" });
                None
            }
            2 => {
                let n: i64 = self.u.arbitrary()?;
                self.raw(&n.to_string());
                Some(RequestId::Integer(n))
            }
            3 => {
                self.raw("-0");
                Some(RequestId::Integer(0))
            }
            4 => {
                // Past `i64` at either end, or within it.
                let n: i128 = self.u.arbitrary()?;
                self.raw(&n.to_string());
                i64::try_from(n).ok().map(RequestId::Integer)
            }
            5 => {
                let (whole, fraction): (i64, u32) = (self.u.arbitrary()?, self.u.arbitrary()?);
                self.raw(&format!("{whole}.{fraction}"));
                None
            }
            6 => {
                let whole: i64 = self.u.arbitrary()?;
                let marker = *self.u.choose(EXPONENTS)?;
                self.raw(&format!("{whole}{marker}"));
                // Up to twelve digits, so some exceed admission's nine.
                for _ in 0..self.u.int_in_range(1..=12u8)? {
                    let digit = self.u.int_in_range(b'0'..=b'9')?;
                    self.out.push(digit);
                }
                None
            }
            7 => {
                // A leading zero, which JSON forbids.
                let sign = if self.u.arbitrary()? { "-" } else { "" };
                let digit = self.u.int_in_range(0..=9u8)?;
                self.raw(&format!("{sign}0{digit}"));
                None
            }
            8 => {
                let text = self.text()?;
                self.string(&text)?;
                Some(RequestId::Text(text))
            }
            9 => {
                self.array(depth)?;
                None
            }
            10 if object_ok => {
                self.object(depth)?;
                None
            }
            10 => {
                self.array(depth)?;
                None
            }
            _ => {
                self.deep(object_ok)?;
                None
            }
        })
    }

    fn array(&mut self, depth: u32) -> Result<()> {
        self.out.push(b'[');
        self.gap()?;
        for i in 0..self.u.int_in_range(0..=4u8)? {
            if i > 0 {
                self.out.push(b',');
                self.gap()?;
            }
            self.value(depth + 1, true)?;
            self.gap()?;
        }
        self.out.push(b']');
        Ok(())
    }

    /// A nested object: its members are decoys at a depth salvage must not read.
    fn object(&mut self, depth: u32) -> Result<()> {
        self.out.push(b'{');
        self.gap()?;
        for i in 0..self.u.int_in_range(0..=4u8)? {
            if i > 0 {
                self.out.push(b',');
                self.gap()?;
            }
            let name = self.name()?;
            self.string(&name)?;
            self.gap()?;
            self.out.push(b':');
            self.gap()?;
            self.value(depth + 1, true)?;
            self.gap()?;
        }
        self.out.push(b'}');
        Ok(())
    }

    /// Nests up to 200 levels, past admission's ceiling, without recursing.
    fn deep(&mut self, object_ok: bool) -> Result<()> {
        let mut closers = Vec::new();
        for level in 0..self.u.int_in_range(1..=200u8)? {
            if (level > 0 || object_ok) && self.u.arbitrary::<bool>()? {
                self.out.extend_from_slice(b"{\"id\":");
                closers.push(b'}');
            } else {
                self.out.push(b'[');
                closers.push(b']');
            }
        }
        self.out.push(b'1');
        while let Some(closer) = closers.pop() {
            self.out.push(closer);
        }
        Ok(())
    }

    /// Writes one message object; returns the envelope it evidently carries.
    fn message(&mut self) -> Result<Envelope> {
        let (mut id, mut method, mut answer) = (IdEvidence::Absent, false, false);
        self.out.push(b'{');
        self.gap()?;
        for i in 0..self.u.int_in_range(0..=6u8)? {
            if i > 0 {
                self.out.push(b',');
                self.gap()?;
            }
            let name = self.name()?;
            self.string(&name)?;
            self.gap()?;
            self.out.push(b':');
            self.gap()?;
            let reading = self.value(1, true)?;
            self.gap()?;
            match name.as_str() {
                "id" => id = see(id, reading),
                "method" => method = true,
                "result" | "error" => answer = true,
                _ => {}
            }
        }
        self.out.push(b'}');
        let shape = if method {
            Shape::Request
        } else if answer {
            Shape::Answer
        } else {
            Shape::Unknown
        };
        Ok(Envelope {
            id,
            shape,
            complete: true,
        })
    }
}

/// Id evidence after one more `id` member: one usable id whose repeats agree is known,
/// anything else is unusable.
fn see(seen: IdEvidence, reading: Option<RequestId>) -> IdEvidence {
    match (seen, reading) {
        (IdEvidence::Absent, Some(id)) => IdEvidence::Known(id),
        (IdEvidence::Known(seen), Some(id)) if seen == id => IdEvidence::Known(seen),
        _ => IdEvidence::Unusable,
    }
}

/// What admission's tree shows: the object, or each object element of the array.
fn of_tree(tree: &Value) -> Salvage {
    match tree {
        Value::Object(_) => Salvage {
            envelopes: vec![Envelope::of_value(tree)],
            unseen: false,
        },
        Value::Array(elements) => {
            let messages: Vec<&Value> = elements.iter().filter(|e| e.is_object()).collect();
            Salvage {
                envelopes: messages
                    .iter()
                    .take(MAX_SALVAGED)
                    .map(|message| Envelope::of_value(message))
                    .collect(),
                unseen: messages.len() > MAX_SALVAGED,
            }
        }
        _ => Salvage::default(),
    }
}

/// Bounds that hold for any bytes.
fn check_bounds(line: &[u8], salvaged: &Salvage) {
    assert!(
        salvaged.envelopes.len() <= MAX_SALVAGED,
        "salvage keeps at most MAX_SALVAGED messages"
    );
    match line.iter().copied().find(|b| !b.is_ascii_whitespace()) {
        Some(b'{') => {
            assert_eq!(salvaged.envelopes.len(), 1, "an object line is one message");
            assert!(!salvaged.unseen, "one object is all there is");
        }
        Some(b'[') => {}
        _ => assert_eq!(
            *salvaged,
            Salvage::default(),
            "a line that is not JSON-RPC settles nothing"
        ),
    }
}

/// Laws relating the salvage of `prefix` to the salvage of its whole line.
fn check_prefix(prefix: &[u8], whole: &Salvage, admissible: bool, cut_batch: bool) {
    let part = salvage(prefix);
    check_bounds(prefix, &part);
    if cut_batch || (whole.unseen && prefix.iter().any(|b| !b.is_ascii_whitespace())) {
        assert!(
            part.unseen,
            "a batch cut before its closing bracket reports that more may follow"
        );
    }
    assert!(
        part.envelopes.len() <= whole.envelopes.len(),
        "a prefix shows no message its line lacks"
    );
    let Some((last, closed)) = part.envelopes.split_last() else {
        return;
    };
    assert_eq!(
        closed,
        &whole.envelopes[..closed.len()],
        "a message closed within the prefix reads as in the whole line"
    );
    let full = &whole.envelopes[closed.len()];
    if last.complete {
        assert_eq!(
            last, full,
            "a message complete within the prefix reads as in the whole line"
        );
    }
    match &last.id {
        IdEvidence::Known(id) if admissible => assert_eq!(
            full.id,
            IdEvidence::Known(id.clone()),
            "a prefix of an admissible line claims only the line's own id"
        ),
        IdEvidence::Known(id) => assert!(
            full.id == IdEvidence::Known(id.clone()) || full.id == IdEvidence::Unusable,
            "a prefix never claims an id its line contradicts"
        ),
        IdEvidence::Unusable => assert_ne!(
            full.id,
            IdEvidence::Absent,
            "an id member seen in a prefix is in the line"
        ),
        IdEvidence::Absent => {}
    }
    match last.shape {
        Shape::Request => assert_eq!(
            full.shape,
            Shape::Request,
            "a method seen in a prefix is in the line"
        ),
        Shape::Answer => assert_ne!(
            full.shape,
            Shape::Unknown,
            "a result or error seen in a prefix is in the line"
        ),
        Shape::Unknown => {}
    }
}
