#![cfg_attr(fuzzing, no_main)]

//! Fuzz target for `frame::salvage` and `frame::recover_id` over raw line bytes, checked
//! against the strict admission path they stand in for.
//!
//! The firewall settles pending requests from what `salvage` reads off a refused line, and off
//! an oversized line's head, while a refused batch element is read by `Envelope::of_value`. The
//! lenient reader must therefore read an admissible line exactly as admission does, and a cut
//! must never change an id it reports.
//!
//! Invariants asserted on every input:
//! * at most `MAX_SALVAGED` envelopes; none for a line opening with neither `{` nor `[`;
//!   exactly one, never `unseen`, for a line opening with `{`;
//! * on a line strict admission parses, `salvage` equals `Envelope::of_value` over the tree
//!   (the object, or each object element of the array up to `MAX_SALVAGED`, `unseen` past
//!   it), and `recover_id` is the object's known id;
//! * on a line `read_line` admits, its one envelope agrees with the classified `FrameKind`; on
//!   each batch element, `of_value` agrees with `Frame::from_value`, and an id admission
//!   refuses is never a known id;
//! * on every prefix, `salvage` shows nothing the whole line lacks: messages closed within the
//!   prefix read identically, a known id is the line's own (or the line's is unusable, where
//!   the line is inadmissible: repeated or malformed past the cut), and shapes only grow;
//! * a cut batch reports `unseen`: every cut inside an admitted batch (past its opening
//!   bracket, before its last non-blank byte), and every cut of a line that reports it whole.

use serde_json::Value;
use wolfgang_mcp::frame::{
    Envelope, Frame, FrameError, FrameKind, FrameLimits, IdEvidence, Inbound, MAX_SALVAGED,
    Salvage, Shape, read_line, recover_id, salvage,
};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH};

/// Admission's grammar with its budgets opened, so only the grammar decides.
const OPEN: JsonLimits = JsonLimits {
    max_depth: MAX_DEPTH,
    max_nodes: usize::MAX,
};
/// Lines up to this long are cut at every byte.
const EVERY_CUT: usize = 256;
/// Longer lines are cut at about this many evenly spaced bytes.
const SPACED_CUTS: usize = 64;

pub fn oracle(line: &[u8]) {
    let whole = salvage(line);
    check_bounds(line, &whole);

    let tree = strict::parse(line, OPEN).ok();
    if let Some(tree) = &tree {
        assert_eq!(
            whole,
            of_tree(tree),
            "salvage reads an admissible line as admission does"
        );
        let known = match tree {
            Value::Object(_) => Envelope::of_value(tree).id.known(),
            _ => None,
        };
        assert_eq!(
            recover_id(line),
            known,
            "recover_id is the admitted object's id"
        );
    }

    match read_line(line, FrameLimits::DEFAULT) {
        Ok(Inbound::Frame(frame)) => {
            let tree = tree
                .as_ref()
                .expect("read_line admits only what strict admits");
            assert_eq!(
                whole.envelopes,
                [of_kind(frame.kind(), tree)],
                "salvage agrees with the frame admission classified"
            );
        }
        Ok(Inbound::Batch(elements)) => {
            assert!(!elements.is_empty(), "an empty batch is refused");
            for element in elements {
                let envelope = Envelope::of_value(&element);
                let shown = element.clone();
                match Frame::from_value(element) {
                    Ok(frame) => assert_eq!(
                        envelope,
                        of_kind(frame.kind(), &shown),
                        "of_value agrees with the element admission classified"
                    ),
                    Err(FrameError::InvalidId) => assert!(
                        !matches!(envelope.id, IdEvidence::Known(_)),
                        "an id admission refuses is never a known id"
                    ),
                    Err(_) => {}
                }
            }
        }
        Err(_) => {}
    }

    // An admitted batch closes at its last non-blank byte, so every cut inside it is open.
    let batch = match &tree {
        Some(Value::Array(_)) => line
            .iter()
            .position(|b| !b.is_ascii_whitespace())
            .zip(line.iter().rposition(|b| !b.is_ascii_whitespace())),
        _ => None,
    };
    let step = if line.len() <= EVERY_CUT {
        1
    } else {
        line.len() / SPACED_CUTS
    };
    for cut in (0..line.len()).step_by(step) {
        check_prefix(&line[..cut], &whole, tree.is_some(), inside(batch, cut));
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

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

/// The envelope a classified frame implies; `tree` is its admitted value.
fn of_kind(kind: &FrameKind, tree: &Value) -> Envelope {
    let (id, shape) = match kind {
        FrameKind::Request { id, .. } => (IdEvidence::Known(id.clone()), Shape::Request),
        FrameKind::Notification { .. } => (IdEvidence::Absent, Shape::Request),
        FrameKind::Response { id } | FrameKind::Failure { id: Some(id) } => {
            (IdEvidence::Known(id.clone()), Shape::Answer)
        }
        // An idless failure omits `id` or carries `null`, which names no request.
        FrameKind::Failure { id: None } if tree.get("id").is_some() => {
            (IdEvidence::Unusable, Shape::Answer)
        }
        FrameKind::Failure { id: None } => (IdEvidence::Absent, Shape::Answer),
    };
    Envelope {
        id,
        shape,
        complete: true,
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

/// Whether a cut lies past a batch's opening bracket and before its closing one.
fn inside(batch: Option<(usize, usize)>, cut: usize) -> bool {
    batch.is_some_and(|(open, close)| open < cut && cut <= close)
}

/// Laws relating the salvage of `prefix` to the salvage of its whole line. `cut_batch` says the
/// prefix ends inside a batch whose closing bracket is known.
fn check_prefix(prefix: &[u8], whole: &Salvage, admissible: bool, cut_batch: bool) {
    let part = salvage(prefix);
    check_bounds(prefix, &part);
    if cut_batch || (whole.unseen && prefix.iter().any(|b| !b.is_ascii_whitespace())) {
        assert!(part.unseen, "a cut batch reports that more may follow");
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
