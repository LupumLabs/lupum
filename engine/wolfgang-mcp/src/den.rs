//! Den: sealed results the client holds only by reference.
//!
//! Invariants:
//! - A reference is `spoor:<nonce>:<n>`: the nonce is per process and `n` is never reused, so
//!   a reference minted by another wrapper, an earlier process, or a literal in some document
//!   resolves to nothing rather than to the wrong value.
//! - Each entry keeps two labels. The *static* label (the tool's declared emission) is all the
//!   client may learn without unsealing; the *full* label adds everything the content implied
//!   and is what the trail rises by when the content is used or revealed.
//! - What the den keeps never depends on content. Eviction is by count alone (oldest first),
//!   and each entry has the same byte allowance (`max_bytes / max_entries`); an outcome over
//!   it is kept as [`Sealed::TooLarge`] with its full label, so liveness, listing, and eviction
//!   reveal nothing about size or about whether content was withheld.
//! - Outcomes and tool names are kept as compact boxed text (no spare capacity), which makes
//!   the bytes charged against the allowance the bytes actually retained. Every allowance is at
//!   least [`MIN_ENTRY_BYTES`], so even a [`Sealed::TooLarge`] entry's bookkeeping fits it.

use std::collections::VecDeque;

use core::fmt;

use serde_json::Value;
use wolves::Spoor;

/// Default number of sealed entries kept.
pub const DEFAULT_DEN_ENTRIES: usize = 64;
/// Default bytes of sealed content kept (16 MiB).
pub const DEFAULT_DEN_BYTES: usize = 16 * 1024 * 1024;
/// Smallest per-entry allowance: room for an entry's bookkeeping and its tool name.
pub const MIN_ENTRY_BYTES: usize = 4096;

const PREFIX: &str = "spoor:";

/// A reference to a sealed entry.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SealRef {
    nonce: u64,
    serial: u64,
}

impl SealRef {
    /// Parses `spoor:<16 lowercase hex>:<decimal>`; anything else is not a reference.
    pub fn parse(text: &str) -> Option<Self> {
        let rest = text.strip_prefix(PREFIX)?;
        let (nonce, serial) = rest.split_once(':')?;
        let canonical_nonce = nonce.len() == 16
            && nonce
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
        let canonical_serial = !serial.is_empty()
            && serial.bytes().all(|b| b.is_ascii_digit())
            && (serial == "0" || !serial.starts_with('0'));
        if !(canonical_nonce && canonical_serial) {
            return None;
        }
        Some(Self {
            nonce: u64::from_str_radix(nonce, 16).ok()?,
            serial: serial.parse().ok()?,
        })
    }
}

impl fmt::Display for SealRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{PREFIX}{:016x}:{}", self.nonce, self.serial)
    }
}

/// What a sealed call produced.
#[derive(Clone, Debug, PartialEq)]
pub enum Sealed {
    /// A result; `text` is set when every content block was text, which makes it
    /// substitutable into another call's string argument.
    Result {
        /// The inspected, masked result as it would have been revealed, serialized.
        result: Box<str>,
        /// Text blocks joined by newlines, when the result was text only.
        text: Option<Box<str>>,
    },
    /// The server answered with a JSON-RPC error (inspected and masked).
    Error {
        /// The error object as it would have been revealed, serialized.
        error: Box<str>,
    },
    /// Inspection blocked the content; it is never revealed or substituted.
    Withheld,
    /// The outcome exceeded the per-entry allowance; only its label is kept.
    TooLarge,
}

impl Sealed {
    /// Seals a result, keeping it as compact text.
    pub fn result(result: &Value, text: Option<String>) -> Self {
        Self::Result {
            result: compact(result),
            text: text.map(String::into_boxed_str),
        }
    }

    /// Seals a JSON-RPC error object, keeping it as compact text.
    pub fn error(error: &Value) -> Self {
        Self::Error {
            error: compact(error),
        }
    }

    /// Bytes of serialized payload retained by this sealed outcome.
    pub fn retained_bytes(&self) -> usize {
        match self {
            Self::Result { result, text } => result.len() + text.as_ref().map_or(0, |t| t.len()),
            Self::Error { error } => error.len(),
            Self::Withheld | Self::TooLarge => 0,
        }
    }
}

fn compact(value: &Value) -> Box<str> {
    // A tree of `Value`s always serializes.
    serde_json::to_string(value)
        .unwrap_or_default()
        .into_boxed_str()
}

/// Fixed bytes charged per entry for its bookkeeping, on top of its payload.
pub(crate) const ENTRY_OVERHEAD: usize = 128;

/// One sealed entry.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    /// Tool that produced it (a validated name, at most 128 bytes).
    pub tool: Box<str>,
    /// The tool's declared emission: all the client learns without unsealing.
    pub static_label: Spoor,
    /// Emission joined with everything the content and the call implied.
    pub label: Spoor,
    /// The sealed outcome.
    pub sealed: Sealed,
}

impl Entry {
    fn bytes(&self) -> usize {
        self.sealed.retained_bytes() + self.tool.len() + ENTRY_OVERHEAD
    }
}

/// Bounded store of sealed entries.
#[derive(Debug)]
pub struct Den {
    nonce: u64,
    next: u64,
    entries: VecDeque<(u64, Entry)>,
    max_entries: usize,
    entry_bytes: usize,
}

impl Den {
    /// Creates an empty den whose references carry `nonce`, holding at most `max_entries`
    /// entries of at most `max(max_bytes / max_entries, MIN_ENTRY_BYTES)` bytes each.
    pub fn new(nonce: u64, max_entries: usize, max_bytes: usize) -> Self {
        let max_entries = max_entries.max(1);
        Self {
            nonce,
            next: 0,
            entries: VecDeque::new(),
            max_entries,
            entry_bytes: (max_bytes / max_entries).max(MIN_ENTRY_BYTES),
        }
    }

    /// Maximum retained bytes allowed for one entry (payload + tool name + bookkeeping).
    pub fn entry_bytes(&self) -> usize {
        self.entry_bytes
    }

    /// Seals `entry`, evicting the oldest entry when full.
    pub fn seal(&mut self, mut entry: Entry) -> SealRef {
        let serial = self.next;
        self.next += 1;
        if entry.tool.len() > wolves::MAX_TOOL_NAME_BYTES {
            entry.tool = "unknown".into();
        }
        if entry.bytes() > self.entry_bytes {
            entry.sealed = Sealed::TooLarge;
        }
        if self.entries.len() >= self.max_entries {
            self.entries.pop_front();
        }
        self.entries.push_back((serial, entry));
        SealRef {
            nonce: self.nonce,
            serial,
        }
    }

    /// Looks up a reference minted by this den and not yet evicted.
    pub fn get(&self, reference: SealRef) -> Option<&Entry> {
        if reference.nonce != self.nonce {
            return None;
        }
        let index = self
            .entries
            .binary_search_by_key(&reference.serial, |(serial, _)| *serial)
            .ok()?;
        self.entries.get(index).map(|(_, entry)| entry)
    }

    /// Live references with their entries, oldest first.
    pub fn iter(&self) -> impl Iterator<Item = (SealRef, &Entry)> {
        self.entries.iter().map(|(serial, entry)| {
            (
                SealRef {
                    nonce: self.nonce,
                    serial: *serial,
                },
                entry,
            )
        })
    }

    /// Number of live entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when nothing is sealed.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Private steps opened to [`crate::fuzz_harness`]; built only for fuzzing and tests.
#[cfg(any(test, fuzzing))]
pub(crate) mod fuzz_door {
    use super::Entry;

    /// Bytes the den charges `entry` against its allowance.
    pub fn entry_bytes(entry: &Entry) -> usize {
        entry.bytes()
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;

    use super::*;

    fn entry(tool: &str, text: &str) -> Entry {
        Entry {
            tool: tool.into(),
            static_label: Spoor::PRISTINE,
            label: Spoor::PRISTINE,
            sealed: Sealed::result(
                &json!({"content": [{"type": "text", "text": text}]}),
                Some(text.into()),
            ),
        }
    }

    #[test]
    fn references_are_canonical_and_namespaced_by_nonce() {
        let mut den = Den::new(0xfeed, 8, DEFAULT_DEN_BYTES);
        let first = den.seal(entry("read", "a"));
        assert_eq!(first.to_string(), "spoor:000000000000feed:0");
        assert_eq!(SealRef::parse(&first.to_string()), Some(first));
        assert!(den.get(first).is_some());

        let foreign = SealRef::parse("spoor:000000000000beef:0").unwrap();
        assert!(den.get(foreign).is_none());
        for not_a_ref in [
            "spoor:feed:0",
            "spoor:000000000000FEED:0",
            "spoor:000000000000feed:00",
            "spoor:000000000000feed:-1",
            "spoor:000000000000feed:",
            "spoor:000000000000feed:1 ",
            "SPOOR:000000000000feed:0",
        ] {
            assert_eq!(SealRef::parse(not_a_ref), None, "{not_a_ref}");
        }
    }

    #[test]
    fn eviction_is_by_count_and_oversized_outcomes_keep_only_their_label() {
        let mut den = Den::new(1, 2, DEFAULT_DEN_BYTES);
        let a = den.seal(entry("t", "a"));
        let b = den.seal(entry("t", "b"));
        let c = den.seal(entry("t", "c"));
        assert!(den.get(a).is_none());
        assert!(den.get(b).is_some() && den.get(c).is_some());
        assert_eq!(den.len(), 2);

        // The allowance never falls below MIN_ENTRY_BYTES, whatever the others hold.
        let mut tight = Den::new(1, 4, 1000);
        let small = tight.seal(entry("t", "x"));
        let mut big = entry("t", &"y".repeat(MIN_ENTRY_BYTES));
        big.label = Spoor::new(
            wolves::DataClassification::Restricted,
            wolves::Integrity::Untrusted,
            wolves::SourceSet::EMPTY,
        );
        let big = tight.seal(big);
        assert!(
            tight.get(small).is_some(),
            "an oversized seal evicts nothing"
        );
        let kept = tight.get(big).unwrap();
        assert_eq!(kept.sealed, Sealed::TooLarge);
        assert_eq!(
            kept.label.confidentiality(),
            wolves::DataClassification::Restricted
        );
    }

    proptest! {
        #[test]
        fn liveness_depends_only_on_how_many_were_sealed(
            sizes in proptest::collection::vec(0usize..3 * MIN_ENTRY_BYTES, 1..40)
        ) {
            let mut den = Den::new(7, 5, 5 * MIN_ENTRY_BYTES);
            let mut refs = Vec::new();
            let mut seen = std::collections::BTreeSet::new();
            for size in sizes {
                let reference = den.seal(entry("t", &"x".repeat(size)));
                prop_assert!(seen.insert(reference.to_string()));
                refs.push(reference);
                prop_assert!(den.len() <= 5);
                let live: Vec<bool> = refs.iter().map(|r| den.get(*r).is_some()).collect();
                let expected: Vec<bool> =
                    (0..refs.len()).map(|i| i + 5 >= refs.len()).collect();
                prop_assert_eq!(live, expected);
            }
        }
    }
}
