#![cfg_attr(fuzzing, no_main)]

//! Structure-aware fuzzing of `strict::parse` on documents whose verdict is known. A
//! generated tree (keys from a colliding pool with reserved and near-reserved names, lone
//! UTF-16 surrogates, numbers up to 44 digits with exponents across the nine-digit limit) is
//! spelled twice with independent whitespace, escapes, key order, and spellings of the same
//! number values, then once more with one number's value changed. A reference walk in
//! document order predicts each spelling's verdict under limits drawn from the input.
//!
//! Invariants asserted:
//! * `strict::parse` returns exactly the reference verdict: the first violation in document
//!   order (node budget, depth, unpaired surrogate, reserved key, duplicate key after
//!   unescaping, a nonzero number whose power of ten needs more than nine digits, however it is
//!   spelled), or else the spelled tree;
//! * serde_json (`arbitrary_precision`) reads every admitted spelling as the same tree;
//! * admitted spellings of one tree share canonical bytes and digest: key order, escapes,
//!   whitespace, and the spelling of equal numbers never matter;
//! * changing one number's value always changes the canonical bytes.

use std::iter::repeat_n;

use arbitrary::Unstructured;
use serde_json::{Map, Value};
use wolfgang_mcp::canon::{Digest, canonical_bytes};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH, MAX_EXPONENT_DIGITS, StrictError};

/// Deepest generated container nesting, far below serde_json's 127.
const TREE_DEPTH: usize = 6;
/// serde_json's private namespace, refused by strict as a key prefix.
const RESERVED: &str = "$serde_json::private::";
/// A small pool, so keys collide, with reserved and near-reserved names.
const KEYS: &[&str] = &[
    "a",
    "b",
    "A",
    "",
    "type",
    "text",
    "é",
    "😀",
    "\u{0}",
    "a\"b",
    "$serde_json::private::Number",
    "$serde_json::private::RawValue",
    "$serde_json::private:",
    "$serde_json::privat",
    " $serde_json::private::",
];
/// Every escaping class: quote, backslash, solidus, short escapes, control bytes, DEL,
/// multi-byte and supplementary characters.
const CHARS: &[char] = &[
    'a',
    'Z',
    '$',
    ':',
    '"',
    '\\',
    '/',
    '\u{8}',
    '\u{c}',
    '\n',
    '\r',
    '\t',
    '\u{0}',
    '\u{1f}',
    '\u{7f}',
    'é',
    '€',
    '\u{ffff}',
    '😀',
    '\u{10ffff}',
];

/// A string piece: a character, or a UTF-16 surrogate written alone as `\uXXXX`.
#[derive(Clone, Copy)]
enum Piece {
    Char(char),
    Surrogate(u16),
}

/// The number `(-1)^negative * digits * 10^power`; `digits` has no leading zero and is empty
/// for zero.
#[derive(Clone)]
struct Num {
    negative: bool,
    digits: String,
    power: i64,
}

#[derive(Clone)]
enum Node {
    Null,
    Bool(bool),
    Number(Num),
    String(Vec<Piece>),
    Array(Vec<Node>),
    Object(Vec<(Vec<Piece>, Node)>),
}

/// True about once in `n + 1`, and false once the input runs out.
fn rarely(u: &mut Unstructured, n: u8) -> arbitrary::Result<bool> {
    Ok(u.int_in_range(0..=n)? == n)
}

fn pieces(u: &mut Unstructured, base: &str, extra: usize) -> arbitrary::Result<Vec<Piece>> {
    let mut pieces: Vec<Piece> = base.chars().map(Piece::Char).collect();
    for _ in 0..u.int_in_range(0..=extra)? {
        pieces.push(if rarely(u, 7)? {
            Piece::Surrogate(u.int_in_range(0xD800..=0xDFFF_u16)?)
        } else if rarely(u, 3)? {
            Piece::Char(u.arbitrary()?)
        } else {
            Piece::Char(*u.choose(CHARS)?)
        });
    }
    Ok(pieces)
}

fn key(u: &mut Unstructured) -> arbitrary::Result<Vec<Piece>> {
    let base = *u.choose(KEYS)?;
    let extra = if rarely(u, 3)? { 2 } else { 0 };
    pieces(u, base, extra)
}

fn num(u: &mut Unstructured) -> arbitrary::Result<Num> {
    let negative = u.arbitrary()?;
    let mut digits = String::new();
    for at in 0..u.int_in_range(0..=44_usize)? {
        digits.push(char::from(b'0' + u.int_in_range(u8::from(at == 0)..=9)?));
    }
    // Small powers cross the 40-digit plain boundary; large ones the nine-digit exponent limit.
    let power = if rarely(u, 3)? {
        *u.choose(&[999_999_999_i64, -999_999_999, 1_000_000_000, -1_000_000_000])?
            + u.int_in_range(-3..=3_i64)?
    } else {
        u.int_in_range(-45..=45_i64)?
    };
    Ok(Num {
        negative,
        digits,
        power,
    })
}

fn node(u: &mut Unstructured, depth: usize) -> arbitrary::Result<Node> {
    let kinds: u8 = if depth < TREE_DEPTH { 5 } else { 3 };
    Ok(match u.int_in_range(0..=kinds)? {
        0 => Node::Null,
        1 => Node::Bool(u.arbitrary()?),
        2 => Node::Number(num(u)?),
        3 => Node::String(pieces(u, "", 4)?),
        4 => {
            let len = u.int_in_range(0..=4_usize)?;
            Node::Array(
                (0..len)
                    .map(|_| node(u, depth + 1))
                    .collect::<arbitrary::Result<_>>()?,
            )
        }
        _ => {
            let len = u.int_in_range(0..=4_usize)?;
            Node::Object(
                (0..len)
                    .map(|_| Ok((key(u)?, node(u, depth + 1)?)))
                    .collect::<arbitrary::Result<_>>()?,
            )
        }
    })
}

/// Whether strict admits `num`: zero, or a power of ten (trailing zeros counted) of at most
/// nine digits, whatever the spelling.
fn admissible(num: &Num) -> bool {
    let trailing = num.digits.len() - num.digits.trim_end_matches('0').len();
    let power = num.power + i64::try_from(trailing).unwrap();
    num.digits.is_empty() || power.unsigned_abs() < 10_u64.pow(MAX_EXPONENT_DIGITS as u32)
}

/// One spelling of a tree and the verdict strict must reach on it. Strict stops at its first
/// violation in document order, so only the first one recorded counts.
struct Spelling<'s, 'a> {
    u: &'s mut Unstructured<'a>,
    out: Vec<u8>,
    limits: JsonLimits,
    nodes: usize,
    first: Option<StrictError>,
}

impl Spelling<'_, '_> {
    fn fail(&mut self, error: StrictError) {
        self.first.get_or_insert(error);
    }

    fn space(&mut self) -> arbitrary::Result<()> {
        for _ in 0..self.u.int_in_range(0..=2_u8)? {
            let byte = *self.u.choose(&b" \t\n\r"[..])?;
            self.out.push(byte);
        }
        Ok(())
    }

    fn hex(&mut self, unit: u16) -> arbitrary::Result<()> {
        let escape = if self.u.arbitrary()? {
            format!("\\u{unit:04X}")
        } else {
            format!("\\u{unit:04x}")
        };
        self.out.extend_from_slice(escape.as_bytes());
        Ok(())
    }

    fn char(&mut self, c: char) -> arbitrary::Result<()> {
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
        let raw = c >= ' ' && c != '"' && c != '\\';
        match (self.u.int_in_range(0..=2_u8)?, short) {
            (0, _) if raw => {
                let mut buffer = [0; 4];
                self.out
                    .extend_from_slice(c.encode_utf8(&mut buffer).as_bytes());
            }
            (1, Some(letter)) => self.out.extend_from_slice(&[b'\\', letter]),
            _ => {
                let mut units = [0; 2];
                for &unit in c.encode_utf16(&mut units).iter() {
                    self.hex(unit)?;
                }
            }
        }
        Ok(())
    }

    /// Spells `pieces`; returns the decoded text, or `None` when a surrogate is unpaired (a
    /// high surrogate pairs only with a low one in the very next escape).
    fn string(&mut self, pieces: &[Piece]) -> arbitrary::Result<Option<String>> {
        self.out.push(b'"');
        let mut decoded = Some(String::new());
        let mut at = 0;
        while at < pieces.len() {
            match pieces[at] {
                Piece::Char(c) => {
                    self.char(c)?;
                    if let Some(text) = &mut decoded {
                        text.push(c);
                    }
                }
                Piece::Surrogate(unit) => {
                    self.hex(unit)?;
                    match pieces.get(at + 1) {
                        Some(&Piece::Surrogate(low))
                            if (0xD800..=0xDBFF).contains(&unit)
                                && (0xDC00..=0xDFFF).contains(&low) =>
                        {
                            self.hex(low)?;
                            at += 1;
                            let code = 0x10000
                                + ((u32::from(unit) - 0xD800) << 10)
                                + (u32::from(low) - 0xDC00);
                            if let Some(text) = &mut decoded {
                                text.push(
                                    char::from_u32(code)
                                        .expect("a surrogate pair is a scalar value"),
                                );
                            }
                        }
                        _ => decoded = None,
                    }
                }
            }
            at += 1;
        }
        self.out.push(b'"');
        Ok(decoded)
    }

    /// One JSON spelling of `num`'s exact value.
    fn number(&mut self, num: &Num) -> arbitrary::Result<String> {
        let mut text = String::new();
        if num.negative {
            text.push('-');
        }
        let exponent = if num.digits.is_empty() {
            text.push('0');
            let zeros = self.u.int_in_range(0..=2_usize)?;
            if zeros > 0 {
                text.push('.');
                text.extend(repeat_n('0', zeros));
            }
            num.power
        } else {
            let padding = self.u.int_in_range(0..=3_usize)?;
            let padded = format!("{}{}", num.digits, "0".repeat(padding));
            let fraction = self.u.int_in_range(0..=padded.len() + 2)?;
            if fraction < padded.len() {
                let (whole, part) = padded.split_at(padded.len() - fraction);
                text.push_str(whole);
                if !part.is_empty() {
                    text.push('.');
                    text.push_str(part);
                }
            } else {
                text.push_str("0.");
                text.extend(repeat_n('0', fraction - padded.len()));
                text.push_str(&padded);
            }
            // padded * 10^-fraction * 10^exponent == digits * 10^power
            num.power - i64::try_from(padding).unwrap() + i64::try_from(fraction).unwrap()
        };
        if exponent != 0 || self.u.arbitrary()? {
            text.push(if self.u.arbitrary()? { 'E' } else { 'e' });
            if exponent < 0 {
                text.push('-');
            } else if self.u.arbitrary()? {
                text.push('+');
            }
            text.extend(repeat_n('0', self.u.int_in_range(0..=2_usize)?));
            text.push_str(&exponent.unsigned_abs().to_string());
        }
        Ok(text)
    }

    /// Spells `node` at container depth `depth`; returns the tree strict must build.
    fn value(&mut self, node: &Node, depth: usize) -> arbitrary::Result<Value> {
        // Strict charges the node budget once a value starts, before it reads the rest.
        self.nodes += 1;
        if self.nodes > self.limits.max_nodes {
            self.fail(StrictError::TooManyNodes);
        }
        Ok(match node {
            Node::Null => {
                self.out.extend_from_slice(b"null");
                Value::Null
            }
            Node::Bool(flag) => {
                self.out
                    .extend_from_slice(if *flag { &b"true"[..] } else { &b"false"[..] });
                Value::Bool(*flag)
            }
            Node::Number(num) => {
                let text = self.number(num)?;
                if !admissible(num) {
                    self.fail(StrictError::NumberOutOfRange);
                }
                self.out.extend_from_slice(text.as_bytes());
                Value::Number(text.parse().expect("every spelling is JSON number grammar"))
            }
            Node::String(pieces) => match self.string(pieces)? {
                Some(text) => Value::String(text),
                None => {
                    self.fail(StrictError::Malformed);
                    Value::Null
                }
            },
            Node::Array(items) => {
                if depth > self.limits.max_depth {
                    self.fail(StrictError::TooDeep);
                }
                self.out.push(b'[');
                self.space()?;
                let mut values = Vec::new();
                for (at, item) in items.iter().enumerate() {
                    if at > 0 {
                        self.out.push(b',');
                        self.space()?;
                    }
                    values.push(self.value(item, depth + 1)?);
                    self.space()?;
                }
                self.out.push(b']');
                Value::Array(values)
            }
            Node::Object(entries) => {
                if depth > self.limits.max_depth {
                    self.fail(StrictError::TooDeep);
                }
                // Key order is part of the spelling: rotated, and maybe reversed.
                let mut order: Vec<&(Vec<Piece>, Node)> = entries.iter().collect();
                if !order.is_empty() {
                    let turn = self.u.int_in_range(0..=order.len() - 1)?;
                    order.rotate_left(turn);
                }
                if self.u.arbitrary()? {
                    order.reverse();
                }
                self.out.push(b'{');
                self.space()?;
                let mut map = Map::new();
                for (at, (key, item)) in order.into_iter().enumerate() {
                    if at > 0 {
                        self.out.push(b',');
                        self.space()?;
                    }
                    // Strict decodes the key, then checks the reserved prefix, then repeats.
                    let key = self.string(key)?;
                    match &key {
                        None => self.fail(StrictError::Malformed),
                        Some(text) if text.starts_with(RESERVED) => {
                            self.fail(StrictError::ReservedKey)
                        }
                        Some(text) if map.contains_key(text) => {
                            self.fail(StrictError::DuplicateKey)
                        }
                        Some(_) => {}
                    }
                    self.space()?;
                    self.out.push(b':');
                    self.space()?;
                    let value = self.value(item, depth + 1)?;
                    if let Some(text) = key {
                        map.insert(text, value);
                    }
                    self.space()?;
                }
                self.out.push(b'}');
                Value::Object(map)
            }
        })
    }
}

/// Spells `tree` and predicts strict's verdict on the spelling under `limits`.
fn spell(
    tree: &Node,
    limits: JsonLimits,
    u: &mut Unstructured,
) -> arbitrary::Result<(Vec<u8>, Result<Value, StrictError>)> {
    let mut spelling = Spelling {
        u,
        out: Vec::new(),
        // Strict never nests deeper than `MAX_DEPTH`, whatever the caller asks.
        limits: JsonLimits {
            max_depth: limits.max_depth.min(MAX_DEPTH),
            ..limits
        },
        nodes: 0,
        first: None,
    };
    spelling.space()?;
    let value = spelling.value(tree, 1)?;
    spelling.space()?;
    let verdict = match spelling.first {
        Some(error) => Err(error),
        None => Ok(value),
    };
    Ok((spelling.out, verdict))
}

/// Checks one spelling against its predicted verdict; returns the admitted tree.
fn admit(bytes: &[u8], limits: JsonLimits, expected: Result<Value, StrictError>) -> Option<Value> {
    let verdict = strict::parse(bytes, limits);
    assert_eq!(
        verdict, expected,
        "strict stops at the first violation in document order and otherwise builds the spelled tree"
    );
    let value = verdict.ok()?;
    assert_eq!(
        serde_json::from_slice::<Value>(bytes).ok().as_ref(),
        Some(&value),
        "serde_json reads an admitted spelling as the same tree"
    );
    Some(value)
}

/// The tree with its first number changed in value.
fn perturbed(tree: &Node) -> Option<Node> {
    let mut changed = tree.clone();
    bump(&mut changed).then_some(changed)
}

fn bump(node: &mut Node) -> bool {
    match node {
        Node::Number(num) => {
            if num.digits.is_empty() {
                num.digits.push('1');
            } else {
                num.power += 1;
            }
            true
        }
        Node::Array(items) => items.iter_mut().any(bump),
        Node::Object(entries) => entries.iter_mut().any(|(_, item)| bump(item)),
        _ => false,
    }
}

fn run(data: &[u8]) -> arbitrary::Result<()> {
    let mut u = Unstructured::new(data);
    let tree = node(&mut u, 0)?;
    let limits = match u.int_in_range(0..=3_u8)? {
        0 => JsonLimits::DEFAULT,
        1 => JsonLimits {
            max_depth: usize::MAX,
            max_nodes: usize::MAX,
        },
        _ => JsonLimits {
            max_depth: u.int_in_range(0..=TREE_DEPTH + 1)?,
            max_nodes: u.int_in_range(0..=64_usize)?,
        },
    };
    let (bytes, expected) = spell(&tree, limits, &mut u)?;
    let first = admit(&bytes, limits, expected);
    let (bytes, expected) = spell(&tree, limits, &mut u)?;
    let second = admit(&bytes, limits, expected);
    if let (Some(first), Some(second)) = (&first, &second) {
        assert_eq!(
            canonical_bytes(first),
            canonical_bytes(second),
            "spellings of one tree share canonical bytes"
        );
        assert_eq!(
            Digest::of_value(first),
            Digest::of_value(second),
            "spellings of one tree share a digest"
        );
    }
    if let (Some(first), Some(changed)) = (&first, perturbed(&tree)) {
        let (bytes, expected) = spell(&changed, limits, &mut u)?;
        if let Some(other) = admit(&bytes, limits, expected) {
            assert_ne!(
                canonical_bytes(first),
                canonical_bytes(&other),
                "a tree with one number's value changed never shares canonical bytes"
            );
        }
    }
    Ok(())
}

pub fn oracle(data: &[u8]) {
    let _ = run(data);
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
