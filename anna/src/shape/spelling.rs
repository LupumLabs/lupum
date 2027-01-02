//! Fixed compact JSON spellings. A cut inside a key is already a match.

use crate::json::{Foreign, Rest};
use crate::prefix::Stop;

fn strip<'a>(word: &[u8], bytes: &'a [u8]) -> Result<&'a [u8], Stop> {
    if bytes.len() < word.len() {
        return if &word[..bytes.len()] == bytes {
            Err(Stop::Cut)
        } else {
            Err(Stop::Foreign)
        };
    }
    if &bytes[..word.len()] == word {
        Ok(&bytes[word.len()..])
    } else {
        Err(Stop::Foreign)
    }
}

fn reply(result: Result<&[u8], Stop>) -> Rest<'_> {
    match result {
        Ok(rest) => Ok(Some(rest)),
        Err(Stop::Cut) => Ok(None),
        Err(Stop::Foreign) => Err(Foreign),
    }
}

pub(super) fn word<'a>(word: &[u8], bytes: &'a [u8]) -> Rest<'a> {
    reply(strip(word, bytes))
}

// Constructors reject names that JSON would escape.
fn quoted<'a>(name: &[u8], bytes: &'a [u8]) -> Result<&'a [u8], Stop> {
    let text = strip(b"\"", bytes)?;
    let rest = strip(name, text)?;
    strip(b"\"", rest)
}

pub(super) fn named<'a>(name: &[u8], bytes: &'a [u8]) -> Rest<'a> {
    reply(quoted(name, bytes))
}

fn member<'a>(comma: bool, name: &[u8], bytes: &'a [u8]) -> Result<&'a [u8], Stop> {
    let start = if comma { strip(b",", bytes)? } else { bytes };
    let rest = quoted(name, start)?;
    strip(b":", rest)
}

pub(super) enum Key<'a> {
    Skip,
    Value(&'a [u8]),
}

/// Skipping a mismatched optional key leaves the comma for the next field.
pub(super) fn key<'a>(
    comma: bool,
    required: bool,
    name: &[u8],
    bytes: &'a [u8],
) -> Result<Key<'a>, Stop> {
    match member(comma, name, bytes) {
        Ok(value) => Ok(Key::Value(value)),
        Err(Stop::Foreign) if !required => Ok(Key::Skip),
        Err(stop) => Err(stop),
    }
}
