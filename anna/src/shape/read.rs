//! Compact JSON decisions. Only the caller descends into child shapes.

use super::{choice, integer, kind::Kind, spelling};
use crate::json::{self, Foreign, Rest};
use crate::prefix::{Prefix, Stop};
use core::ops::ControlFlow::{self, Break, Continue};

/// Reject malformed text before an overlapping union can rescan it.
pub(super) fn recognize<'a>(bytes: &'a [u8], after: impl FnOnce(&'a [u8]) -> Rest<'a>) -> Prefix {
    if !json::is_text_so_far(bytes) {
        return Prefix::Foreign;
    }
    match after(bytes) {
        Ok(None) => Prefix::Cut,
        // Whole values end with ASCII, including the closing quote of every string.
        Ok(Some(rest)) => {
            if rest.is_empty() {
                Prefix::Whole
            } else {
                Prefix::Foreign
            }
        }
        Err(Foreign) => Prefix::Foreign,
    }
}

pub(super) fn after_text(most: usize, bytes: &[u8]) -> Rest<'_> {
    match json::after_string(bytes, most) {
        Ok(n) => Ok(Some(&bytes[n..])),
        Err(Stop::Cut) => Ok(None),
        Err(Stop::Foreign) => Err(Foreign),
    }
}

fn hex_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'a'..=b'f')
}

fn hex_digits(bytes: &[u8]) -> bool {
    let mut at = 0;
    while at < bytes.len() {
        if !hex_digit(bytes[at]) {
            return false;
        }
        at += 1;
    }
    true
}

pub(super) fn after_hex(digits: usize, bytes: &[u8]) -> Rest<'_> {
    let text = match spelling::word(b"\"", bytes) {
        Ok(Some(rest)) => rest,
        other => return other,
    };
    let (held, rest) = text.split_at(digits.min(text.len()));
    if !hex_digits(held) {
        return Err(Foreign);
    }
    spelling::word(b"\"", rest)
}

pub(super) fn after_bool(bytes: &[u8]) -> Rest<'_> {
    match spelling::word(b"true", bytes) {
        Ok(rest) => Ok(rest),
        Err(Foreign) => spelling::word(b"false", bytes),
    }
}

pub(super) fn after_nullable<'a>(
    bytes: &'a [u8],
    inner: impl FnOnce(&'a [u8]) -> Rest<'a>,
) -> Rest<'a> {
    match spelling::word(b"null", bytes) {
        Ok(rest) => Ok(rest),
        Err(Foreign) => inner(bytes),
    }
}

enum Entry<'a> {
    End(&'a [u8]),
    Item(&'a [u8]),
}

// Only the first item may start without a comma. After a comma an
// item is mandatory, even if the next byte closes the list.
fn entry(first: bool, bytes: &[u8]) -> Result<Entry<'_>, Stop> {
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    if bytes[0] == b']' {
        return Ok(Entry::End(&bytes[1..]));
    }
    if first {
        return Ok(Entry::Item(bytes));
    }
    if bytes[0] == b',' {
        return Ok(Entry::Item(&bytes[1..]));
    }
    Err(Stop::Foreign)
}

fn list_step<'a>(
    most: usize,
    first: bool,
    rest: &'a [u8],
    item: &impl Fn(&'a [u8]) -> Rest<'a>,
) -> ControlFlow<Rest<'a>, &'a [u8]> {
    let value = match entry(first, rest) {
        Ok(Entry::End(tail)) => return Break(Ok(Some(tail))),
        Ok(Entry::Item(value)) => value,
        Err(Stop::Cut) => return Break(Ok(None)),
        Err(Stop::Foreign) => return Break(Err(Foreign)),
    };
    if most == 0 {
        return Break(Err(Foreign));
    }
    match item(value) {
        Ok(Some(tail)) => Continue(tail),
        other => Break(other),
    }
}

pub(super) fn after_list<'a>(
    mut most: usize,
    bytes: &'a [u8],
    item: impl Fn(&'a [u8]) -> Rest<'a>,
) -> Rest<'a> {
    let mut rest = match spelling::word(b"[", bytes) {
        Ok(Some(rest)) => rest,
        other => return other,
    };
    let mut first = true;
    loop {
        match list_step(most, first, rest, &item) {
            Break(result) => return result,
            Continue(tail) => rest = tail,
        }
        most -= 1;
        first = false;
    }
}

fn record_step<'a, F>(
    field: &F,
    comma: bool,
    rest: &'a [u8],
    key: &impl Fn(&F) -> (bool, &[u8]),
    read_value: &impl Fn(&F, &'a [u8]) -> Rest<'a>,
) -> ControlFlow<Rest<'a>, (bool, &'a [u8])> {
    let (always, name) = key(field);
    match spelling::key(comma, always, name, rest) {
        Ok(spelling::Key::Skip) => Continue((comma, rest)),
        Ok(spelling::Key::Value(start)) => match read_value(field, start) {
            Ok(Some(tail)) => Continue((true, tail)),
            other => Break(other),
        },
        Err(Stop::Cut) => Break(Ok(None)),
        Err(Stop::Foreign) => Break(Err(Foreign)),
    }
}

pub(super) fn after_record<'a, F>(
    fields: &[F],
    bytes: &'a [u8],
    key: impl Fn(&F) -> (bool, &[u8]),
    read_value: impl Fn(&F, &'a [u8]) -> Rest<'a>,
) -> Rest<'a> {
    let mut rest = match spelling::word(b"{", bytes) {
        Ok(Some(rest)) => rest,
        other => return other,
    };
    let mut comma = false;
    let mut at = 0;
    while at < fields.len() {
        match record_step(&fields[at], comma, rest, &key, &read_value) {
            Break(result) => return result,
            Continue(state) => (comma, rest) = state,
        }
        at += 1;
    }
    spelling::word(b"}", rest)
}

pub(super) fn dispatch<'a, S, F>(
    node: Kind<'_, S, F>,
    bytes: &'a [u8],
    named: impl Fn(&&str) -> Rest<'a>,
    key: impl Fn(&F) -> (bool, &[u8]),
    field: impl Fn(&F, &'a [u8]) -> Rest<'a>,
    child: impl Fn(&S, &'a [u8]) -> Rest<'a>,
) -> Rest<'a> {
    match node {
        Kind::Text(most) => after_text(most, bytes),
        Kind::Hex(digits) => after_hex(digits, bytes),
        Kind::Bool => after_bool(bytes),
        Kind::Count => integer::after_count(bytes),
        Kind::Int => integer::after_int(bytes),
        Kind::Name(names) => choice::first(names, named),
        Kind::List(most, item) => after_list(most, bytes, |input| child(item, input)),
        Kind::Record(fields) => after_record(fields, bytes, key, field),
        Kind::Nullable(inner) => after_nullable(bytes, |input| child(inner, input)),
        // Compact values delimit themselves. All successful variants agree
        // on whether the input is cut and on the exact remaining suffix.
        Kind::AnyOf(variants) => choice::first(variants, |variant| child(variant, bytes)),
    }
}
