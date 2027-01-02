//! Compact writer integers. The first non-digit belongs to the caller.

use crate::json::{Foreign, Rest};

pub(super) fn after_count(bytes: &[u8]) -> Rest<'_> {
    magnitude(bytes, u64::MAX)
}

pub(super) fn after_int(bytes: &[u8]) -> Rest<'_> {
    if !bytes.is_empty() && bytes[0] == b'-' {
        if bytes.len() > 1 && bytes[1] == b'0' {
            return Err(Foreign);
        }
        magnitude(&bytes[1..], 1 << 63)
    } else {
        magnitude(bytes, i64::MAX as u64)
    }
}

fn digit(byte: u8) -> Option<u64> {
    match byte {
        b'0'..=b'9' => Some(u64::from(byte - b'0')),
        _ => None,
    }
}

/// All three limits admit any single digit.
fn magnitude(bytes: &[u8], limit: u64) -> Rest<'_> {
    if bytes.is_empty() {
        return Ok(None);
    }
    let Some(mut value) = digit(bytes[0]) else {
        return Err(Foreign);
    };
    let mut i = 1;
    while i < bytes.len() {
        let Some(d) = digit(bytes[i]) else {
            break;
        };
        // Zero must stand alone. Check the next place before multiplying.
        if value == 0 || value > (limit - d) / 10 {
            return Err(Foreign);
        }
        value = value * 10 + d;
        i += 1;
    }
    Ok(Some(&bytes[i..]))
}
