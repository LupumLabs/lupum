#![cfg_attr(fuzzing, no_main)]

//! Fuzz target for sealed-reference parsing (`wolfgang_mcp::den::SealRef::parse`) over raw
//! bytes: references arrive as strings inside tool-call arguments, so any text may be offered.
//!
//! Invariants asserted on every input:
//! * parse accepts exactly the grammar `spoor:<16 lowercase hex>:<serial>`, the serial decimal
//!   without a leading zero and at most `u64::MAX` (an independent reading);
//! * an accepted reference renders back to exactly the text it was parsed from, so parse
//!   accepts nothing Display cannot produce;
//! * an accepted reference resolves in a den only under the den's own nonce and serial.
//!
//! The independent reader is also checked against itself: it accepts only the canonical
//! spelling of what it reads, so the den checks run on the nonce and serial the crate parsed.

use wolfgang_mcp::den::{DEFAULT_DEN_BYTES, Den, Entry, SealRef, Sealed};
use wolves::Spoor;

pub fn oracle(data: &[u8]) {
    let Ok(text) = core::str::from_utf8(data) else {
        return;
    };
    let parsed = SealRef::parse(text);
    let read = reference(text);
    assert_eq!(
        parsed.is_some(),
        read.is_some(),
        "parse accepts exactly the reference grammar"
    );
    let (Some(parsed), Some((nonce, serial))) = (parsed, read) else {
        return;
    };
    assert_eq!(
        parsed.to_string(),
        text,
        "an accepted reference renders back to the text it was parsed from"
    );
    // Model self-check, not a crate invariant: the reader keeps only canonical spellings, so with
    // the render check above the crate parsed the nonce and serial the den checks below use.
    assert_eq!(
        format!("spoor:{nonce:016x}:{serial}"),
        text,
        "model self-check: the reader accepts one spelling per reference"
    );

    let mut den = Den::new(nonce, 1, DEFAULT_DEN_BYTES);
    let minted = den.seal(entry());
    assert_eq!(
        minted == parsed,
        serial == 0,
        "a den mints serial zero first"
    );
    assert_eq!(
        den.get(parsed).is_some(),
        serial == 0,
        "a reference resolves only to a serial its den minted"
    );
    let mut other = Den::new(nonce.wrapping_add(1), 1, DEFAULT_DEN_BYTES);
    let _ = other.seal(entry());
    assert!(
        other.get(parsed).is_none(),
        "a reference resolves only under its own nonce"
    );
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

fn entry() -> Entry {
    Entry {
        tool: "t".into(),
        static_label: Spoor::PRISTINE,
        label: Spoor::PRISTINE,
        sealed: Sealed::Withheld,
    }
}

/// The grammar read independently: the nonce and serial a reference spells, if it is one.
fn reference(text: &str) -> Option<(u64, u64)> {
    let rest = text.strip_prefix("spoor:")?.as_bytes();
    if rest.len() < 18 || rest[16] != b':' {
        return None;
    }
    let (nonce, serial) = (&rest[..16], &rest[17..]);
    let mut value = 0u64;
    for &byte in nonce {
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            _ => return None,
        };
        value = (value << 4) | u64::from(digit);
    }
    if serial.len() > 1 && serial[0] == b'0' {
        return None;
    }
    let mut number = 0u64;
    for &byte in serial {
        if !byte.is_ascii_digit() {
            return None;
        }
        number = number
            .checked_mul(10)?
            .checked_add(u64::from(byte - b'0'))?;
    }
    Some((value, number))
}
