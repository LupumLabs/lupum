//! RFC 3629 prefix validation, with at most one unfinished scalar.

use crate::prefix::{Prefix, Read, Stop};

#[derive(Clone, Copy)]
enum Tail {
    Ready,
    One,
    Two,
    Three,
    AfterE0,
    AfterEd,
    AfterF0,
    AfterF4,
}

impl Tail {
    fn lead(byte: u8) -> Option<Self> {
        if byte < 0x80 {
            Some(Self::Ready)
        } else if byte < 0xc2 {
            None
        } else if byte <= 0xdf {
            Some(Self::One)
        } else if byte == 0xe0 {
            Some(Self::AfterE0)
        } else if byte == 0xed {
            Some(Self::AfterEd)
        } else if byte <= 0xef {
            Some(Self::Two)
        } else if byte == 0xf0 {
            Some(Self::AfterF0)
        } else if byte < 0xf4 {
            Some(Self::Three)
        } else if byte == 0xf4 {
            Some(Self::AfterF4)
        } else {
            None
        }
    }

    fn step(self, byte: u8) -> Option<Self> {
        use Tail::*;
        match (self, byte) {
            (Ready, b) => Self::lead(b),
            (AfterE0, 0xa0..=0xbf) | (AfterEd, 0x80..=0x9f) | (Two, 0x80..=0xbf) => Some(One),
            (AfterF0, 0x90..=0xbf) | (AfterF4, 0x80..=0x8f) | (Three, 0x80..=0xbf) => Some(Two),
            (One, 0x80..=0xbf) => Some(Ready),
            _ => None,
        }
    }

    #[expect(clippy::question_mark, reason = "Aeneas leaves Option::branch opaque")]
    fn through(mut self, bytes: &[u8]) -> Option<Self> {
        // Only a scalar boundary permits skipping an ASCII block.
        let skip = matches!(self, Self::Ready) && ascii_block(bytes);
        if skip {
            return Some(self);
        }
        let mut i = 0;
        while i < bytes.len() {
            let Some(next) = self.step(bytes[i]) else {
                return None;
            };
            self = next;
            i += 1;
        }
        Some(self)
    }

    fn missing(self) -> usize {
        match self {
            Self::Ready => 0,
            Self::One => 1,
            Self::Two | Self::AfterE0 | Self::AfterEd => 2,
            Self::Three | Self::AfterF0 | Self::AfterF4 => 3,
        }
    }
}

// Bounded lookahead keeps an early malformed byte cheap. Reducing the
// high bits lets the optimizer check a block with vector instructions.
fn ascii_block(bytes: &[u8]) -> bool {
    let mut mask = 0;
    let mut i = 0;
    while i < bytes.len() {
        mask |= bytes[i];
        i += 1;
    }
    mask < 0x80
}

fn block_end(start: usize, len: usize) -> usize {
    start + (len - start).min(128)
}

pub(crate) fn ascii_prefix(bytes: &[u8]) -> usize {
    let mut i = 0;
    while i < bytes.len() {
        let end = block_end(i, bytes.len());
        if !ascii_block(&bytes[i..end]) {
            break;
        }
        i = end;
    }
    i
}

/// Classify once before structural parsing. A partial final scalar must fit.
pub(crate) fn classify(bytes: &[u8], room: usize) -> Prefix {
    let mut state = Tail::Ready;
    let mut i = 0;
    while i < bytes.len() {
        let end = block_end(i, bytes.len());
        let Some(next) = state.through(&bytes[i..end]) else {
            return Prefix::Foreign;
        };
        state = next;
        i = end;
    }
    let missing = state.missing();
    if missing == 0 {
        Prefix::Whole
    } else if missing <= room {
        Prefix::Cut
    } else {
        Prefix::Foreign
    }
}

/// ASCII can fill any surplus after completing the last scalar.
pub(crate) fn accepts(bytes: &[u8], room: usize) -> bool {
    !matches!(classify(bytes, room), Prefix::Foreign)
}

/// Read exactly one encoded scalar, leaving any later token untouched.
pub(crate) fn scalar(bytes: &[u8]) -> Read {
    let mut state = Tail::Ready;
    let mut i = 0;
    while i < bytes.len() {
        let Some(next) = state.step(bytes[i]) else {
            return Err(Stop::Foreign);
        };
        i += 1;
        if matches!(next, Tail::Ready) {
            return Ok(i);
        }
        state = next;
    }
    Err(Stop::Cut)
}

#[cfg(test)]
mod tests {
    use super::{Stop, accepts, scalar};
    use proptest::prelude::*;

    #[test]
    fn a_scalar_reader_stops_before_a_following_invalid_byte() {
        for bytes in [
            &b"x\xff"[..],
            b"\xc2\x80\xff",
            b"\xef\xbf\xbf\xff",
            b"\xf4\x8f\xbf\xbf\xff",
        ] {
            assert_eq!(scalar(bytes), Ok(bytes.len() - 1));
        }
        for bytes in [&b"\xff"[..], b"\xe0\x9f", b"\xed\xa0", b"\xf4\x90", b"\x80"] {
            assert_eq!(scalar(bytes), Err(Stop::Foreign));
        }
    }

    proptest! {
        #[test]
        fn scalar_cuts_include_every_boundary_before_a_unicode_character_ends(c: char, next: u8) {
            let mut buf = [0; 5];
            let n = c.encode_utf8(&mut buf).len();
            buf[n] = next;
            for cut in 0..n {
                prop_assert_eq!(scalar(&buf[..cut]), Err(Stop::Cut));
            }
            prop_assert_eq!(scalar(&buf[..n]), Ok(n));
            prop_assert_eq!(scalar(&buf), Ok(n));
        }
    }

    fn oracle(bytes: &[u8], room: usize) -> bool {
        match core::str::from_utf8(bytes) {
            Ok(_) => true,
            Err(e) if e.error_len().is_none() => {
                let start = e.valid_up_to();
                let width = bytes[start].leading_ones() as usize;
                width - (bytes.len() - start) <= room
            }
            Err(_) => false,
        }
    }

    #[test]
    fn the_first_continuation_excludes_overlongs_surrogates_and_out_of_range_scalars() {
        for first in 0..=255 {
            for second in 0..=255 {
                for room in 0..=3 {
                    let bytes = [first, second];
                    assert_eq!(
                        accepts(&bytes, room),
                        oracle(&bytes, room),
                        "{bytes:x?}, {room}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_cut_inside_the_final_scalar_must_fit_after_the_complete_text() {
        for text in [
            "x\u{80}",
            "x\u{7ff}",
            "x\u{800}",
            "x\u{d7ff}",
            "x\u{e000}",
            "x\u{ffff}",
            "x\u{10000}",
            "x\u{10ffff}",
        ] {
            for end in 2..text.len() {
                let bytes = &text.as_bytes()[..end];
                let need = text.len() - end;
                assert!(!accepts(bytes, need - 1));
                assert!(accepts(bytes, need));
            }
            assert!(accepts(text.as_bytes(), 0));
        }
        for bytes in [
            &b"\xc0\x80"[..],
            b"\xe0\x9f\xbf",
            b"\xed\xa0\x80",
            b"\xf0\x8f\xbf\xbf",
            b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80",
        ] {
            assert!(!accepts(bytes, usize::MAX));
        }
    }

    #[test]
    fn an_ascii_block_cannot_interrupt_a_pending_scalar() {
        for scalar in [
            "\u{80}",
            "\u{800}",
            "\u{2000}",
            "\u{d7ff}",
            "\u{10000}",
            "\u{40000}",
            "\u{10ffff}",
        ] {
            for cut in 1..scalar.len() {
                let mut text = [b'x'; 385];
                let start = 128 - cut;
                let need = scalar.len() - cut;
                text[start..128 + need].copy_from_slice(scalar.as_bytes());
                assert!(!accepts(&text[..128], need - 1));
                assert!(accepts(&text[..128], need));
                assert!(accepts(&text, 0));

                // Moving the continuation past 128 ASCII bytes must break the scalar.
                text[128..256].fill(b'x');
                text[256..256 + need].copy_from_slice(&scalar.as_bytes()[cut..]);
                assert!(!accepts(&text, 3));
            }
        }
    }

    #[test]
    fn a_high_bit_anywhere_in_a_block_requires_scalar_validation() {
        let mut text = [b'a'; 385];
        for i in 0..text.len() {
            text[i] = 0x80;
            assert!(!accepts(&text, 3));
            text[i] = 0xf0;
            assert!(!accepts(&text[..=i], 2));
            assert!(accepts(&text[..=i], 3));
            text[i] = b'a';
        }
        assert!(accepts(&text, 0));
    }

    proptest! {
        #[test]
        fn arbitrary_cuts_and_trailing_bytes_are_exact(
            valid in ".{0,48}", cut: prop::sample::Index,
            tail in proptest::collection::vec(any::<u8>(), 0..16), room in 0usize..=4
        ) {
            let mut bytes = valid.into_bytes();
            bytes.truncate(cut.index(bytes.len() + 1));
            bytes.extend(tail);
            prop_assert_eq!(accepts(&bytes, room), oracle(&bytes, room));
        }
    }
}
