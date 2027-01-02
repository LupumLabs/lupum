//! A contiguous piece of an integer interval with independent bytes.

use crate::classes::Class;
use crate::wire::Word;

#[derive(Clone, Copy)]
pub(super) struct BoxStep {
    end: u64,
    shift: u32,
    first: u8,
    last: u8,
}

fn mask(bits: u32) -> u64 {
    (1u64 << bits) - 1
}

// Whole low bytes are free only at an aligned start with room for every suffix.
fn low_bits(word: Word, lo: u64, span: u64) -> u32 {
    let mut shift = 0;
    while shift + 8 < 8 * word.width() as u32 {
        let low = mask(shift + 8);
        if lo & low != 0 || span < low {
            break;
        }
        shift += 8;
    }
    shift
}

impl BoxStep {
    /// Requires an ordered interval representable by `word`.
    pub(super) fn peel(word: Word, lo: u64, hi: u64) -> Self {
        let span = hi - lo;
        let shift = low_bits(word, lo, span);
        let suffix = mask(shift);
        let first = (lo >> shift) as u8;
        // Stop before a carry would change a fixed high byte.
        let extra = ((span - suffix) >> shift).min(u64::from(255 - first));
        Self {
            end: lo + (extra << shift) + suffix,
            shift,
            first,
            last: first + extra as u8,
        }
    }

    pub(super) fn at(self, bit: u32) -> Class<'static> {
        if bit < self.shift {
            Class::Range(0, 255)
        } else if bit == self.shift {
            Class::Range(self.first, self.last)
        } else {
            Class::single((self.end >> bit) as u8)
        }
    }

    pub(super) fn next(self, hi: u64) -> Option<u64> {
        if self.end < hi {
            Some(self.end + 1)
        } else {
            None
        }
    }
}
