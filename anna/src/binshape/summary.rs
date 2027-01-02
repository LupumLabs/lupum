//! The size and resource bounds cached by a binary constructor.

use super::limits::Limits;
use crate::classes::Class;
use crate::first::mark;
use crate::prefix::Size;
use crate::wire::{Length, Payload, Word};

pub(super) struct Summary {
    pub(super) size: Size,
    pub(super) limits: Limits,
}

impl Summary {
    pub(super) const fn fixed(n: usize) -> Self {
        Self {
            size: Size::fixed(n),
            limits: Limits::LEAF,
        }
    }

    pub(super) const fn uint(word: Word, min: u64, max: u64) -> Self {
        assert!(min <= max && max <= word.max(), "invalid integer range");
        Self::fixed(word.width())
    }

    pub(super) const fn flags(word: Word, allowed: u64) -> Self {
        assert!(allowed <= word.max(), "mask exceeds word");
        Self::fixed(word.width())
    }

    pub(super) const fn record() -> Self {
        Self {
            size: Size::fixed(0),
            limits: Limits::record(),
        }
    }

    #[inline]
    pub(super) const fn add_field(size: &mut Size, budget: &mut Limits, child: Self) {
        let next = size.plus(child.size);
        budget.field(child.limits);
        *size = next;
    }

    #[inline]
    pub(super) const fn wrap(self, length: Length) -> Self {
        assert!(
            self.size.max as u64 <= length.word.max(),
            "payload exceeds word"
        );
        let limits = self.limits.frame();
        Self {
            size: Size::fixed(length.width()).plus(self.size),
            limits,
        }
    }
}

/// The range fits its word. The header and payload must still fit a slice.
pub(super) struct ByteCount {
    word: Word,
    range: Size,
}

impl ByteCount {
    #[inline]
    pub(super) const fn new(word: Word, min: usize, max: usize) -> Self {
        assert!(min <= max && max as u64 <= word.max(), "invalid byte count");
        Self {
            word,
            range: Size { min, max },
        }
    }

    #[inline]
    pub(super) const fn summarize(self, content: Payload<'_>) -> Summary {
        if let Payload::Run(Class::Set(bytes)) = content {
            assert!(!bytes.is_empty() && bytes.len() <= 256, "invalid alphabet");
        }
        Summary {
            size: Size::fixed(self.word.width()).plus(self.range),
            limits: Limits::LEAF,
        }
    }
}

pub(super) struct Tags {
    seen: [bool; 256],
    min: usize,
    max: usize,
    limits: Limits,
}

impl Tags {
    pub(super) const fn new() -> Self {
        Self {
            seen: [false; 256],
            // The extrema form an interval only after the first case.
            min: isize::MAX as usize,
            max: 0,
            limits: Limits::tagged(),
        }
    }

    #[inline]
    pub(super) const fn push(&mut self, tag: u8, child: Summary) {
        assert!(!self.seen[tag as usize], "duplicate tag");
        self.limits.case(child.limits);
        mark(&mut self.seen, tag);
        if child.size.min < self.min {
            self.min = child.size.min;
        }
        if child.size.max > self.max {
            self.max = child.size.max;
        }
    }

    #[inline]
    pub(super) const fn finish(&self) -> Summary {
        assert!(self.limits.paths != 0, "no tags");
        let payload = Size {
            min: self.min,
            max: self.max,
        };
        Summary {
            size: Size::fixed(1).plus(payload),
            limits: self.limits,
        }
    }
}
