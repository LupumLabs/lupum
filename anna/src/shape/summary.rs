//! Checked constructor steps. The const driver supplies static child projections.

use crate::json::MAX_DEPTH;

pub(super) const MAX_WRAPPERS: u32 = 255;
const MAX_FANOUT: u32 = 256;

const fn needs_escape(byte: u8) -> bool {
    matches!(byte, b'"' | b'\\' | ..=0x1f)
}

const fn plain(name: &[u8]) -> bool {
    let mut at = 0;
    while at < name.len() {
        if needs_escape(name[at]) {
            return false;
        }
        at += 1;
    }
    true
}

pub(super) const fn assert_plain(name: &[u8]) {
    assert!(plain(name), "a name that JSON would escape");
}

const fn same_name(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut at = 0;
    while at < a.len() {
        if a[at] != b[at] {
            return false;
        }
        at += 1;
    }
    true
}

pub(super) const fn distinct(a: &[u8], b: &[u8]) {
    assert!(!same_name(a, b), "two fields have the same name");
}

#[derive(Clone, Copy)]
pub(super) struct Limits {
    pub(super) depth: u32,
    pub(super) wrappers: u32,
    pub(super) fanout: u32,
}

const fn higher(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

impl Limits {
    pub(super) const LEAF: Self = Self {
        depth: 0,
        wrappers: 0,
        fanout: 1,
    };

    pub(super) const fn alternatives() -> Self {
        Self {
            fanout: 0,
            ..Self::LEAF
        }
    }

    const fn include(self, child: Self, fanout: u32) -> Self {
        Self {
            depth: higher(self.depth, child.depth),
            wrappers: higher(self.wrappers, child.wrappers),
            fanout,
        }
    }

    pub(super) const fn field(self, child: Self) -> Self {
        self.include(child, higher(self.fanout, child.fanout))
    }

    pub(super) const fn variant(self, child: Self) -> Self {
        // Each operand is at most 256, including the last rejected step.
        let fanout = self.fanout + child.fanout;
        assert!(fanout <= MAX_FANOUT, "too many nested union alternatives");
        self.include(child, fanout)
    }

    pub(super) const fn wrap(self) -> Self {
        assert!(self.fanout != 0, "no shapes to be any of");
        assert!(self.wrappers < MAX_WRAPPERS, "too many nested shapes");
        Self {
            wrappers: self.wrappers + 1,
            ..self
        }
    }

    pub(super) const fn container(self) -> Self {
        assert!(self.depth < MAX_DEPTH, "too deep to be read back");
        Self {
            depth: self.depth + 1,
            ..self.wrap()
        }
    }
}

pub(super) const fn merge(mask: u8, next: u8) -> u8 {
    mask | next
}

// Checked multiplication is available in the pinned extractor.
const fn repeated(bytes: usize, count: usize) -> usize {
    match bytes.checked_mul(count) {
        Some(total) => total,
        None => usize::MAX,
    }
}

#[derive(Clone, Copy)]
pub(super) struct Width {
    pub(super) longest: usize,
    pub(super) fixed: bool,
}

pub(super) const fn longer(a: usize, b: usize) -> usize {
    if a > b { a } else { b }
}

impl Width {
    pub(super) const BOOL: Self = Self {
        longest: 5,
        fixed: false,
    };
    // Both u64::MAX and i64::MIN occupy 20 bytes.
    pub(super) const INTEGER: Self = Self {
        longest: 20,
        fixed: false,
    };

    // A control character can occupy all six bytes of a `\uXXXX` escape.
    pub(super) const fn text(most: usize) -> Self {
        Self {
            longest: repeated(6, most).saturating_add(2),
            fixed: most == 0,
        }
    }

    pub(super) const fn quoted(bytes: usize) -> Self {
        Self {
            longest: bytes.saturating_add(2),
            fixed: true,
        }
    }

    // No JSON value has width zero. Only an empty set of alternatives does.
    pub(super) const fn empty() -> Self {
        Self {
            longest: 0,
            fixed: true,
        }
    }

    pub(super) const fn fixed_at(self, bytes: usize) -> bool {
        self.fixed && self.longest == bytes
    }

    pub(super) const fn choice(self, other: Self) -> Self {
        Self {
            longest: longer(self.longest, other.longest),
            fixed: self.fixed
                && other.fixed
                && (self.longest == 0 || self.longest == other.longest),
        }
    }

    pub(super) const fn names(self) -> Self {
        assert!(self.longest != 0, "no names to be one of");
        self
    }

    pub(super) const fn nullable(self) -> Self {
        self.choice(Self {
            longest: 4,
            fixed: true,
        })
    }

    pub(super) const fn list(self, most: usize) -> Self {
        // Each item comes with a comma or the opening bracket.
        let items = repeated(self.longest.saturating_add(1), most);
        Self {
            longest: items.saturating_add(if most == 0 { 2 } else { 1 }),
            fixed: most == 0,
        }
    }

    pub(super) const fn record() -> Self {
        Self {
            longest: 2,
            fixed: true,
        }
    }

    pub(super) const fn field(self, comma: bool, key: usize, always: bool, value: Self) -> Self {
        // Quoted key and colon, preceded by a comma after the first field.
        let label = key.saturating_add(if comma { 4 } else { 3 });
        Self {
            longest: self
                .longest
                .saturating_add(label.saturating_add(value.longest)),
            fixed: self.fixed && always && value.fixed,
        }
    }
}
