//! Const certificates for first-byte discrimination.

/// Project every spelling in the interval onto its first byte. Low bytes wrap.
pub(crate) const fn mark_first(
    set: &mut [bool; 256],
    low_first: bool,
    width: usize,
    lo: u64,
    hi: u64,
) {
    let shift = if low_first { 0 } else { 8 * (width - 1) };
    let base = lo >> shift;
    let span = (hi >> shift) - base;
    if span >= 255 {
        *set = [true; 256];
        return;
    }
    let start = base as u8 as usize;
    let mut i = 0;
    while i <= span as usize {
        set[(start + i) % 256] = true;
        i += 1;
    }
}

pub(crate) const fn disjoint(a: &[bool; 256], b: &[bool; 256]) -> bool {
    let mut i = 0;
    while i < 256 {
        if a[i] && b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) const fn mark(set: &mut [bool; 256], byte: u8) {
    set[byte as usize] = true;
}

// All digits can start either integer type. The two booleans always occur together.
pub(crate) const fn class(byte: u8) -> u8 {
    match byte {
        b'"' => 1,
        b't' | b'f' => 2,
        b'0'..=b'9' => 4,
        b'-' => 8,
        b'[' => 16,
        b'{' => 32,
        b'n' => 64,
        _ => 0,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Rule {
    Flags(u64),
    Json(u8),
}

pub(crate) const fn flags(low_first: bool, width: usize, mask: u64) -> Rule {
    let shift = if low_first { 0 } else { 8 * (width - 1) };
    Rule::Flags(mask >> shift)
}

impl Rule {
    pub(crate) const fn accepts(self, byte: u8) -> bool {
        match self {
            Self::Flags(mask) => byte as u64 & mask == byte as u64,
            Self::Json(classes) => classes & class(byte) != 0,
        }
    }

    pub(crate) const fn table(self) -> [bool; 256] {
        let mut set = [false; 256];
        let mut i = 0;
        while i < 256 {
            set[i] = self.accepts(i as u8);
            i += 1;
        }
        set
    }
}

/// Reject impossible openers before scanning text or trying alternatives.
pub(crate) fn admits_json(
    classes: u8,
    longest: usize,
    bytes: &[u8],
    recognize: impl FnOnce(&[u8]) -> crate::prefix::Prefix,
) -> bool {
    if bytes.len() > longest || (!bytes.is_empty() && !Rule::Json(classes).accepts(bytes[0])) {
        return false;
    }
    !matches!(recognize(bytes), crate::prefix::Prefix::Foreign)
}
