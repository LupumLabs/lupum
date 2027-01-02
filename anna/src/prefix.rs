//! Pure decisions shared by the recognizer and the extracted model.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Prefix {
    Foreign,
    Cut,
    Whole,
}

/// A field either consumes an exact number of bytes or ends the scan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Stop {
    Foreign,
    Cut,
}

pub(crate) type Read = Result<usize, Stop>;

pub(crate) fn finish(read: Read, given: usize) -> Prefix {
    match read {
        Err(Stop::Foreign) => Prefix::Foreign,
        Err(Stop::Cut) => Prefix::Cut,
        Ok(used) if used == given => Prefix::Whole,
        Ok(_) => Prefix::Foreign,
    }
}

pub(crate) fn literal(expected: &[u8], bytes: &[u8]) -> Read {
    let mut i = 0;
    while i < expected.len() {
        if i == bytes.len() {
            return Err(Stop::Cut);
        }
        if expected[i] != bytes[i] {
            return Err(Stop::Foreign);
        }
        i += 1;
    }
    Ok(i)
}

/// Every suffix of this prefix lies in the same quotient block.
pub(crate) fn big(lo: u64, hi: u64, prefix: u64, scale: u64) -> bool {
    lo / scale <= prefix && prefix <= hi / scale
}

/// Distance from lo to the first number with these low bytes.
/// The second sum is below the stride since prefix < residue.
pub(crate) fn little(lo: u64, hi: u64, prefix: u64, stride: u64) -> bool {
    let residue = lo % stride;
    let distance = if residue <= prefix {
        prefix - residue
    } else {
        stride - residue + prefix
    };
    distance <= hi - lo
}

/// Which of two formats still admit the supplied bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Only the first format admits this prefix.
    OnlyFirst,
    /// Only the second format admits this prefix.
    OnlySecond,
    /// Both formats admit this prefix.
    Ambiguous,
    /// Neither format admits this prefix.
    Neither,
}

pub(crate) fn partition(first: bool, second: bool) -> Verdict {
    match (first, second) {
        (true, false) => Verdict::OnlyFirst,
        (false, true) => Verdict::OnlySecond,
        (true, true) => Verdict::Ambiguous,
        (false, false) => Verdict::Neither,
    }
}

/// A nonempty interval of attainable byte counts on one tag path.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Size {
    pub(crate) min: usize,
    pub(crate) max: usize,
}

impl Size {
    pub(crate) const fn fixed(n: usize) -> Self {
        assert!(n <= isize::MAX as usize, "too many bytes for a slice");
        Self { min: n, max: n }
    }

    pub(crate) const fn plus(self, other: Self) -> Self {
        assert!(
            other.max <= isize::MAX as usize - self.max,
            "too many bytes for a slice"
        );
        Self {
            min: self.min + other.min,
            max: self.max + other.max,
        }
    }

    /// Restrict a field to sizes compatible with some remaining suffix.
    pub(crate) fn field(self, field: Self, tail: Self) -> Self {
        Self {
            min: core::cmp::max(field.min, self.min.saturating_sub(tail.max)),
            max: core::cmp::min(field.max, self.max - tail.min),
        }
    }

    /// Subtract a field or header of known size, at most the remaining maximum.
    pub(crate) const fn after(self, used: usize) -> Self {
        Self {
            min: self.min.saturating_sub(used),
            max: self.max - used,
        }
    }
}

pub(crate) fn take(n: usize, bytes: &[u8]) -> Read {
    if bytes.len() < n {
        Err(Stop::Cut)
    } else {
        Ok(n)
    }
}

/// The caller supplies at most eight bytes. Accumulate from the high byte.
pub(crate) fn decode(low_first: bool, bytes: &[u8]) -> u64 {
    let mut value = 0u64;
    let mut left = bytes.len();
    while left > 0 {
        left -= 1;
        let i = if low_first {
            left
        } else {
            bytes.len() - 1 - left
        };
        value = value * 256 + u64::from(bytes[i]);
    }
    value
}

pub(crate) fn leading(width: usize, bytes: &[u8]) -> &[u8] {
    &bytes[..width.min(bytes.len())]
}

/// Decode only this word. A following field cannot affect its value.
fn word(low_first: bool, width: usize, bytes: &[u8], lo: u64, hi: u64) -> Result<u64, Stop> {
    let bytes = leading(width, bytes);
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    let n = bytes.len();
    let value = decode(low_first, bytes);
    if n == width {
        return if lo <= value && value <= hi {
            Ok(value)
        } else {
            Err(Stop::Foreign)
        };
    }
    // Both parts are nonempty, so neither scale can overflow.
    let fits = if low_first {
        little(lo, hi, value, 1 << (8 * n))
    } else {
        big(lo, hi, value, 1 << (8 * (width - n)))
    };
    Err(if fits { Stop::Cut } else { Stop::Foreign })
}

pub(crate) fn uint(low_first: bool, width: usize, bytes: &[u8], lo: u64, hi: u64) -> Read {
    match word(low_first, width, bytes, lo, hi) {
        Ok(_) => Ok(width),
        Err(stop) => Err(stop),
    }
}

/// Every unseen flag can be clear. Ignore any following fields.
pub(crate) fn flags(low_first: bool, width: usize, bytes: &[u8], mask: u64) -> Read {
    let bytes = leading(width, bytes);
    if bytes.is_empty() {
        // A missing eight-byte word would shift the mask by 64.
        return Err(Stop::Cut);
    }
    let shift = if low_first {
        0
    } else {
        8 * (width - bytes.len())
    };
    let bits = decode(low_first, bytes);
    if bits & (mask >> shift) != bits {
        return Err(Stop::Foreign);
    }
    take(width, bytes)
}

/// The complement is bytewise in either byte order.
fn check_complement(width: usize, bytes: &[u8]) -> Result<(), Stop> {
    let mut i = 0;
    while i < width {
        if width + i == bytes.len() {
            return Err(Stop::Cut);
        }
        if bytes[width + i] != !bytes[i] {
            return Err(Stop::Foreign);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn length(
    low_first: bool,
    width: usize,
    complemented: bool,
    bytes: &[u8],
    size: Size,
) -> Read {
    let field = word(low_first, width, bytes, size.min as u64, size.max as u64);
    match field {
        Err(stop) => Err(stop),
        Ok(length) => {
            if complemented && let Err(stop) = check_complement(width, bytes) {
                return Err(stop);
            }
            Ok(length as usize)
        }
    }
}
