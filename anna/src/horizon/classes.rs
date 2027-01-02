#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class<'a> {
    Range(u8, u8),
    Mask(u8),
    Set(&'a [u8]),
    Plain,
}

impl Class<'_> {
    pub(crate) const ANY: Self = Self::Range(0, 255);
    pub(crate) const ASCII: Self = Self::ascii();

    pub(crate) fn single(b: u8) -> Self {
        Self::Range(b, b)
    }

    pub(super) fn allows(self, b: u8) -> bool {
        match self {
            Self::Range(lo, hi) => lo <= b && b <= hi,
            Self::Mask(mask) => b & mask == b,
            Self::Set(xs) => xs.contains(&b),
            Self::Plain => matches!(b, 32..=127) && !matches!(b, b'"' | b'\\'),
        }
    }

    pub(crate) fn intersects(self, other: Self) -> bool {
        match (self, other) {
            (Self::Range(a, b), Self::Range(c, d)) => a <= b && c <= d && a <= d && c <= b,
            (Self::Set(xs), y) | (y, Self::Set(xs)) => y.accepts_any(xs),
            _ => self.scan(other),
        }
    }

    fn scan(self, other: Self) -> bool {
        let mut b = 0;
        loop {
            if self.allows(b) && other.allows(b) {
                return true;
            }
            if b == u8::MAX {
                return false;
            }
            b += 1;
        }
    }

    fn accepts_any(self, xs: &[u8]) -> bool {
        let mut i = 0;
        while i < xs.len() {
            if self.allows(xs[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Can one multibyte scalar of this width use only these bytes?
    pub(super) fn scalar(self, width: usize) -> bool {
        let mut i = 0;
        while i < SCALARS.len() {
            let (lo, hi, c, d, n) = SCALARS[i];
            // The second byte can also fill every later continuation position.
            if n == width
                && self.intersects(Self::Range(lo, hi))
                && self.intersects(Self::Range(c, d))
            {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// UTF-8 lead byte, second byte and width. Remaining bytes are continuations.
pub(super) const SCALARS: [(u8, u8, u8, u8, usize); 8] = [
    (0xc2, 0xdf, 0x80, 0xbf, 2),
    (0xe0, 0xe0, 0xa0, 0xbf, 3),
    (0xe1, 0xec, 0x80, 0xbf, 3),
    (0xed, 0xed, 0x80, 0x9f, 3),
    (0xee, 0xef, 0x80, 0xbf, 3),
    (0xf0, 0xf0, 0x90, 0xbf, 4),
    (0xf1, 0xf3, 0x80, 0xbf, 4),
    (0xf4, 0xf4, 0x80, 0x8f, 4),
];

/// Skip a whole multiple of a usable width in 2..=4.
/// Repetition gets within three bytes of the boundary. A best prefix
/// contains at least bound - 6 complete bytes. Keep six more because
/// above five, attainable lengths are exactly the multiples of the gcd.
fn bulk(bound: usize, width: usize) -> usize {
    bound.saturating_sub(12) / width * width
}

pub(super) enum Advance {
    Bytewise,
    Branch(usize),
    Bulk(usize),
}

impl Class<'_> {
    // The extractor can unfold this constructor but cannot load a Class constant.
    const fn ascii() -> Self {
        Self::Range(0, 127)
    }

    /// A mixed class may start a scalar that ends in the next field.
    /// All-ASCII runs, or runs covering the whole text, align at the end.
    pub(super) fn step(self, run: usize, remaining: usize) -> Advance {
        if !self.intersects(Self::ascii()) {
            return self.advance(run, remaining);
        }
        let skip = if run >= remaining || !self.intersects(Self::Range(128, 255)) {
            run.min(remaining)
        } else {
            run.saturating_sub(3)
        };
        match skip {
            0 => Advance::Bytewise,
            n => Advance::Bulk(n),
        }
    }

    /// With fewer than four bytes left, a scalar can straddle the boundary immediately.
    fn advance(self, run: usize, remaining: usize) -> Advance {
        let bound = run.min(remaining);
        if bound < 4 {
            return Advance::Bytewise;
        }
        let mut width = 2;
        while width <= 4 {
            if self.scalar(width) {
                return match bulk(bound, width) {
                    0 => Advance::Branch(width),
                    n => Advance::Bulk(n),
                };
            }
            width += 1;
        }
        Advance::Bytewise
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn member(class: Class<'_>, b: u8) -> bool {
        match class {
            Class::Range(lo, hi) => (lo..=hi).contains(&b),
            Class::Mask(mask) => b | mask == mask,
            Class::Set(xs) => xs.contains(&b),
            Class::Plain => b.is_ascii() && b >= b' ' && b != b'"' && b != b'\\',
        }
    }

    #[test]
    fn intersection_reaches_the_last_byte_and_skips_empty_ranges() {
        let last = Class::single(255);
        assert!(Class::Mask(255).intersects(last));
        assert!(Class::Set(&[0, 255]).intersects(last));
        assert!(!Class::Mask(254).intersects(last));
        for empty in [Class::Range(255, 0), Class::Set(&[])] {
            assert!(!empty.intersects(Class::ANY));
            assert!(!Class::ANY.intersects(empty));
        }
    }

    #[test]
    fn a_single_repeated_continuation_can_witness_a_multibyte_scalar() {
        for (bytes, width) in [
            (&b"\xc2\x80"[..], 2),
            (b"\xe0\xa0", 3),
            (b"\xed\x9f", 3),
            (b"\xf0\x90", 4),
            (b"\xf4\x8f", 4),
        ] {
            let class = Class::Set(bytes);
            assert!(class.scalar(width));
            for other in [0, 1, 2, 3, 4, 5, usize::MAX] {
                assert_eq!(class.scalar(other), other == width);
            }
        }
        for bytes in [
            b"\xc1\xbf",
            b"\xe0\x9f",
            b"\xed\xa0",
            b"\xf0\x8f",
            b"\xf4\x90",
            b"\xf5\x80",
        ] {
            for width in 2..=4 {
                assert!(!Class::Set(bytes).scalar(width));
            }
        }
    }

    #[test]
    fn skipping_repeated_widths_preserves_every_nearby_scalar_boundary() {
        for mask in 0..8 {
            let mut set = alloc::vec![0x80];
            for (i, lead) in [0xc2, 0xe1, 0xf1].into_iter().enumerate() {
                if mask & (1 << i) != 0 {
                    set.push(lead);
                }
            }
            let mut reachable = [false; 100];
            reachable[0] = true;
            let widths = || (2..=4).filter(|w| mask & (1 << (w - 2)) != 0);
            for n in 0..reachable.len() {
                reachable[n] |= widths().any(|w| n >= w && reachable[n - w]);
                for (run, remaining) in [(n, usize::MAX), (usize::MAX, n)] {
                    match Class::Set(&set).advance(run, remaining) {
                        Advance::Bytewise => assert!(n < 4 || mask == 0),
                        Advance::Branch(w) => {
                            assert_eq!(Some(w), widths().next());
                            assert!((4..12 + w).contains(&n));
                        }
                        Advance::Bulk(bytes) => {
                            assert!(bytes > 0 && bytes + 12 <= n);
                            assert!(reachable[bytes]);
                            for k in n - 6..=n {
                                assert_eq!(reachable[k], reachable[k - bytes]);
                            }
                        }
                    }
                }
            }
        }
    }

    fn has_scalar(set: &[u8], width: usize, prefix: &mut [u8; 4], i: usize) -> bool {
        if i == width {
            return core::str::from_utf8(&prefix[..width]).is_ok_and(|s| s.chars().count() == 1);
        }
        set.iter().any(|&b| {
            prefix[i] = b;
            has_scalar(set, width, prefix, i + 1)
        })
    }

    proptest! {
        #[test]
        fn every_short_alphabet_agrees_with_whole_scalar_encodings(
            set in proptest::collection::vec(any::<u8>(), 0..=6),
        ) {
            for width in 2..=4 {
                prop_assert_eq!(Class::Set(&set).scalar(width), has_scalar(&set, width, &mut [0; 4], 0));
            }
        }

        #[test]
        fn intersections_match_the_byte_domain(
            a in any::<[u8; 3]>(), b in any::<[u8; 3]>(),
            xs in proptest::collection::vec(any::<u8>(), 0..=256),
            ys in proptest::collection::vec(any::<u8>(), 0..=256),
        ) {
            for left in [Class::Range(a[0], a[1]), Class::Mask(a[2]), Class::Set(&xs), Class::Plain] {
                for byte in 0..=255 {
                    prop_assert_eq!(left.allows(byte), member(left, byte));
                }
                for right in [Class::Range(b[0], b[1]), Class::Mask(b[2]), Class::Set(&ys), Class::Plain] {
                    let share = (0..=255).any(|x| member(left, x) && member(right, x));
                    prop_assert_eq!(left.intersects(right), share);
                    prop_assert_eq!(right.intersects(left), share);
                }
            }
        }
    }
}
