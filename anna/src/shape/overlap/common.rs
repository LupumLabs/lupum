//! Two independent extrema. The longest equal value can be shorter
//! than a prefix shared by two values that eventually diverge.

#[derive(Clone, Copy, Default)]
pub(super) struct Common {
    prefix: usize,
    pub(super) whole: Option<usize>,
}

impl Common {
    pub(super) fn equal(n: usize) -> Self {
        Self {
            prefix: n,
            whole: Some(n),
        }
    }

    pub(super) fn diverge(n: usize) -> Self {
        Self {
            prefix: n,
            whole: None,
        }
    }

    pub(super) fn or(self, other: Self) -> Self {
        let whole = match (self.whole, other.whole) {
            (Some(x), Some(y)) => Some(longer(x, y)),
            (None, n) | (n, None) => n,
        };
        Self {
            prefix: longer(self.prefix, other.prefix),
            whole,
        }
    }

    /// Only a common whole can advance both writers to the next field.
    pub(super) fn then(self, next: Self) -> Self {
        let Some(n) = self.whole else { return self };
        let prefix = longer(self.prefix, n.saturating_add(next.prefix));
        let Some(k) = next.whole else {
            return Self::diverge(prefix);
        };
        Self {
            prefix,
            whole: Some(n.saturating_add(k)),
        }
    }

    pub(super) fn prepend(self, n: usize) -> Self {
        Self::equal(n).then(self)
    }

    pub(super) fn capped(self) -> usize {
        self.prefix.min(isize::MAX as usize)
    }
}

// Keep this comparison explicit. The pinned extractor cannot lower Ord::max.
fn longer(x: usize, y: usize) -> usize {
    if x < y { y } else { x }
}

impl Common {
    pub(super) fn booleans() -> Self {
        Self::equal(5)
    }

    /// A minus can only match a minus. Nonnegative i64 values have
    /// at most 19 digits, while each full domain has a 20-byte spelling.
    pub(super) fn integers(left_signed: bool, right_signed: bool) -> Self {
        Self::equal(if left_signed == right_signed { 20 } else { 19 })
    }
}

// The pinned extractor supports checked multiplication directly.
fn repeated(bytes: usize, count: usize) -> usize {
    match bytes.checked_mul(count) {
        Some(total) => total,
        None => usize::MAX,
    }
}

impl Common {
    pub(super) fn texts(m: usize, n: usize) -> Self {
        // A six-byte control escape per character attains the maximum.
        Self::equal(repeated(6, m.min(n)).saturating_add(2))
    }

    pub(super) fn hexes(m: usize, n: usize) -> Self {
        if m == n {
            Self::equal(m.saturating_add(2))
        } else {
            Self::diverge(m.min(n).saturating_add(1))
        }
    }

    pub(super) fn text_hex(chars: usize, digits: usize) -> Self {
        if chars >= digits {
            Self::equal(digits.saturating_add(2))
        } else {
            Self::diverge(chars.saturating_add(1))
        }
    }
}

impl Common {
    /// The opening quote always matches. The closing quote matches only
    /// if the two writers finish the name at the same byte.
    fn named(bytes: usize, complete: bool) -> Self {
        if complete {
            Self::equal(bytes + 2)
        } else {
            Self::diverge(bytes + 1)
        }
    }

    pub(super) fn quoted(x: &[u8], y: &[u8]) -> Self {
        let end = x.len().min(y.len());
        let mut n = 0;
        while n < end {
            if x[n] != y[n] {
                return Self::named(n, false);
            }
            n += 1;
        }
        Self::named(n, x.len() == y.len())
    }

    pub(super) fn name_hex(name: &[u8], digits: usize) -> Self {
        let end = name.len().min(digits);
        let mut n = 0;
        while n < end {
            if !matches!(name[n], b'0'..=b'9' | b'a'..=b'f') {
                return Self::named(n, false);
            }
            n += 1;
        }
        Self::named(n, name.len() == digits)
    }
}

impl Common {
    /// The caller supplies the bytes of a plain str. Count UTF-8 leading bytes
    /// so the cut falls at a character boundary, even for a multibyte name.
    pub(super) fn name_text(name: &[u8], mut left: usize) -> Self {
        let mut n = 0;
        while n < name.len() {
            if !matches!(name[n], 0x80..=0xbf) {
                if left == 0 {
                    return Self::named(n, false);
                }
                left -= 1;
            }
            n += 1;
        }
        Self::named(n, true)
    }
}

impl Common {
    pub(super) fn lists(m: usize, n: usize, compare_item: impl FnOnce() -> Self) -> Self {
        let count = m.min(n);
        let empty = Self::equal(2);
        if count == 0 {
            return empty;
        }
        let item = compare_item();
        // Only equal whole items, each followed by a comma, can precede
        // the last potentially divergent item.
        let stride = match item.whole {
            Some(bytes) => bytes.saturating_add(1),
            None => 0,
        };
        let preceding = repeated(stride, count - 1);
        empty.or(item
            .then(Self::equal(1))
            .prepend(preceding.saturating_add(1)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, string::String, vec::Vec};
    use proptest::prelude::*;

    fn compare(left: &[String], right: &[String]) -> Common {
        let mut best = Common::default();
        for a in left {
            for b in right {
                let n = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
                let pair = if a == b {
                    Common::equal(n)
                } else {
                    Common::diverge(n)
                };
                best = best.or(pair);
            }
        }
        best
    }

    fn arrays(left: &[String], right: &[String]) -> Vec<String> {
        left.iter()
            .flat_map(|a| right.iter().map(move |b| format!("[{a},{b}]")))
            .collect()
    }

    #[test]
    fn a_divergence_cannot_advance_and_a_common_empty_value_can() {
        let suffix = Common::equal(6);
        assert_eq!(Common::diverge(0).then(suffix).whole, None);
        assert_eq!(Common::equal(0).then(suffix).whole, Some(6));
        let first = Common::equal(2).or(Common::diverge(14));
        let both = first.then(suffix);
        assert_eq!((both.capped(), both.whole), (14, Some(8)));
        let full = both.prepend(usize::MAX);
        assert_eq!(full.capped(), isize::MAX as usize);
        assert_eq!(full.whole, Some(usize::MAX));
    }

    #[test]
    fn comparing_a_forced_empty_array_never_visits_its_item() {
        for (m, n) in [(0, 0), (0, usize::MAX), (usize::MAX, 0)] {
            let best = Common::lists(m, n, || panic!("unreachable item"));
            assert_eq!((best.capped(), best.whole), (2, Some(2)));
        }
    }

    fn lists(items: &[String], limit: usize) -> Vec<String> {
        let mut words = alloc::vec![String::from("[]")];
        let mut prev = alloc::vec![String::new()];
        for _ in 0..limit {
            let mut next = Vec::new();
            for stem in prev {
                for x in items {
                    let sep = if stem.is_empty() { "" } else { "," };
                    let body = format!("{stem}{sep}{x}");
                    words.push(format!("[{body}]"));
                    next.push(body);
                }
            }
            prev = next;
        }
        words
    }

    fn counts() -> impl Strategy<Value = Vec<String>> {
        proptest::collection::vec("[1-3]{1,5}", 1..5)
    }

    proptest! {
        #[test]
        fn a_shared_unicode_stem_can_end_at_any_byte(
            stem in r#"[^"\\\x00-\x1f]{0,30}"#,
            x in r#"[^"\\\x00-\x1f]{0,8}"#,
            y in r#"[^"\\\x00-\x1f]{0,8}"#,
        ) {
            let a = format!("{stem}{x}");
            let b = format!("{stem}{y}");
            let left = serde_json::to_string(&a).unwrap();
            let right = serde_json::to_string(&b).unwrap();
            let best = Common::quoted(a.as_bytes(), b.as_bytes());
            prop_assert_eq!(best.whole, (left == right).then_some(left.len()));
            prop_assert_eq!(best.capped(),
                left.bytes().zip(right.bytes()).take_while(|(x,y)| x == y).count());
        }

        #[test]
        fn plain_names_count_characters_and_share_their_encoded_bytes(
            key in r#"[^"\\\x00-\x1f]{0,36}"#, limit in 0usize..40,
        ) {
            let result = Common::name_text(key.as_bytes(), limit);
            let text: String = key.chars().take(limit).collect();
            let left = serde_json::to_string(&key).unwrap();
            let right = serde_json::to_string(&text).unwrap();
            prop_assert_eq!(result.whole, (left == right).then_some(left.len()));
            prop_assert_eq!(result.capped(),
                left.bytes().zip(right.bytes()).take_while(|(x,y)| x == y).count());
        }

        #[test]
        fn list_maxima_match_both_independent_count_bounds(
            a in counts(), b in counts(), m in 0usize..4, n in 0usize..4,
        ) {
            let summary = Common::lists(m, n, || compare(&a, &b));
            let all_pairs = compare(&lists(&a, m), &lists(&b, n));
            prop_assert_eq!(summary.capped(), all_pairs.capped());
            prop_assert_eq!(summary.whole, all_pairs.whole);
        }

        #[test]
        fn separated_fields_match_concrete_paired_arrays(
            a in counts(), b in counts(), c in counts(), d in counts(),
        ) {
            let lengths = compare(&a, &c)
                .then(Common::equal(1))
                .then(compare(&b, &d))
                .then(Common::equal(1))
                .prepend(1);
            let left = arrays(&a, &b);
            let right = arrays(&c, &d);
            let mut shared = 0;
            let mut whole = None;
            for x in &left {
                for y in &right {
                    let n = x.bytes().zip(y.bytes()).take_while(|(l, r)| l == r).count();
                    shared = shared.max(n);
                    if x == y {
                        whole = whole.max(Some(x.len()));
                    }
                }
            }
            prop_assert_eq!(lengths.capped(), shared);
            prop_assert_eq!(lengths.whole, whole);
        }
    }
}
