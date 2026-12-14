#![no_std]
extern crate alloc;
use alloc::collections::BTreeMap;

pub fn owned(entries: BTreeMap<u32, u32>) -> u32 {
    let mut result = 0u32;
    for (key, value) in entries {
        result = result.wrapping_add(key).wrapping_add(value);
    }
    result
}

pub fn borrowed(values: &[u32]) -> u32 {
    let mut result = 0u32;
    for value in values.iter().copied() {
        result = result.wrapping_add(value);
    }
    result
}

pub fn combined(entries: BTreeMap<u32, u32>, values: &[u32]) -> u32 {
    owned(entries).wrapping_add(borrowed(values))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_iterator_contacts_compose() {
        let entries = BTreeMap::from([(1, 2), (3, 4)]);
        assert_eq!(owned(entries.clone()), 10);
        assert_eq!(borrowed(&[5, 6]), 11);
        assert_eq!(combined(entries, &[5, 6]), 21);
        assert_eq!(combined(BTreeMap::new(), &[]), 0);
    }

    #[test]
    fn arithmetic_is_total_at_word_boundaries() {
        assert_eq!(combined(BTreeMap::from([(u32::MAX, 1)]), &[u32::MAX, 1]), 0);
    }
}
