//! Semantic interface lower bounds independent of order width.

use super::{BTreeSet, Vec};

/// Membership under every continuation up to `depth`.
fn signature(history: &[bool], depth: usize, member: &dyn Fn(&[bool]) -> bool) -> Vec<bool> {
    let mut signature = Vec::new();
    for length in 0..=depth {
        for mask in 0u32..(1u32 << length) {
            let mut word = history.to_vec();
            for bit in 0..length {
                word.push(mask & (1 << bit) != 0);
            }
            signature.push(member(&word));
        }
    }
    signature
}

fn classes(length: usize, depth: usize, member: &dyn Fn(&[bool]) -> bool) -> usize {
    let mut classes = BTreeSet::new();
    for mask in 0u32..(1u32 << length) {
        let history: Vec<bool> = (0..length).map(|bit| mask & (1 << bit) != 0).collect();
        let _ = classes.insert(signature(&history, depth, member));
    }
    classes.len()
}

pub(super) fn assert_safety_property_classes() {
    let safe = |word: &[bool]| word.iter().all(|&bit| !bit);
    assert_eq!(classes(4, 3, &safe), 2);
    let constant = |_: &[bool]| true;
    assert_eq!(classes(4, 3, &constant), 1);
}

pub(super) fn assert_positional_property_classes() {
    for k in 1..=4usize {
        let kth_from_end = move |word: &[bool]| word.len() >= k && word[word.len() - k];
        assert_eq!(classes(k + 1, k, &kth_from_end), 1 << k);
        assert_eq!(classes(k + 2, k, &kth_from_end), 1 << k);
    }
}
