//! actual causal caller histories against scalar observations.
//! The covering histories exercise advancement, not the buffer's event selection.
use crate::metis::{Causal, Gate, VersionVector};

fn vector(x: u64, y: u64) -> VersionVector {
    let mut v = VersionVector::new();
    v.observe(7, x);
    v.observe(u32::MAX, y);
    v
}

#[test]
fn covering_advance_histories_reach_the_least_upper_bound() {
    let words: [&[usize]; 6] = [
        &[0, 1],
        &[1, 0],
        &[0, 0, 1],
        &[1, 1, 0],
        &[0, 1, 0, 1],
        &[1, 0, 1, 0],
    ];
    for seed in 0..9 {
        for left in 0..9 {
            for right in 0..9 {
                let inputs = [vector(left / 3, left % 3), vector(right / 3, right % 3)];
                let expected = vector(
                    (seed / 3).max(left / 3).max(right / 3),
                    (seed % 3).max(left % 3).max(right % 3),
                );
                for word in words {
                    let mut state = vector(seed / 3, seed % 3);
                    for &i in word {
                        Causal::advance(&mut state, 99, &inputs[i]);
                    }
                    assert_eq!(
                        state, expected,
                        "seed={seed}, inputs=({left},{right}), {word:?}"
                    );
                    for upper in 0..9 {
                        let upper = vector(upper / 3, upper % 3);
                        let is_fixed = inputs.iter().all(|input| {
                            let mut advanced = upper.clone();
                            Causal::advance(&mut advanced, 99, input);
                            advanced == upper
                        });
                        if vector(seed / 3, seed % 3).is_at_most(&upper) && is_fixed {
                            assert!(state.is_at_most(&upper));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn coverage_is_required_and_whole_targets_can_raise_several_coordinates() {
    let inputs = [vector(2, 3), vector(5, 1)];
    let mut state = VersionVector::new();
    Causal::advance(&mut state, 7, &inputs[0]);
    assert_eq!(
        state,
        vector(2, 3),
        "one call writes both target coordinates"
    );
    Causal::advance(&mut state, 7, &inputs[0]);
    assert_eq!(
        state,
        vector(2, 3),
        "repeating one input does not cover the family"
    );
    Causal::advance(&mut state, u32::MAX, &inputs[1]);
    assert_eq!(state, vector(5, 3));
}

#[test]
fn deliverable_advance_is_one_sender_step_and_the_ceiling_is_stable() {
    for count in [0, 1, u64::MAX - 1] {
        let mut state = vector(count, 9);
        let deps = vector(count + 1, 8);
        assert!(Causal::deliverable(&state, 7, &deps));
        Causal::advance(&mut state, 7, &deps);
        assert_eq!(state, vector(count + 1, 9));
    }
    let mut state = vector(u64::MAX, 9);
    let deps = vector(u64::MAX, u64::MAX);
    assert!(!Causal::deliverable(&state, 7, &deps));
    // The mutation is defined independently of eligibility; these remain distinct contracts.
    Causal::advance(&mut state, 7, &deps);
    assert_eq!(state, deps);
}
