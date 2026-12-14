extern crate alloc;
extern crate std;

use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;
use proptest::prelude::*;

use crate::metis::{
    PetriInvariant, PetriInvariantError as Refused, PetriLimits, PetriNet, PetriTransition,
};

const LIMITS: PetriLimits = PetriLimits {
    places: 8,
    transitions: 8,
};

#[test]
fn a_changed_weighted_sum_is_refused() {
    let transitions = [
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        },
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 2],
        },
    ];
    let net = PetriNet::check(&[1, 0], &transitions, LIMITS).unwrap();
    assert_eq!(
        PetriInvariant::check(net, &[1, 1]).unwrap_err(),
        Refused::Unbalanced { action: 1 }
    );
    assert_eq!(
        PetriInvariant::check(net, &[2, 1]).unwrap_err(),
        Refused::Unbalanced { action: 0 }
    );
    assert_eq!(
        PetriInvariant::check(net, &[1]).unwrap_err(),
        Refused::Width
    );
    let zero = PetriInvariant::check(net, &[0, 0]).unwrap();
    assert_eq!(zero.conserved(), 0);
}

#[test]
fn sums_past_u128_are_refused_not_rounded() {
    let wide = [u64::MAX, u64::MAX];
    let transitions = [PetriTransition {
        pre: &wide,
        post: &wide,
    }];
    let net = PetriNet::check(&[0, 0], &transitions, LIMITS).unwrap();
    assert_eq!(
        PetriInvariant::check(net, &wide).unwrap_err(),
        Refused::Overflow { action: 0 }
    );
    let single = PetriInvariant::check(net, &[u64::MAX, 0]).unwrap();
    let product = u128::from(u64::MAX) * u128::from(u64::MAX);
    assert_eq!(single.weight(&[u64::MAX, u64::MAX]), Some(product));
    assert_eq!(single.weight(&[u64::MAX]), None);

    let initial = PetriNet::check(&wide, &[], LIMITS).unwrap();
    assert_eq!(
        PetriInvariant::check(initial, &wide).unwrap_err(),
        Refused::InitialOverflow
    );
    let fits = PetriInvariant::check(initial, &[u64::MAX, 0]).unwrap();
    assert_eq!(fits.conserved(), product);

    let empty = PetriNet::check(&[0, 0], &[], LIMITS).unwrap();
    let heavy = PetriInvariant::check(empty, &wide).unwrap();
    assert_eq!(heavy.conserved(), 0);
    assert_eq!(heavy.weight(&wide), None);
}

// Action `a` moves `amounts[a]` tokens from cell `a` to the next cell of the ring.
fn ring(amounts: &[u64]) -> Vec<(Vec<u64>, Vec<u64>)> {
    let cells = amounts.len();
    (0..cells)
        .map(|action| {
            let mut pre = vec![0; cells];
            let mut post = vec![0; cells];
            pre[action] = amounts[action];
            post[(action + 1) % cells] += amounts[action];
            (pre, post)
        })
        .collect()
}

proptest! {
    #[test]
    fn ring_transfers_keep_the_total_of_each_reached_marking(
        cells in prop::collection::vec((0..4_u64, 1..3_u64), 1..6),
        actions in prop::collection::vec(0..6_usize, 0..24),
    ) {
        let initial: Vec<_> = cells.iter().map(|cell| cell.0).collect();
        let amounts: Vec<_> = cells.iter().map(|cell| cell.1).collect();
        let rows = ring(&amounts);
        let transitions: Vec<_> = rows
            .iter()
            .map(|(pre, post)| PetriTransition { pre, post })
            .collect();
        let net = PetriNet::check(&initial, &transitions, LIMITS).unwrap();
        let ones = vec![1; cells.len()];
        let total = PetriInvariant::check(net, &ones).unwrap();
        prop_assert_eq!(total.conserved(), initial.iter().copied().map(u128::from).sum::<u128>());
        let mut execution = net.start((), u64::MAX).unwrap();
        for action in actions {
            let action = action % cells.len();
            if execution.enabled(action) == Ok(true) {
                execution
                    .prepare(action)
                    .unwrap()
                    .apply(|_, (), _| Ok::<_, Infallible>(()))
                    .unwrap();
            }
            prop_assert_eq!(total.weight(execution.marking()), Some(total.conserved()));
        }
    }

    #[test]
    fn check_accepts_exactly_the_balanced_weights(
        rows in prop::collection::vec(
            prop::collection::vec((0..3_u64, 0..3_u64), 3),
            0..4,
        ),
        weights in prop::collection::vec(0..3_u64, 3),
    ) {
        let pre: Vec<Vec<_>> = rows.iter().map(|row| row.iter().map(|arc| arc.0).collect()).collect();
        let post: Vec<Vec<_>> = rows.iter().map(|row| row.iter().map(|arc| arc.1).collect()).collect();
        let transitions: Vec<_> = pre
            .iter()
            .zip(&post)
            .map(|(pre, post)| PetriTransition { pre, post })
            .collect();
        let net = PetriNet::check(&[0; 3], &transitions, LIMITS).unwrap();
        let weigh = |row: &[u64]| row.iter().zip(&weights).map(|(&x, &w)| x * w).sum::<u64>();
        let first_unbalanced = (0..rows.len()).find(|&action| weigh(&pre[action]) != weigh(&post[action]));
        let expected = first_unbalanced.map_or(Ok(0), |action| Err(Refused::Unbalanced { action }));
        prop_assert_eq!(PetriInvariant::check(net, &weights).map(|invariant| invariant.conserved()), expected);
    }
}
