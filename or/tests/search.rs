//! Compare the search to independent refinement on the disjoint union.
#![cfg(feature = "issy")]

use or::bisimulation::{
    Challenge, Comparison, SearchError, Separator, SpoilerBudget, SpoilerQuery, Steps, compare,
};
use or::{Error, Frame, Limits, Node, Resource};
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

const LIMITS: Limits = Limits {
    worlds: 64,
    labels: 2,
    atoms: 0,
    edges: 8192,
    nodes: 4096,
    cells: 32768,
    work: 1_000_000,
};
const BLANK: Challenge = Challenge {
    left: 0,
    right: 0,
    label: 0,
    from_left: false,
    target: 0,
    replies_start: 0,
    replies_len: 0,
    depth: 0,
};

fn separation_round(left: &[Steps], right: &[Steps], pair: SpoilerQuery) -> Option<usize> {
    let n = left[0].states();
    let worlds = n + right[0].states();
    let mut colors = vec![0; worlds];
    for depth in 1..=worlds {
        let mut palette = BTreeMap::new();
        let mut next = vec![];
        for i in 0..worlds {
            let (table, offset) = if i < n { (left, 0) } else { (right, n) };
            let signature: Vec<BTreeSet<_>> = table
                .iter()
                .map(|relation| {
                    (0..relation.states())
                        .filter(|&j| relation.steps(i - offset, j))
                        .map(|j| colors[offset + j])
                        .collect()
                })
                .collect();
            let fresh = palette.len();
            next.push(*palette.entry(signature).or_insert(fresh));
        }
        if next[pair.left] != next[n + pair.right] {
            return Some(depth);
        }
        if next == colors {
            return None;
        }
        colors = next;
    }
    unreachable!("a strict refinement adds at least one color")
}

fn system(masks: &[[u8; 2]]) -> [Steps; 2] {
    core::array::from_fn(|label| {
        let mut table = Steps::empty(masks.len()).unwrap();
        for (source, row) in masks.iter().enumerate() {
            for target in 0..masks.len() {
                if row[label] & (1 << target) != 0 {
                    assert!(table.connect(source, target));
                }
            }
        }
        table
    })
}

fn verify(left: &[Steps], right: &[Steps], pair: SpoilerQuery) {
    let budget = SpoilerBudget::for_sizes(left.len(), left[0].states(), right[0].states()).unwrap();
    let mut records = vec![BLANK; budget.records];
    let mut replies = vec![usize::MAX; budget.replies];
    let mut indices = vec![usize::MAX; budget.records];
    let result = compare(
        left,
        right,
        pair,
        LIMITS,
        &mut indices,
        &mut records,
        &mut replies,
    )
    .unwrap();
    let depth = separation_round(left, right, pair);
    let Comparison::Apart(graph) = result else {
        assert_eq!(depth, None);
        return;
    };
    let plan = Separator::check(left, right, pair, graph, budget, LIMITS).unwrap();
    assert_eq!(Some(plan.depth()), depth);
    let mut nodes = vec![Node::True; plan.node_count()];
    let formula = plan.write(&mut nodes, &mut indices).unwrap();
    for (table, world, expected) in [(left, pair.left, true), (right, pair.right, false)] {
        let model = Frame::from_steps(table, LIMITS).unwrap().unvalued();
        let query = model.query(formula, world, LIMITS).unwrap();
        let mut scratch = vec![false; query.required_cells()];
        assert_eq!(query.evaluate(&mut scratch, LIMITS), Ok(expected));
    }
}

proptest! {
    #[test]
    fn minimum_rank_and_executable_witness_agree_with_partition_refinement(
        l in prop::collection::vec(any::<[u8; 2]>(), 1..=7),
        r in prop::collection::vec(any::<[u8; 2]>(), 1..=7),
        p in any::<usize>(), q in any::<usize>(),
    ) {
        let pair = SpoilerQuery { left: p % l.len(), right: q % r.len() };
        verify(&system(&l), &system(&r), pair);
    }
}

#[test]
fn exhaustive_two_state_systems() {
    let table = |bits: u8| [system(&[[bits, 0], [bits >> 2, 0]])[0]];
    for l in 0..16 {
        for r in 0..16 {
            for left in 0..2 {
                for right in 0..2 {
                    verify(&table(l), &table(r), SpoilerQuery { left, right });
                }
            }
        }
    }
}

#[test]
fn a_loop_and_a_two_cycle_are_bisimilar() {
    verify(
        &system(&[[1, 0]]),
        &system(&[[2, 0], [1, 0]]),
        SpoilerQuery { left: 0, right: 1 },
    );
}

#[test]
fn late_failure_cannot_be_mistaken_for_a_fixed_point() {
    let left = system(&[[1, 0]]);
    let right = system(&[[2, 0], [0, 0]]);
    let pair = SpoilerQuery { left: 0, right: 0 };
    let run = |limits, indices, records, replies| {
        compare(
            &left,
            &right,
            pair,
            limits,
            &mut vec![0; indices],
            &mut vec![BLANK; records],
            &mut vec![0; replies],
        )
        .unwrap_err()
    };
    assert_eq!(
        run(LIMITS, 1, 2, 2),
        SearchError::Resource(Error::Scratch {
            required: 2,
            actual: 1
        })
    );
    assert_eq!(run(LIMITS, 2, 1, 2), SearchError::Records);
    assert_eq!(run(LIMITS, 2, 2, 0), SearchError::Replies);
    assert!(matches!(
        run(Limits { work: 15, ..LIMITS }, 2, 2, 2),
        SearchError::Resource(Error::Limit {
            resource: Resource::Work,
            ..
        })
    ));
    verify(&left, &right, pair);
}

#[test]
fn packed_rows_require_one_alphabet_and_consistent_worlds() {
    let one = Steps::empty(1).unwrap();
    let two = Steps::empty(2).unwrap();
    assert_eq!(
        Frame::from_steps(&[], LIMITS).unwrap_err(),
        Error::EmptyAlphabet
    );
    assert_eq!(
        Frame::from_steps(&[one, two], LIMITS).unwrap_err(),
        Error::InconsistentStates { label: 1 }
    );
    let pair = SpoilerQuery { left: 0, right: 1 };
    let reject = |left: &[Steps], right: &[Steps]| {
        compare(left, right, pair, LIMITS, &mut [], &mut [], &mut []).unwrap_err()
    };
    assert_eq!(reject(&[one], &[one, one]), SearchError::Alphabet);
    assert_eq!(reject(&[one], &[one]), SearchError::Right(Error::World(1)));
}
