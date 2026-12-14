//! Finite existential edge-family enumeration.

use proptest::prelude::*;

use super::{BTreeSet, Obligations, Vec};

/// Alternative edge sets of which exactly one must be selected.
pub(super) type Alternatives = Vec<BTreeSet<(usize, usize)>>;

pub(super) fn selections(vertices: usize, obligations: &[Alternatives]) -> Vec<Obligations> {
    let mut unions = Vec::from([BTreeSet::new()]);
    for alternatives in obligations {
        let mut next = Vec::new();
        for chosen in unions {
            for alternative in alternatives {
                let mut union = chosen.clone();
                union.extend(alternative.iter().copied());
                next.push(union);
            }
        }
        unions = next;
    }
    unions
        .into_iter()
        .map(|edges| Obligations::from_edges(vertices, edges))
        .collect()
}

pub(super) fn raw_union(vertices: usize, obligations: &[Alternatives]) -> Obligations {
    let mut edges = BTreeSet::new();
    for alternatives in obligations {
        for alternative in alternatives {
            edges.extend(alternative.iter().copied());
        }
    }
    Obligations::from_edges(vertices, edges)
}

pub(super) fn arb_existential() -> impl Strategy<Value = (usize, Vec<Alternatives>)> {
    (3..=6usize).prop_flat_map(|vertices| {
        let alternative = prop::collection::btree_set((0..vertices, 0..vertices), 1..=3).prop_map(
            move |raw| -> BTreeSet<(usize, usize)> {
                raw.into_iter().filter(|&(x, y)| x != y).collect()
            },
        );
        let obligation = prop::collection::vec(alternative, 1..=3);
        (Just(vertices), prop::collection::vec(obligation, 1..=3))
    })
}
