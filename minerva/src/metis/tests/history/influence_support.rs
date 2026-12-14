extern crate alloc;

use crate::metis::Influence;
use alloc::vec::Vec;
use proptest::prelude::*;

pub(crate) fn graph(stations: usize, edges: &[(usize, usize)]) -> Influence {
    let mut graph = Influence::identity(stations).expect("in range");
    for &(source, reader) in edges {
        assert!(graph.connect(reader, source), "edge in range");
    }
    graph
}

pub(crate) fn star(stations: usize, centre: usize) -> Influence {
    let mut graph = Influence::identity(stations).expect("in range");
    for leaf in 0..stations {
        assert!(
            graph.connect(centre, leaf) && graph.connect(leaf, centre),
            "in range"
        );
    }
    graph
}

pub(crate) fn arb_influence(stations: usize) -> impl Strategy<Value = Influence> {
    proptest::collection::vec(0..(1u64 << stations), stations).prop_map(move |rows| {
        let mut graph = Influence::identity(stations).expect("in range");
        for (reader, row) in rows.into_iter().enumerate() {
            for source in 0..stations {
                if row & (1 << source) != 0 {
                    assert!(graph.connect(reader, source), "in range");
                }
            }
        }
        graph
    })
}

pub(crate) fn arb_permutation(stations: usize) -> impl Strategy<Value = Vec<usize>> {
    Just(()).prop_perturb(move |(), mut rng| {
        let mut permutation: Vec<usize> = (0..stations).collect();
        for k in (1..stations).rev() {
            let j = usize::try_from(rng.next_u32()).expect("fits") % (k + 1);
            permutation.swap(k, j);
        }
        permutation
    })
}
