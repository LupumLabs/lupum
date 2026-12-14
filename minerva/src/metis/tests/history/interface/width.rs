//! Exact threshold encoding for chain-covered partial orders.

use proptest::prelude::*;

use super::{Obligations, Vec};

#[derive(Clone, Debug)]
pub(super) struct ChainCovered {
    lengths: Vec<usize>,
    offsets: Vec<usize>,
    graph: Obligations,
}

type CrossEdge = ((usize, usize), (usize, usize));

impl ChainCovered {
    fn build(lengths: &[usize], cross: &[CrossEdge]) -> Self {
        let mut offsets = Vec::with_capacity(lengths.len());
        let mut total = 0usize;
        for &length in lengths {
            offsets.push(total);
            total += length;
        }
        let mut edges = Vec::new();
        for (chain, &length) in lengths.iter().enumerate() {
            for index in 1..length {
                edges.push((offsets[chain] + index - 1, offsets[chain] + index));
            }
        }
        for &((from_chain, from_index), (to_chain, to_index)) in cross {
            edges.push((
                offsets[from_chain] + from_index,
                offsets[to_chain] + to_index,
            ));
        }
        Self {
            lengths: lengths.to_vec(),
            offsets: offsets.clone(),
            graph: Obligations::new(total, &edges),
        }
    }

    pub(super) fn thresholds_are_exact(&self) -> bool {
        let reach = self.graph.reach();
        reach.iter().all(|row| {
            self.lengths.iter().enumerate().all(|(chain, &length)| {
                let threshold = (0..length).find(|&index| row[self.offsets[chain] + index]);
                (0..length).all(|index| {
                    let above = row[self.offsets[chain] + index];
                    let decoded = threshold.is_some_and(|first| index >= first);
                    above == decoded
                })
            })
        })
    }
}

/// Chain covers with forward cross edges under one global stratum.
pub(super) fn arb_chain_covered() -> impl Strategy<Value = ChainCovered> {
    prop::collection::vec(1..=4usize, 1..=4)
        .prop_flat_map(|lengths| {
            let chains = lengths.len();
            let raw_cross =
                prop::collection::vec(((0..chains, 0..4usize), (0..chains, 0..4usize)), 0..=8);
            (Just(lengths), raw_cross)
        })
        .prop_map(|(lengths, raw_cross)| {
            let cross = raw_cross
                .into_iter()
                .filter(|&((fc, fi), (tc, ti))| {
                    fc != tc && fi < lengths[fc] && ti < lengths[tc] && fi < ti
                })
                .collect::<Vec<CrossEdge>>();
            ChainCovered::build(&lengths, &cross)
        })
}
