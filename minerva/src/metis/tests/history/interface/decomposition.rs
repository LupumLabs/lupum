//! Two-component boundary decomposition model.

use proptest::prelude::*;

use super::{BTreeSet, Obligations, Vec};

/// A normalized decomposition has disjoint interiors and declared shared boundaries.
#[derive(Clone, Debug)]
pub(super) struct Decomposition {
    vertices: usize,
    owner: Vec<Option<usize>>,
    local_edges: [BTreeSet<(usize, usize)>; 2],
    cross_edges: BTreeSet<(usize, usize)>,
}

impl Decomposition {
    pub(super) fn from_parts(
        vertices: usize,
        owner: Vec<Option<usize>>,
        local_edges: [BTreeSet<(usize, usize)>; 2],
        cross_edges: BTreeSet<(usize, usize)>,
    ) -> Self {
        Self {
            vertices,
            owner,
            local_edges,
            cross_edges,
        }
    }

    pub(super) fn global(&self) -> Obligations {
        let mut edges = self.cross_edges.clone();
        for component in &self.local_edges {
            edges.extend(component.iter().copied());
        }
        Obligations::from_edges(self.vertices, edges)
    }

    pub(super) fn boundary_summary(&self, component: usize) -> BTreeSet<(usize, usize)> {
        let local = Obligations::from_edges(self.vertices, self.local_edges[component].clone());
        let reach = local.reach();
        (0..self.vertices)
            .flat_map(|x| (0..self.vertices).map(move |y| (x, y)))
            .filter(|&(x, y)| reach[x][y] && self.owner[x].is_none() && self.owner[y].is_none())
            .collect()
    }

    pub(super) fn summary(&self) -> Obligations {
        let mut edges = self.cross_edges.clone();
        edges.extend(self.boundary_summary(0));
        edges.extend(self.boundary_summary(1));
        Obligations::from_edges(self.vertices, edges)
    }

    pub(super) fn local(&self, component: usize) -> Obligations {
        Obligations::from_edges(self.vertices, self.local_edges[component].clone())
    }
}

pub(super) fn arb_decomposition() -> impl Strategy<Value = Decomposition> {
    (3..=7usize)
        .prop_flat_map(|vertices| {
            let owner = prop::collection::vec(
                prop_oneof![Just(None), Just(Some(0usize)), Just(Some(1usize))],
                vertices,
            );
            let raw_edges = prop::collection::btree_set((0..vertices, 0..vertices), 0..=14);
            (Just(vertices), owner, raw_edges)
        })
        .prop_map(|(vertices, owner, raw_edges)| {
            let mut local_edges = [BTreeSet::new(), BTreeSet::new()];
            let mut cross_edges = BTreeSet::new();
            for (x, y) in raw_edges {
                if x == y {
                    continue;
                }
                match (owner[x], owner[y]) {
                    (Some(a), Some(b)) if a == b => {
                        let _ = local_edges[a].insert((x, y));
                    }
                    (Some(_), Some(_)) => {}
                    (Some(a), None) | (None, Some(a)) => {
                        let _ = local_edges[a].insert((x, y));
                    }
                    (None, None) => {
                        let _ = cross_edges.insert((x, y));
                    }
                }
            }
            Decomposition::from_parts(vertices, owner, local_edges, cross_edges)
        })
}
