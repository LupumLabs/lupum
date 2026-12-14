//! Finite precedence-obligation graphs.

use proptest::prelude::*;

use super::{BTreeSet, Vec, alloc};

#[derive(Clone, Debug)]
pub(super) struct Obligations {
    vertices: usize,
    edges: BTreeSet<(usize, usize)>,
}

impl Obligations {
    pub(super) fn new(vertices: usize, edges: &[(usize, usize)]) -> Self {
        Self::from_edges(vertices, edges.iter().copied().collect())
    }

    pub(super) fn from_edges(vertices: usize, edges: BTreeSet<(usize, usize)>) -> Self {
        assert!(
            edges.iter().all(|&(x, y)| x < vertices && y < vertices),
            "an obligation names vertices inside the universe"
        );
        Self { vertices, edges }
    }

    pub(super) const fn vertices(&self) -> usize {
        self.vertices
    }

    pub(super) fn edges(&self) -> &BTreeSet<(usize, usize)> {
        &self.edges
    }

    /// Nonempty-path transitive closure.
    pub(super) fn reach(&self) -> Vec<Vec<bool>> {
        let mut reach = alloc::vec![alloc::vec![false; self.vertices]; self.vertices];
        for &(x, y) in &self.edges {
            reach[x][y] = true;
        }
        for via in 0..self.vertices {
            let via_row = reach[via].clone();
            for from_row in &mut reach {
                if from_row[via] {
                    for (slot, &through) in from_row.iter_mut().zip(&via_row) {
                        *slot |= through;
                    }
                }
            }
        }
        reach
    }

    pub(super) fn is_acyclic(&self) -> bool {
        let reach = self.reach();
        (0..self.vertices).all(|vertex| !reach[vertex][vertex])
    }

    pub(super) fn topological_rank(&self) -> Option<Vec<usize>> {
        let mut indegree = alloc::vec![0usize; self.vertices];
        for &(_, y) in &self.edges {
            indegree[y] += 1;
        }
        let mut rank = alloc::vec![usize::MAX; self.vertices];
        let mut ready: Vec<usize> = (0..self.vertices).filter(|&v| indegree[v] == 0).collect();
        let mut next = 0usize;
        while let Some(vertex) = ready.pop() {
            rank[vertex] = next;
            next += 1;
            for &(x, y) in &self.edges {
                if x == vertex {
                    indegree[y] -= 1;
                    if indegree[y] == 0 {
                        ready.push(y);
                    }
                }
            }
        }
        (next == self.vertices).then_some(rank)
    }
}

pub(super) fn strict_orders_containing(obligations: &Obligations) -> Vec<BTreeSet<(usize, usize)>> {
    let n = obligations.vertices;
    let pairs: Vec<(usize, usize)> = (0..n)
        .flat_map(|x| (0..n).map(move |y| (x, y)))
        .filter(|&(x, y)| x != y)
        .collect();
    let mut orders = Vec::new();
    for mask in 0u32..(1u32 << pairs.len()) {
        let relation: BTreeSet<(usize, usize)> = pairs
            .iter()
            .enumerate()
            .filter(|&(bit, _)| mask & (1 << bit) != 0)
            .map(|(_, &pair)| pair)
            .collect();
        let contains_edges = obligations.edges.iter().all(|edge| relation.contains(edge));
        let transitive = relation.iter().all(|&(x, y)| {
            relation
                .iter()
                .filter(|&&(from, _)| from == y)
                .all(|&(_, to)| relation.contains(&(x, to)))
        });
        if contains_edges && transitive {
            orders.push(relation);
        }
    }
    orders
}

pub(super) fn arb_obligations() -> impl Strategy<Value = Obligations> {
    (2..=7usize).prop_flat_map(|vertices| {
        prop::collection::btree_set((0..vertices, 0..vertices), 0..=12).prop_map(move |raw| {
            let edges = raw.into_iter().filter(|&(x, y)| x != y).collect();
            Obligations::from_edges(vertices, edges)
        })
    })
}
