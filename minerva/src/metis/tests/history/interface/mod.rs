//! The order-interface laws (S404, ruling R-122).
//!
//! R-120 proved the fixed-witness DAG certificate and R-121 proved the
//! boundary-composition theorem as documentation deductions. This module is
//! their executable model, plus the S404 exact-interface laws absorbed from
//! the brief after local re-derivation. The model is a finite directed
//! graph over an abstract configuration universe: the theorems are finite
//! graph theorems and start only after a consumer fixes its semantics, so
//! nothing here touches a public surface. The semantic pins at the bottom
//! bound what the order layer can never compress.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

mod decomposition;
mod existential;
mod graph;
mod residual;
mod width;

use decomposition::{Decomposition, arb_decomposition};
use existential::{arb_existential, raw_union, selections};
use graph::{Obligations, arb_obligations, strict_orders_containing};

#[test]
fn test_a_safety_property_has_two_residual_classes() {
    residual::assert_safety_property_classes();
}

#[test]
fn test_positional_properties_have_exponentially_many_residual_classes() {
    residual::assert_positional_property_classes();
}

/// The exhibits' evidence budget: generous beside every directed interval.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// Builds an identity literal.
fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

// --- The R-120 DAG certificate, executable ------------------------------

proptest! {
    /// A compatible strict partial order exists exactly when the required
    /// graph is acyclic; a topological rank validates every edge with one
    /// local inequality, and a cycle refutes every candidate order at once.
    #[test]
    fn prop_the_required_graph_admits_an_order_exactly_when_a_rank_exists(
        obligations in arb_obligations(),
    ) {
        let reach = obligations.reach();
        if let Some(rank) = obligations.topological_rank() {
            prop_assert!(obligations.is_acyclic());
            for &(x, y) in obligations.edges() {
                prop_assert!(rank[x] < rank[y]);
            }
            // The closure is itself the least witness: irreflexive,
            // transitive, and containing every required edge.
            for (vertex, row) in reach.iter().enumerate() {
                prop_assert!(!row[vertex]);
            }
            for from in 0..obligations.vertices() {
                for via in 0..obligations.vertices() {
                    for to in 0..obligations.vertices() {
                        if reach[from][via] && reach[via][to] {
                            prop_assert!(reach[from][to]);
                        }
                    }
                }
            }
        } else {
            prop_assert!(!obligations.is_acyclic());
            let reflexive = reach.iter().enumerate().any(|(vertex, row)| row[vertex]);
            prop_assert!(reflexive);
        }
    }
}

/// At exhaustive scale the closure is the least compatible order: it is
/// contained in every strict partial order that contains the edges, and it
/// is one of them when the graph is a DAG.
#[test]
fn test_the_closure_is_the_least_compatible_order_at_exhaustive_scale() {
    let cases: &[&[(usize, usize)]] = &[
        &[(0, 1), (1, 2)],
        &[(0, 1), (0, 2), (2, 3)],
        &[(0, 1), (1, 2), (2, 3)],
        &[(0, 2), (1, 2), (2, 3)],
    ];
    for edges in cases {
        let obligations = Obligations::new(4, edges);
        assert!(obligations.is_acyclic());
        let reach = obligations.reach();
        let closure: BTreeSet<(usize, usize)> = (0..4)
            .flat_map(|x| (0..4).map(move |y| (x, y)))
            .filter(|&(x, y)| reach[x][y])
            .collect();
        let orders = strict_orders_containing(&obligations);
        assert!(orders.contains(&closure));
        for order in &orders {
            assert!(closure.is_subset(order));
        }
    }
}

/// The configuration universe of a shipped interval orders by strict
/// inclusion, and retaining a strict descendant to prune its own ancestor
/// reverses one required inclusion edge into a two-cycle: the R-120
/// corollary, anchored on the walk's own down-sets.
#[test]
fn test_a_cutoff_against_inclusion_is_a_two_cycle() {
    // Two concurrent events: the interval of the R-118 exhibit.
    let first = event(20, 1, &[(1, 1)], 0);
    let second = event(10, 2, &[(2, 1)], 1);
    let history = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second], BUDGET)
        .expect("independent events validate above bottom");

    // The four reachable configurations, walked rather than assumed.
    let mut configurations: BTreeSet<BTreeSet<Dot>> = BTreeSet::new();
    let _ = configurations.insert(BTreeSet::new());
    for opening in [dot(1, 1), dot(2, 1)] {
        let mut walk = history.walk();
        let _ = walk
            .deliver(opening)
            .expect("either concurrent event is a lawful first step");
        let _ = configurations.insert(walk.delivered().collect());
        let remaining = walk
            .frontier()
            .next()
            .expect("one concurrent event remains");
        let _ = walk
            .deliver(remaining)
            .expect("the remaining concurrent event is deliverable");
        let _ = configurations.insert(walk.delivered().collect());
    }
    let universe: Vec<BTreeSet<Dot>> = configurations.into_iter().collect();
    assert_eq!(universe.len(), 4);

    // Required inclusion edges alone are a DAG, and any rank respects them.
    let inclusion: Vec<(usize, usize)> = (0..universe.len())
        .flat_map(|x| (0..universe.len()).map(move |y| (x, y)))
        .filter(|&(x, y)| x != y && universe[x].is_subset(&universe[y]))
        .collect();
    let required = Obligations::new(universe.len(), &inclusion);
    let rank = required
        .topological_rank()
        .expect("strict inclusion is acyclic");
    for &(x, y) in required.edges() {
        assert!(rank[x] < rank[y]);
    }

    // Select a cutoff that retains the full configuration and prunes its
    // own ancestor: the cutoff edge reverses a required inclusion edge.
    let ancestor = universe
        .iter()
        .position(|c| c.len() == 1)
        .expect("a singleton exists");
    let descendant = universe
        .iter()
        .position(|c| c.len() == 2)
        .expect("the top exists");
    let mut edges = inclusion;
    edges.push((descendant, ancestor));
    let reversed = Obligations::new(universe.len(), &edges);
    assert!(!reversed.is_acyclic());
    assert!(reversed.topological_rank().is_none());
}

// --- The R-121 boundary composition theorem, executable ------------------

proptest! {
    /// The R-121 boundary-cycle theorem: under a normalized decomposition,
    /// the whole required graph is acyclic exactly when every component is
    /// locally acyclic and the union of the exact boundary summaries and
    /// the cross edges is acyclic. The local conjunct is load-bearing: an
    /// interior-only cycle is invisible to every boundary summary, which is
    /// why R-121's cycle flag survives every hide.
    #[test]
    fn prop_the_boundary_summary_decides_the_global_dag(
        decomposition in arb_decomposition(),
    ) {
        let locally_acyclic = decomposition.local(0).is_acyclic()
            && decomposition.local(1).is_acyclic();
        prop_assert_eq!(
            decomposition.global().is_acyclic(),
            locally_acyclic && decomposition.summary().is_acyclic()
        );
    }
}

/// An undeclared shared interior splices two local paths into a phantom
/// global cycle that no boundary summary reports: the theorem's
/// normalization premise is load-bearing, not hygiene.
#[test]
fn test_an_undeclared_shared_interior_splices_an_invisible_cycle() {
    // Vertices 0 and 1 are declared boundaries; vertex 2 is claimed as
    // interior by both components, violating disjointness.
    let shared = Decomposition::from_parts(
        3,
        alloc::vec![None, None, Some(0)],
        [
            core::iter::once((0usize, 2usize)).collect(),
            core::iter::once((2usize, 1usize)).collect(),
        ],
        core::iter::once((1usize, 0usize)).collect(),
    );
    // Neither component alone connects boundary to boundary, so the
    // composed summary sees only the cross edge and stays acyclic.
    assert!(shared.boundary_summary(0).is_empty());
    assert!(shared.boundary_summary(1).is_empty());
    assert!(shared.summary().is_acyclic());
    // The whole graph splices 0 -> 2 -> 1 -> 0 at the shared vertex.
    assert!(!shared.global().is_acyclic());
}

// --- The quotient laws, executable ---------------------------------------

/// Contracts a class of vertices onto one representative. When `lift` is
/// set, every edge incident to a merged vertex is re-attached to the
/// representative; otherwise only edges already incident to the surviving
/// representative remain, the exact partial lift R-121 refuses.
fn contract(
    obligations: &Obligations,
    class: &BTreeSet<usize>,
    representative: usize,
    lift: bool,
) -> Obligations {
    assert!(class.contains(&representative));
    let rename = |vertex: usize| {
        if class.contains(&vertex) {
            representative
        } else {
            vertex
        }
    };
    let edges = obligations
        .edges()
        .iter()
        .filter(|(x, y)| {
            lift || (!class.contains(x) && !class.contains(y))
                || *x == representative
                || *y == representative
        })
        .map(|&(x, y)| (rename(x), rename(y)))
        .collect();
    Obligations::from_edges(obligations.vertices(), edges)
}

/// Dropping a merged vertex without lifting its incident edges loses a
/// required precedence that the ground truth carries: a semantic quotient
/// is not an order quotient until every lifted edge is present.
#[test]
fn test_a_quotient_without_lifted_edges_loses_a_required_precedence() {
    // u = 0, v = 1, class {2, 3} with representative 2; only 3 lies on the
    // path from u to v.
    let ground = Obligations::new(4, &[(0, 3), (3, 1)]);
    let class: BTreeSet<usize> = [2usize, 3usize].into_iter().collect();
    assert!(ground.reach()[0][1]);

    let unlifted = contract(&ground, &class, 2, false);
    assert!(!unlifted.reach()[0][1]);

    let lifted = contract(&ground, &class, 2, true);
    assert!(lifted.reach()[0][1]);
}

/// A class containing comparable vertices is not an order quotient. Lifting
/// the internal edge produces a self-loop, which the quotient DAG check must
/// retain and reject.
#[test]
fn test_a_comparable_class_quotients_to_a_self_cycle() {
    let ground = Obligations::new(2, &[(0, 1)]);
    let class: BTreeSet<usize> = [0usize, 1usize].into_iter().collect();

    let quotient = contract(&ground, &class, 0, true);

    assert!(quotient.edges().contains(&(0, 0)));
    assert!(!quotient.is_acyclic());
}

/// Two antichain classes over an acyclic ground truth can still contract
/// into a two-cycle, so a lifted quotient must pass its own DAG check;
/// acyclicity does not transfer.
#[test]
fn test_antichain_classes_can_quotient_into_a_cycle() {
    // x1 = 0, x2 = 1, y1 = 2, y2 = 3; classes {x1, x2} and {y1, y2}.
    let ground = Obligations::new(4, &[(0, 2), (3, 1)]);
    assert!(ground.is_acyclic());
    // Each class is an antichain of the ground closure.
    let reach = ground.reach();
    assert!(!reach[0][1] && !reach[1][0]);
    assert!(!reach[2][3] && !reach[3][2]);

    let x_class: BTreeSet<usize> = [0usize, 1usize].into_iter().collect();
    let y_class: BTreeSet<usize> = [2usize, 3usize].into_iter().collect();
    let quotient = contract(&contract(&ground, &x_class, 0, true), &y_class, 2, true);
    assert!(!quotient.is_acyclic());
}

// --- The witness envelope, executable -------------------------------------

proptest! {
    /// A common acyclic envelope containing every alternative exists
    /// exactly when the raw union is acyclic, and under that envelope
    /// every selection is acyclic at once: witness search collapses.
    #[test]
    fn prop_an_acyclic_union_is_the_common_envelope(
        (vertices, obligations) in arb_existential(),
    ) {
        let union = raw_union(vertices, &obligations);
        if union.is_acyclic() {
            // The closure of the union is one strict partial order that
            // contains every alternative, so every selection lands inside
            // it and stays acyclic.
            for selection in selections(vertices, &obligations) {
                prop_assert!(selection.is_acyclic());
            }
        } else {
            // Any envelope would contain every alternative and therefore
            // the whole union, whose cycle refutes it.
            let reach = union.reach();
            let reflexive = (0..vertices).any(|vertex| reach[vertex][vertex]);
            prop_assert!(reflexive);
        }
    }
}

/// The envelope is sufficient and never necessary: two opposed orientations
/// of one obligation are selection-safe while their union is a two-cycle.
/// A capability language that must keep both orientations open cannot use
/// one raw union as its safety certificate.
#[test]
fn test_opposed_orientations_are_selection_safe_without_an_envelope() {
    let obligations = alloc::vec![alloc::vec![
        core::iter::once((0usize, 1usize)).collect::<BTreeSet<_>>(),
        core::iter::once((1usize, 0usize)).collect::<BTreeSet<_>>(),
    ]];
    for selection in selections(2, &obligations) {
        assert!(selection.is_acyclic());
    }
    assert!(!raw_union(2, &obligations).is_acyclic());
}

/// Semantic emissions and order effects of one witness family are one
/// correlated relation. Projecting them apart and re-pairing invents
/// combinations no selection can produce, so the factored form is unsound
/// without an independence proof.
#[test]
fn test_projected_effect_families_invent_infeasible_pairs() {
    // One Boolean choice: emit A and order u before v, or emit B and order
    // v before u.
    let feasible: BTreeSet<(char, (usize, usize))> =
        [('A', (0usize, 1usize)), ('B', (1usize, 0usize))]
            .into_iter()
            .collect();
    let emissions: BTreeSet<char> = feasible.iter().map(|&(emission, _)| emission).collect();
    let orders: BTreeSet<(usize, usize)> = feasible.iter().map(|&(_, order)| order).collect();
    let product: BTreeSet<(char, (usize, usize))> = emissions
        .iter()
        .flat_map(|&emission| orders.iter().map(move |&order| (emission, order)))
        .collect();
    assert_eq!(product.len(), 4);
    let invented: BTreeSet<_> = product.difference(&feasible).collect();
    assert_eq!(invented.len(), 2);
}

// --- The compression floors, executable ------------------------------------

/// Bounded height buys no order compression: already at height two, the
/// bipartite shapes over `2m` boundary vertices realize `2^(m*m)` pairwise
/// distinct reachability relations, so any exact summary distinguishing
/// them needs a quadratic number of bits.
#[test]
fn test_height_two_shapes_realize_every_bipartite_reachability() {
    for m in [2usize, 3usize] {
        let pairs: Vec<(usize, usize)> = (0..m)
            .flat_map(|source| (0..m).map(move |sink| (source, m + sink)))
            .collect();
        let mut seen: BTreeSet<Vec<(usize, usize)>> = BTreeSet::new();
        for mask in 0u32..(1u32 << pairs.len()) {
            let edges: Vec<(usize, usize)> = pairs
                .iter()
                .enumerate()
                .filter(|&(bit, _)| mask & (1 << bit) != 0)
                .map(|(_, &pair)| pair)
                .collect();
            let obligations = Obligations::new(2 * m, &edges);
            let reach = obligations.reach();
            // Every path has one edge: sources reach only sinks, so the
            // poset height is at most two and the relation is the edge set.
            let relation: Vec<(usize, usize)> = (0..2 * m)
                .flat_map(|x| (0..2 * m).map(move |y| (x, y)))
                .filter(|&(x, y)| reach[x][y])
                .collect();
            assert_eq!(relation, edges);
            assert!(seen.insert(relation));
        }
        assert_eq!(seen.len(), 1usize << (m * m));
    }
}

proptest! {
    /// The width-threshold encoding is exact: under a chain cover, the set
    /// of chain members strictly above any vertex is a suffix of its chain,
    /// so one first-reachable index per vertex and chain reconstructs the
    /// whole strict reachability relation.
    #[test]
    fn prop_chain_thresholds_reconstruct_exact_reachability(
        covered in width::arb_chain_covered(),
    ) {
        prop_assert!(covered.thresholds_are_exact());
    }
}
