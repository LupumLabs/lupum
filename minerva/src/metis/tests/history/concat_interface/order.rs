use super::*;

/// The station-chain presentation's componentwise order.
fn dominated(low: [u8; 3], high: [u8; 3]) -> bool {
    low.iter()
        .zip(high.iter())
        .all(|(left, right)| left <= right)
}

/// Nonempty-path reachability of a directed graph over `vertices`.
fn reachability(vertices: usize, edges: &[(usize, usize)]) -> Vec<Vec<bool>> {
    let mut reach = alloc::vec![alloc::vec![false; vertices]; vertices];
    for &(from, to) in edges {
        reach[from][to] = true;
    }
    for via in 0..vertices {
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

/// Whether the graph carries a directed cycle.
fn is_cyclic(vertices: usize, edges: &[(usize, usize)]) -> bool {
    let reach = reachability(vertices, edges);
    (0..vertices).any(|vertex| reach[vertex][vertex])
}

/// Builds the strict dominance edges and appends explicit exceptions.
fn dominance_with_exceptions(
    configs: &[[u8; 3]],
    exceptions: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let mut edges: Vec<(usize, usize)> = (0..configs.len())
        .flat_map(|from| (0..configs.len()).map(move |to| (from, to)))
        .filter(|&(from, to)| from != to && dominated(configs[from], configs[to]))
        .collect();
    edges.extend_from_slice(exceptions);
    edges
}

/// Builds one meta-node per exception. A meta-edge exists when the first
/// exception's head is at or below the next exception's tail.
fn meta_edges(configs: &[[u8; 3]], exceptions: &[(usize, usize)]) -> Vec<(usize, usize)> {
    (0..exceptions.len())
        .flat_map(|from| (0..exceptions.len()).map(move |to| (from, to)))
        .filter(|&(from, to)| dominated(configs[exceptions[from].1], configs[exceptions[to].0]))
        .collect()
}

/// A generated instance: distinct configurations, exceptions by index.
fn arb_dominance_instance() -> impl Strategy<Value = (Vec<[u8; 3]>, Vec<(usize, usize)>)> {
    prop::collection::btree_set((0u8..4, 0u8..4, 0u8..4), 2..=6).prop_flat_map(|raw| {
        let configs: Vec<[u8; 3]> = raw.into_iter().map(<[u8; 3]>::from).collect();
        let count = configs.len();
        let exceptions = prop::collection::vec((0..count, 0..count), 0..=4);
        (Just(configs), exceptions)
    })
}

proptest! {
    /// The full graph is cyclic if and only if the exception meta-graph is.
    /// Construction costs `O(c^2 N)` before the `c`-node search.
    #[test]
    fn prop_the_exception_meta_graph_decides_the_cycle(
        (configs, exceptions) in arb_dominance_instance(),
    ) {
        prop_assert!(!is_cyclic(
            configs.len(),
            &dominance_with_exceptions(&configs, &[])
        ));
        prop_assert_eq!(
            is_cyclic(configs.len(), &dominance_with_exceptions(&configs, &exceptions)),
            is_cyclic(exceptions.len(), &meta_edges(&configs, &exceptions))
        );
    }

    /// Reachability is direct dominance or a bridge through the reflexive
    /// exception meta-closure.
    #[test]
    fn prop_exception_bridges_decide_reachability(
        (configs, exceptions) in arb_dominance_instance(),
    ) {
        let whole = reachability(
            configs.len(),
            &dominance_with_exceptions(&configs, &exceptions),
        );
        let meta = reachability(exceptions.len(), &meta_edges(&configs, &exceptions));
        for from in 0..configs.len() {
            for to in 0..configs.len() {
                let direct = from != to && dominated(configs[from], configs[to]);
                let bridged = (0..exceptions.len()).any(|entry| {
                    (0..exceptions.len()).any(|exit| {
                        (entry == exit || meta[entry][exit])
                            && dominated(configs[from], configs[exceptions[entry].0])
                            && dominated(configs[exceptions[exit].1], configs[to])
                    })
                });
                prop_assert_eq!(whole[from][to], direct || bridged);
            }
        }
    }

    /// One exception between incomparable configurations cannot cycle.
    #[test]
    fn prop_one_incomparable_exception_never_cycles(
        (configs, exceptions) in arb_dominance_instance(),
    ) {
        for &(tail, head) in &exceptions {
            let incomparable = !dominated(configs[tail], configs[head])
                && !dominated(configs[head], configs[tail]);
            if incomparable {
                prop_assert!(!is_cyclic(
                    configs.len(),
                    &dominance_with_exceptions(&configs, &[(tail, head)])
                ));
            }
        }
    }
}

/// Meta-edges follow reachability from the first exception's head to the
/// next exception's tail. Reversing this test misses the exhibited cycle.
#[test]
fn test_the_meta_edge_direction_distinguishes_the_cycle() {
    let configs = [[1, 0, 0], [0, 1, 0], [0, 2, 0]];
    let exceptions = [(0usize, 1usize), (2, 0)];
    // Each exception alone joins incomparable endpoints and is safe.
    for &(tail, head) in &exceptions {
        assert!(!dominated(configs[tail], configs[head]));
        assert!(!dominated(configs[head], configs[tail]));
        assert!(!is_cyclic(
            3,
            &dominance_with_exceptions(&configs, &[(tail, head)])
        ));
    }
    // Together they cycle, and the meta-graph agrees.
    assert!(is_cyclic(
        3,
        &dominance_with_exceptions(&configs, &exceptions)
    ));
    assert!(is_cyclic(2, &meta_edges(&configs, &exceptions)));
    // The reversed spelling misses the cycle.
    let reversed: Vec<(usize, usize)> = (0..exceptions.len())
        .flat_map(|from| (0..exceptions.len()).map(move |to| (from, to)))
        .filter(|&(from, to)| dominated(configs[exceptions[to].0], configs[exceptions[from].1]))
        .collect();
    assert!(!is_cyclic(2, &reversed));
}

/// One reversing exception creates a meta self-loop and a global cycle.
#[test]
fn test_one_reversing_exception_flips_acyclicity() {
    let configs = [[0, 0, 0], [1, 1, 1]];
    assert!(!is_cyclic(2, &dominance_with_exceptions(&configs, &[])));
    assert!(is_cyclic(
        2,
        &dominance_with_exceptions(&configs, &[(1, 0)])
    ));
    assert!(is_cyclic(1, &meta_edges(&configs, &[(1, 0)])));
}

/// One-coordinate dominance plus one exception cannot realize every
/// two-by-two boundary relation. In particular, it misses both crossing
/// matchings from the R-122 height-two family.
#[test]
fn test_dominance_with_one_exception_realizes_strictly_fewer_relations() {
    let mut relations: BTreeSet<[bool; 4]> = BTreeSet::new();
    for rank_one in 0..4usize {
        for rank_two in 0..4usize {
            for rank_three in 0..4usize {
                for rank_four in 0..4usize {
                    let ranks = [rank_one, rank_two, rank_three, rank_four];
                    let distinct: BTreeSet<usize> = ranks.iter().copied().collect();
                    if distinct.len() != 4 {
                        continue;
                    }
                    let mut exceptions: Vec<Option<(usize, usize)>> = alloc::vec![None];
                    for tail in 0..4 {
                        for head in 0..4 {
                            if tail != head {
                                exceptions.push(Some((tail, head)));
                            }
                        }
                    }
                    for exception in exceptions {
                        let mut edges: Vec<(usize, usize)> = (0..4)
                            .flat_map(|from| (0..4).map(move |to| (from, to)))
                            .filter(|&(from, to)| from != to && ranks[from] < ranks[to])
                            .collect();
                        if let Some(edge) = exception {
                            edges.push(edge);
                        }
                        let reach = reachability(4, &edges);
                        let _ =
                            relations.insert([reach[0][2], reach[0][3], reach[1][2], reach[1][3]]);
                    }
                }
            }
        }
    }
    assert!(relations.len() < 16);
    assert!(!relations.contains(&[true, false, false, true]));
    assert!(!relations.contains(&[false, true, true, false]));
}

/// Two opposed safe modes have no safe union. Each exception is acyclic;
/// their union is a two-cycle outside the dominance order.
#[test]
fn test_two_safe_modes_have_no_common_envelope_inside_dominance() {
    let configs = [[1, 0, 0], [0, 1, 0]];
    assert!(!dominated(configs[0], configs[1]));
    assert!(!dominated(configs[1], configs[0]));
    assert!(!is_cyclic(
        2,
        &dominance_with_exceptions(&configs, &[(0, 1)])
    ));
    assert!(!is_cyclic(
        2,
        &dominance_with_exceptions(&configs, &[(1, 0)])
    ));
    assert!(is_cyclic(
        2,
        &dominance_with_exceptions(&configs, &[(0, 1), (1, 0)])
    ));
}

/// A gated reverse exception is robustly safe if and only if its gate is
/// unsatisfiable. Any satisfying assignment enables the two-cycle. R-123
/// owns the succinct-gate complexity result.
#[test]
fn test_a_gated_reverse_exception_is_safe_exactly_when_unsatisfiable() {
    let configs = [[0, 0, 0], [1, 0, 0]];
    let gates: [fn(bool, bool) -> bool; 4] = [
        |_, _| false,
        |first, _| first,
        |first, second| first && second,
        |_, _| true,
    ];
    let assignments = [(false, false), (false, true), (true, false), (true, true)];
    for gate in gates {
        let satisfiable = assignments
            .iter()
            .any(|&(first, second)| gate(first, second));
        let robustly_safe = assignments.iter().all(|&(first, second)| {
            let exceptions: Vec<(usize, usize)> = if gate(first, second) {
                alloc::vec![(1, 0)]
            } else {
                Vec::new()
            };
            !is_cyclic(2, &dominance_with_exceptions(&configs, &exceptions))
        });
        assert_eq!(robustly_safe, !satisfiable);
    }
}
