//! Finite controls for Minerva.Verification.VersionVectorCheckpoint.
//! Keys are local to one cone. The vectors carry no causal evidence.

use minerva::metis::VersionVector;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Block {
    start: usize,
    end: usize,
}

fn blocks(last: usize) -> impl Iterator<Item = Block> {
    (0..last).flat_map(move |start| (start + 1..=last).map(move |end| Block { start, end }))
}

fn marker(key: u32) -> VersionVector {
    let mut value = VersionVector::new();
    value.observe(key, 1);
    value
}

impl Block {
    fn evidence(self, edge: Block, exceptional: &[usize]) -> VersionVector {
        let mut result = VersionVector::new();
        if edge.end == self.end || (self.end < edge.end && !exceptional.contains(&self.end)) {
            result = marker(1).merge(&result);
        }
        if edge.start == self.start
            || (edge.start < self.start && !exceptional.contains(&self.start))
        {
            result = marker(0).merge(&result);
        }
        result
    }

    fn vetoes(self, edge: Block, exceptional: &[usize]) -> bool {
        let value = self.evidence(edge, exceptional);
        value.get(0) == 1 && value.get(1) == 1
    }
}

#[test]
fn all_shortening_cones_through_six_steps() {
    for n in 1..=6 {
        for mask in 0..1 << (n - 1) {
            let exceptional: Vec<_> = (1..n).filter(|i| mask & (1 << (i - 1)) != 0).collect();
            for edge in blocks(n) {
                // Generate all permitted shortenings from the outer edge.
                let shorter: BTreeSet<_> = (edge.start..edge.end)
                    .filter(|s| *s == edge.start || !exceptional.contains(s))
                    .flat_map(|start| {
                        (start + 1..=edge.end)
                            .filter(|t| *t == edge.end || !exceptional.contains(t))
                            .map(move |end| Block { start, end })
                    })
                    .collect();
                for root in blocks(n) {
                    assert_eq!(
                        root.vetoes(edge, &exceptional),
                        shorter.contains(&root),
                        "{root:?} on {edge:?} with exceptions {exceptional:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn merging_across_roots_invents_a_veto() {
    let edge = Block { start: 1, end: 3 };
    let left = Block { start: 1, end: 4 };
    let right = Block { start: 0, end: 3 };
    assert!(!left.vetoes(edge, &[]) && !right.vetoes(edge, &[]));
    let pooled = left.evidence(edge, &[]).merge(&right.evidence(edge, &[]));
    assert_eq!(pooled, edge.evidence(edge, &[]));
}

/// Derive the roots from the forbidden pairs, independently of any supplied root list.
fn minimal_jumps(levels: &[usize], exceptional: &[usize]) -> BTreeSet<Block> {
    let jumps: Vec<_> = blocks(levels.len() - 1)
        .filter(|edge| levels[edge.end] > levels[edge.start] + 1)
        .collect();
    jumps
        .iter()
        .copied()
        .filter(|edge| {
            !jumps
                .iter()
                .any(|other| other != edge && other.vetoes(*edge, exceptional))
        })
        .collect()
}

fn cuts(last: usize, budget: u32) -> impl Iterator<Item = Vec<usize>> {
    assert!((1..=11).contains(&last));
    (0_u32..1 << (last - 1))
        .filter(move |mask| mask.count_ones() < budget)
        .map(move |mask| (1..last).filter(|i| mask & (1 << (i - 1)) != 0).collect())
}

fn violations(
    last: usize,
    cuts: &[usize],
    roots: &BTreeSet<Block>,
    exceptional: &[usize],
) -> BTreeSet<Block> {
    let mut hits = BTreeSet::new();
    let mut start = 0;
    for end in cuts.iter().copied().chain([last]) {
        let edge = Block { start, end };
        hits.extend(
            roots
                .iter()
                .copied()
                .filter(|r| r.vetoes(edge, exceptional)),
        );
        start = end;
    }
    hits
}

/// Each cut subset defines one complete plan. Its clause contains exactly the
/// roots whose removal is required for that plan to succeed.
fn clauses(
    last: usize,
    budget: u32,
    roots: &BTreeSet<Block>,
    exceptional: &[usize],
) -> Vec<BTreeSet<Block>> {
    cuts(last, budget)
        .map(|plan| violations(last, &plan, roots, exceptional))
        .collect()
}

fn indispensable(plans: &[BTreeSet<Block>]) -> BTreeSet<Block> {
    plans
        .iter()
        .filter(|hits| hits.len() == 1)
        .flatten()
        .copied()
        .collect()
}

#[test]
fn four_blocks_have_29_jumps_but_need_only_25_axes() {
    let levels = [0, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5];
    let exceptional = [2, 3, 4, 5, 6, 7, 8, 9];
    let roots = minimal_jumps(&levels, &exceptional);
    let plans = clauses(10, 4, &roots, &exceptional);
    let needed = indispensable(&plans);
    assert_eq!((plans.len(), roots.len(), needed.len()), (130, 29, 25));
    let redundant = BTreeSet::from([
        Block { start: 5, end: 8 },
        Block { start: 5, end: 9 },
        Block { start: 6, end: 8 },
        Block { start: 6, end: 9 },
    ]);
    assert_eq!(&roots - &needed, redundant);
    // Private plans force all 25. Check sufficiency after all four deletions together.
    assert!(plans.iter().all(|hits| !hits.is_disjoint(&needed)));
}

#[test]
fn five_blocks_exceed_the_two_group_formula() {
    let levels = [0, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5, 6];
    let exceptional = [2, 3, 4, 5, 6, 7, 8, 9];
    let roots = minimal_jumps(&levels, &exceptional);
    let plans = clauses(11, 5, &roots, &exceptional);
    assert_eq!((plans.len(), roots.len()), (386, 30));
    assert!(plans.iter().all(|hits| !hits.is_empty()));
    assert_eq!(indispensable(&plans), roots);
}

#[test]
fn separately_redundant_vetoes_can_be_jointly_necessary() {
    let roots = BTreeSet::from([Block { start: 0, end: 1 }, Block { start: 1, end: 2 }]);
    let plans = clauses(2, 1, &roots, &[]);
    assert_eq!(plans, [roots]);
    assert!(indispensable(&plans).is_empty());
    assert!(clauses(2, 0, &BTreeSet::new(), &[]).is_empty());
}

#[test]
fn balanced_four_block_families_attain_the_bound_through_six_exceptions() {
    for h in 0..=6 {
        let a = h / 2;
        let b = h - a;
        let levels = [vec![0], vec![1; a + 1], vec![2], vec![3; b + 1], vec![4, 5]].concat();
        let exceptional: Vec<_> = (2..a + 2).chain(a + 3..a + 3 + b).collect();
        let roots = minimal_jumps(&levels, &exceptional);
        assert_eq!(roots.len(), 4 + h + h * h / 4);
        let plans = clauses(levels.len() - 1, 4, &roots, &exceptional);
        assert!(plans.iter().all(|clause| !clause.is_empty()));
        assert_eq!(indispensable(&plans), roots);
    }
}

#[test]
fn an_exceptional_landing_can_make_a_shorter_plan_the_only_success() {
    let roots = BTreeSet::from([Block { start: 0, end: 1 }]);
    let plans = clauses(2, 2, &roots, &[1]);
    assert_eq!(plans, [BTreeSet::new(), roots]);
}

#[test]
fn every_recut_matches_the_active_interval_test_through_six_steps() {
    for last in 1..=6 {
        let roots = blocks(last).collect();
        for exceptional in cuts(last, 6) {
            for plan in cuts(last, 6) {
                let (special, ordinary): (Vec<_>, Vec<_>) =
                    plan.iter().copied().partition(|v| exceptional.contains(v));
                let missed = blocks(last)
                    .filter(|&Block { start, end }| {
                        let interior = |v: &usize| start < *v && *v < end;
                        [start, end]
                            .iter()
                            .all(|v| !exceptional.contains(v) || special.contains(v))
                            && !special.iter().any(interior)
                            && !ordinary.iter().any(interior)
                    })
                    .collect();
                assert_eq!(
                    violations(last, &plan, &roots, &exceptional),
                    missed,
                    "last={last}, exceptional={exceptional:?}, cuts={plan:?}"
                );
            }
        }
    }
}

#[test]
fn sorting_raw_distances_can_destroy_a_critical_root() {
    let exceptional = [1, 2];
    let levels = [0, 2, 1, 2, 3, 4];
    let roots = minimal_jumps(&levels, &exceptional);
    let plans = clauses(5, 3, &roots, &exceptional);
    assert!(plans.iter().all(|p| !p.is_empty()));
    assert_eq!(indispensable(&plans), roots);

    let mut distance = [4; 6];
    distance[0] = 0;
    for end in 1..=5 {
        for start in 0..end {
            if !roots
                .iter()
                .any(|r| r.vetoes(Block { start, end }, &exceptional))
            {
                distance[end] = distance[end].min(distance[start] + 1);
            }
        }
    }
    assert_eq!(distance, [0, 4, 1, 2, 3, 4]);
    let sorted_roots = |d: &[usize]| {
        let mut sites = [0, 1, 2, 3, 4, 5];
        sites.sort_by_key(|&i| d[i]);
        let exceptions: Vec<_> = (1..5)
            .filter(|&i| exceptional.contains(&sites[i]))
            .collect();
        minimal_jumps(&sites.map(|i| d[i]), &exceptions)
            .into_iter()
            .map(|r| Block {
                start: sites[r.start],
                end: sites[r.end],
            })
            .collect::<BTreeSet<_>>()
    };
    // Site one is unreachable. Its next ordinary site, three, has distance two.
    assert_eq!(
        &roots - &sorted_roots(&distance),
        BTreeSet::from([Block { start: 0, end: 1 }])
    );
    distance[1] = distance[3];
    assert!(roots.is_subset(&sorted_roots(&distance)));
    // The accepted edge (1,2) reverses, even though all roots survive.
    assert!(distance[1] > distance[2]);
    assert!(
        roots
            .iter()
            .all(|r| !r.vetoes(Block { start: 1, end: 2 }, &exceptional))
    );
}

/// Exhaust original owner subsets. An owner may pay for several roots, and
/// two owners may list the same root at different prices.
fn cheapest(owners: &[(u32, &[Block])], plans: &[BTreeSet<Block>]) -> Option<(u64, Vec<usize>)> {
    assert!(owners.len() <= 10);
    (0..1_u32 << owners.len())
        .filter_map(|mask| {
            let selected: Vec<_> = (0..owners.len()).filter(|a| mask & (1 << a) != 0).collect();
            let refuses = plans.iter().all(|hits| {
                selected
                    .iter()
                    .any(|&a| owners[a].1.iter().any(|r| hits.contains(r)))
            });
            refuses.then(|| {
                let cost = selected.iter().map(|&a| u64::from(owners[a].0)).sum();
                (cost, selected)
            })
        })
        .min()
}

#[test]
fn count_only_merging_discards_the_only_refusing_pair() {
    let first = Block { start: 0, end: 2 };
    let cheap = Block { start: 0, end: 3 };
    let tail = Block { start: 1, end: 4 };
    let plans = clauses(4, 2, &BTreeSet::from([first, cheap, tail]), &[]);
    let owners: &[(u32, &[Block])] = &[(2, &[first]), (1, &[cheap]), (1, &[tail])];
    // Either prefix alone admits one cut. Only the cheaper prefix can reuse it.
    assert_eq!(cheapest(&owners[..2], &plans), None);
    assert_eq!(cheapest(&owners[1..], &plans), None);
    assert_eq!(cheapest(owners, &plans), Some((3, vec![0, 2])));
}

#[test]
fn scenario_minima_can_cost_nearly_twice_the_global_optimum() {
    let ordinary = Block { start: 1, end: 3 };
    let special = Block { start: 0, end: 2 };
    let shared = Block { start: 0, end: 1 };
    let roots = BTreeSet::from([ordinary, special, shared]);
    let plans = clauses(4, 2, &roots, &[2]);
    let owners: &[(u32, &[Block])] = &[(100, &[ordinary]), (100, &[special]), (101, &[shared])];
    for (index, use_exception) in [false, true].into_iter().enumerate() {
        let local: Vec<_> = cuts(4, 2)
            .filter(|plan| plan.contains(&2) == use_exception)
            .map(|plan| violations(4, &plan, &roots, &[2]))
            .collect();
        assert_eq!(cheapest(owners, &local), Some((100, vec![index])));
    }
    assert_eq!(cheapest(&owners[..2], &plans), Some((200, vec![0, 1])));
    assert_eq!(cheapest(owners, &plans), Some((101, vec![2])));
    // A bundled owner also pays once across recuts, even with duplicate cones.
    let bundled: &[(u32, &[Block])] = &[
        (101, &[shared]),
        (99, &[ordinary, special]),
        (120, &[shared]),
    ];
    assert_eq!(cheapest(bundled, &plans), Some((99, vec![1])));
}

#[test]
fn duplicate_vetoes_keep_the_cheapest_original_owner() {
    let left = Block { start: 0, end: 2 };
    let right = Block { start: 2, end: 4 };
    let plans = clauses(4, 2, &BTreeSet::from([left, right]), &[]);
    // Both roots are required. Put the cheapest copy on either side of its rival.
    for (first, last, selected) in [(9, 7, vec![1, 2]), (7, 9, vec![0, 1]), (7, 7, vec![0, 1])] {
        let owners: &[(u32, &[Block])] = &[(first, &[left]), (u32::MAX, &[right]), (last, &[left])];
        assert_eq!(
            cheapest(owners, &plans),
            Some((u64::from(u32::MAX) + 7, selected))
        );
    }
}
