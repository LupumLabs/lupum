//! Audit Issy's checker against finite transition systems with an independent rank oracle.

use issy::bisimulation::{Challenge, Fault, SpoilerBudget, SpoilerQuery, Steps, Verdict};
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

/// Explicit successor lists indexed by state and then label.
type Sys = Vec<Vec<Vec<usize>>>;

fn arb_sys(max_states: usize, labels: usize) -> impl Strategy<Value = Sys> {
    (1..=max_states).prop_flat_map(move |n| {
        proptest::collection::vec(
            proptest::collection::vec(proptest::collection::vec(0..n, 0..=2), labels),
            n,
        )
    })
}

/// Every state is present, with each outgoing row sorted and deduplicated.
struct Table {
    labels: usize,
    out: Sys,
}

/// A winning challenge: the side that moves, the label, the target, and the
/// reply pairs.
type Winning = (bool, usize, usize, Vec<(usize, usize)>);

/// A spoiler graph in the shipped format: the root's cone of records in rank
/// order, the flat reply indices, and the root.
#[derive(Clone, Debug)]
struct Certificate {
    challenges: Vec<Challenge>,
    replies: Vec<usize>,
    root: usize,
}

impl Certificate {
    /// The shipped checker's verdict on the graph.
    fn check(&self, left: &[Steps], right: &[Steps]) -> Verdict {
        issy::bisimulation::Spoiler {
            challenges: &self.challenges,
            replies: &self.replies,
            root: self.root,
        }
        .check(left, right)
    }
}

impl Table {
    fn new(mut out: Sys) -> Self {
        let states = out.len();
        let labels = out.first().map_or(0, Vec::len);
        for rows in &mut out {
            assert_eq!(rows.len(), labels, "each state uses the same alphabet");
            for targets in rows {
                assert!(targets.iter().all(|&target| target < states));
                targets.sort_unstable();
                targets.dedup();
            }
        }
        Self { labels, out }
    }

    fn len(&self) -> usize {
        self.out.len()
    }

    /// The first round in which partition refinement separates each cross-system pair.
    /// Two states stay together when each label reaches the same set of prior classes.
    fn apart(&self, other: &Self) -> BTreeMap<(usize, usize), usize> {
        assert_eq!(self.labels, other.labels, "one alphabet");
        let mut rank = BTreeMap::new();
        let mut classes = vec![0; self.len() + other.len()];
        for depth in 1.. {
            let mut by_signature = BTreeMap::new();
            let mut next = Vec::with_capacity(classes.len());
            for (table, offset) in [(self, 0), (other, self.len())] {
                for rows in &table.out {
                    let signature: Vec<BTreeSet<usize>> = rows
                        .iter()
                        .map(|targets| {
                            targets
                                .iter()
                                .map(|&target| classes[offset + target])
                                .collect()
                        })
                        .collect();
                    let new_class = by_signature.len();
                    next.push(*by_signature.entry(signature).or_insert(new_class));
                }
            }
            // In each round, class numbers follow their first state in the same order.
            if next == classes {
                break;
            }
            for p in 0..self.len() {
                for q in 0..other.len() {
                    if next[p] != next[self.len() + q] {
                        let _ = rank.entry((p, q)).or_insert(depth);
                    }
                }
            }
            classes = next;
        }
        rank
    }

    /// The shipped step relations of the table, one per label.
    fn steps(&self) -> Vec<Steps> {
        (0..self.labels)
            .map(|a| {
                let mut steps = Steps::empty(self.len()).expect("table within the width");
                for (source, rows) in self.out.iter().enumerate() {
                    for &target in &rows[a] {
                        assert!(steps.connect(source, target), "closed rows are in range");
                    }
                }
                steps
            })
            .collect()
    }

    /// The winning challenge of a ranked pair: the first real step whose every
    /// reply is ranked below, with the reply pairs.
    fn winning(
        &self,
        other: &Self,
        rank: &BTreeMap<(usize, usize), usize>,
        p: usize,
        q: usize,
    ) -> Option<Winning> {
        let n = *rank.get(&(p, q))?;
        let below = |p2: usize, q2: usize| rank.get(&(p2, q2)).is_some_and(|&r| r < n);
        for a in 0..self.labels {
            if let Some(&p2) = self.out[p][a]
                .iter()
                .find(|&&p2| other.out[q][a].iter().all(|&q2| below(p2, q2)))
            {
                let replies = other.out[q][a].iter().map(|&q2| (p2, q2)).collect();
                return Some((true, a, p2, replies));
            }
            if let Some(&q2) = other.out[q][a]
                .iter()
                .find(|&&q2| self.out[p][a].iter().all(|&p2| below(p2, q2)))
            {
                let replies = self.out[p][a].iter().map(|&p2| (p2, q2)).collect();
                return Some((false, a, q2, replies));
            }
        }
        None
    }

    /// Count the unshared witness directly, once for each occurrence of a reply.
    fn tree_nodes(
        &self,
        other: &Self,
        rank: &BTreeMap<(usize, usize), usize>,
        p: usize,
        q: usize,
    ) -> usize {
        let (_, _, _, replies) = self
            .winning(other, rank, p, q)
            .expect("ranked pairs have winning challenges");
        1 + replies
            .into_iter()
            .map(|(p, q)| self.tree_nodes(other, rank, p, q))
            .sum::<usize>()
    }

    /// The shared spoiler graph of `(p, q)` in the shipped format: the root's
    /// cone under one winning challenge per pair, in rank order, every reply
    /// cited by index. `None` when the pair is bisimilar.
    fn spoiler_graph(
        &self,
        other: &Self,
        rank: &BTreeMap<(usize, usize), usize>,
        p: usize,
        q: usize,
    ) -> Option<Certificate> {
        let _ = rank.get(&(p, q))?;
        let mut chosen: BTreeMap<(usize, usize), Winning> = BTreeMap::new();
        let mut queue = vec![(p, q)];
        while let Some(pair) = queue.pop() {
            if chosen.contains_key(&pair) {
                continue;
            }
            let choice = self
                .winning(other, rank, pair.0, pair.1)
                .expect("ranked pairs have winning challenges");
            queue.extend(choice.3.iter().copied());
            let _ = chosen.insert(pair, choice);
        }
        let mut order: Vec<(usize, usize)> = chosen.keys().copied().collect();
        order.sort_by_key(|pair| (rank[pair], *pair));
        let index: BTreeMap<(usize, usize), usize> = order
            .iter()
            .enumerate()
            .map(|(i, &pair)| (pair, i))
            .collect();
        let mut challenges = Vec::with_capacity(order.len());
        let mut replies = Vec::new();
        for pair in &order {
            let (from_left, label, target, cited) = &chosen[pair];
            let replies_start = replies.len();
            replies.extend(cited.iter().map(|reply| index[reply]));
            challenges.push(Challenge {
                left: pair.0,
                right: pair.1,
                label: *label,
                from_left: *from_left,
                target: *target,
                replies_start,
                replies_len: cited.len(),
                depth: rank[pair],
            });
        }
        Some(Certificate {
            challenges,
            replies,
            root: index[&(p, q)],
        })
    }
}

/// The largest per-label successor count of two systems.
fn branching(left: &Sys, right: &Sys) -> usize {
    left.iter()
        .chain(right.iter())
        .flat_map(|rows| rows.iter().map(Vec::len))
        .max()
        .unwrap_or(0)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// The shared spoiler graph in the shipped format is accepted with the root's rank as
    /// its depth, carries at most one record per pair and at most `b` replies per record,
    /// and the checker refuses an omitted reply, a self-citation, a deeper claim, and a
    /// repeated pair (`SpoilerGraph.Valid.not_bisimilar`, `SpoilerGraph.exists_valid`,
    /// `Spoiler::check`).
    #[test]
    fn prop_shipped_checker_accepts_graphs_and_refuses_mutations(
        left in arb_sys(4, 2),
        right in arb_sys(4, 2),
    ) {
        let b = branching(&left, &right);
        let (t, u) = (Table::new(left), Table::new(right));
        let (ls, rs) = (t.steps(), u.steps());
        let apart = t.apart(&u);
        for (&(p, q), &rank) in &apart {
            let g = t.spoiler_graph(&u, &apart, p, q).expect("apart pairs have graphs");
            prop_assert_eq!(g.check(&ls, &rs), Verdict::Apart { depth: rank }, "accepted at the rank");
            let certificate = issy::bisimulation::Spoiler {
                challenges: &g.challenges, replies: &g.replies, root: g.root,
            };
            let query = SpoilerQuery { left: p, right: q };
            let budget = SpoilerBudget::for_sizes(ls.len(), t.len(), u.len()).expect("bounded systems");
            prop_assert_eq!(certificate.check_with_budget(&ls, &rs, query, budget), Ok(Verdict::Apart { depth: rank }));

            prop_assert!(g.challenges.len() <= t.len() * u.len(), "at most one record per pair");
            prop_assert!(g.challenges.iter().all(|c| c.replies_len <= b), "at most `b` replies");
            let root = g.root;
            let start = g.challenges[root].replies_start;
            if g.challenges[root].replies_len > 0 {
                let mut omitted = g.clone();
                omitted.challenges[root].replies_len -= 1;
                prop_assert_eq!(
                    omitted.check(&ls, &rs),
                    Verdict::Invalid { record: root, fault: Fault::Omitted },
                    "an omitted reply is refused"
                );
                let mut later = g.clone();
                later.replies[start] = root;
                prop_assert_eq!(
                    later.check(&ls, &rs),
                    Verdict::Invalid { record: root, fault: Fault::Later },
                    "a self-citation is refused"
                );
            }
            let mut deeper = g.clone();
            deeper.challenges[root].depth += 1;
            prop_assert_eq!(
                deeper.check(&ls, &rs),
                Verdict::Invalid { record: root, fault: Fault::Depth },
                "a deeper claim is refused"
            );
            if g.challenges.len() > 1 {
                let mut repeated = g.clone();
                let last = repeated.challenges.len() - 1;
                repeated.challenges[last] = repeated.challenges[0];
                prop_assert_eq!(
                    repeated.check(&ls, &rs),
                    Verdict::Invalid { record: last, fault: Fault::Repeated },
                    "a repeated pair is refused"
                );
            }
        }
    }
}

/// The forced-branching family report: one label, `2h + 1` states a side,
/// two bisimilar replies to the only winning challenge at every level. The spoiler tree
/// has `2^(h + 1) - 1` nodes, the shared graph `2h + 1` records, and the rank is
/// `h + 1`; the shipped checker accepts the graph at that depth
/// (`SpoilerGraph.exists_valid`).
#[test]
fn forced_branching_tree_is_exponential_and_the_graph_linear() {
    for h in 0..=6usize {
        let mut left: Sys = vec![Vec::new(); 2 * h + 1];
        let mut right: Sys = vec![Vec::new(); 2 * h + 1];
        left[0] = vec![vec![0]];
        right[0] = vec![Vec::new()];
        for i in 1..=h {
            left[i] = vec![vec![i - 1, h + i]];
            right[i] = vec![vec![i - 1, h + i]];
        }
        for i in 0..h {
            left[h + 1 + i] = vec![if i == 0 { Vec::new() } else { vec![h + i] }];
            right[h + 1 + i] = vec![if i == 0 {
                Vec::new()
            } else {
                vec![i - 1, h + i]
            }];
        }
        let (t, u) = (Table::new(left), Table::new(right));
        let apart = t.apart(&u);
        assert_eq!(apart.get(&(h, h)), Some(&(h + 1)), "rank h + 1");
        assert_eq!(
            t.tree_nodes(&u, &apart, h, h),
            (1usize << (h + 1)) - 1,
            "tree nodes 2^(h+1) - 1"
        );
        let g = t.spoiler_graph(&u, &apart, h, h).expect("apart");
        assert_eq!(g.challenges.len(), 2 * h + 1, "graph records 2h + 1");
        assert_eq!(
            g.check(&t.steps(), &u.steps()),
            Verdict::Apart { depth: h + 1 }
        );
    }
}

/// A cycle against a tail attains the refinement bound at every pair of sizes, with one
/// step per state: the roots are apart at rank exactly `n + m - 1`, and the shipped
/// checker accepts the graph at that depth (`apart_rank_le_card_add`, `Attain.attains`).
#[test]
fn cycle_against_tail_attains_the_refinement_bound() {
    for n in 1..=8usize {
        for m in 1..=8usize {
            let mark = (n + m - 2) % n;
            let edge = |target: usize, marked: bool| -> Vec<Vec<usize>> {
                if marked {
                    vec![Vec::new(), vec![target]]
                } else {
                    vec![vec![target], Vec::new()]
                }
            };
            let left: Sys = (0..n).map(|i| edge((i + 1) % n, i == mark)).collect();
            let right: Sys = (0..m)
                .map(|j| {
                    if j + 1 < m {
                        edge(j + 1, j % n == mark)
                    } else {
                        edge(j, false)
                    }
                })
                .collect();
            let (t, u) = (Table::new(left), Table::new(right));
            let apart = t.apart(&u);
            assert_eq!(
                apart.get(&(0, 0)),
                Some(&(n + m - 1)),
                "rank n + m - 1 at ({n}, {m})"
            );
            let g = t.spoiler_graph(&u, &apart, 0, 0).expect("apart");
            assert_eq!(
                g.check(&t.steps(), &u.steps()),
                Verdict::Apart { depth: n + m - 1 }
            );
            assert_eq!(
                g.challenges.len(),
                n + m - 1,
                "one record per rank on a path"
            );
        }
    }
}

/// The trace-equal pair `a.(b + c)` against `a.b + a.c` as a shipped certificate: the
/// left challenge under `a`, then each reply lacks one capability; depth two
/// (`traces_not_branching`, `Spoiler::check`).
#[test]
fn shipped_checker_separates_the_trace_equal_pair() {
    let t = Table::new(vec![
        vec![vec![1], vec![], vec![]],
        vec![vec![], vec![2], vec![3]],
        vec![vec![], vec![], vec![]],
        vec![vec![], vec![], vec![]],
    ]);
    let u = Table::new(vec![
        vec![vec![1, 2], vec![], vec![]],
        vec![vec![], vec![3], vec![]],
        vec![vec![], vec![], vec![4]],
        vec![vec![], vec![], vec![]],
        vec![vec![], vec![], vec![]],
    ]);
    let apart = t.apart(&u);
    assert_eq!(apart.get(&(0, 0)), Some(&2));
    let g = t.spoiler_graph(&u, &apart, 0, 0).expect("apart");
    assert_eq!(g.check(&t.steps(), &u.steps()), Verdict::Apart { depth: 2 });
    assert_eq!(g.challenges.len(), 3, "the root and its two replies");
}
