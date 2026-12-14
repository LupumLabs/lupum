//! One finite transition-system engine for the audits (S830).
//!
//! `proofs/MinervaOrder/MinervaOrder/Spine.lean` owns the theorems at
//! arbitrary size: a closed presentation is a bisimulation onto a finite
//! table, so paths, reachability, terminality, and every Hennessy–Milner
//! formula transport along it; a path is reachability evidence and an
//! inductive invariant is non-reachability evidence; a complete local
//! table decides terminality alone; a bisimulation is the positive
//! certificate and the ranked spoiler tree is the negative one, exact on
//! every carrier; on finite carriers every apart pair has a distinguishing
//! formula; the spoiler's attractor region on the owned arena is exactly
//! apartness. This module is the bounded engine the audits share:
//!
//! * [`reach`], [`distances`], [`attractors`], and [`components`] replace
//!   the per-audit closures the fair-closure, signed-feedback,
//!   configuration, fiber, and median suites each carried;
//! * [`Table`] is the closed presentation: exhaustive closure from roots
//!   under a finite label set, with [`Table::check`] recomputing soundness
//!   and completeness against the semantic step rather than trusting the
//!   builder, and a [`Budget`] that stops early into a table [`Table::check`]
//!   rejects;
//! * [`Table::apart`] computes the ranked negative certificate and
//!   [`Table::spoiler`] extracts it; [`Table::check_spoiler`] recomputes one
//!   challenge and every reply at each node; [`Table::check_bisimulation`]
//!   recomputes every challenge and one reply of a proposed relation;
//! * [`Formula`] and [`Table::sat`] evaluate Hennessy–Milner formulas, and
//!   [`Table::distinguish`] reads the spoiler tree out as a formula;
//! * [`attractor`] solves the owned game kernel by rank.
//!
//! `proofs/MinervaOrder/MinervaOrder/OwnedGame.lean` and `PricedArena.lean`
//! (S832 intake) add the two certificate rules of the kernel and the
//! priced kernel: a ranked set satisfying the local rule is attracted
//! (`Ranked.attractorAt`) and the attractor with its least rank is one
//! (`ranked_attractor`); a trap refutes attraction (`IsTrap.not_attractor`)
//! and the complement of the attractor is one (`isTrap_not_attractor`); a
//! priced arena expands to an owned arena on configurations with one sink
//! every underflow reaches, its winning energies are upward closed under
//! monotone prices (`Priced.win_mono`), and pruning underflow instead of
//! routing it to the sink attracts at least as much (`Priced.Win.pruned`).
//! The engine carries them:
//!
//! * [`Graph`] is an explicit owned arena, [`Graph::close`] builds one from
//!   roots, and [`expand`] is the priced expansion with the sink, or the
//!   pruned variant;
//! * [`check_ranked`] recomputes the local rule at every member of a ranked
//!   certificate, and [`ranked_of`] extracts one from the attractor ranks;
//! * [`check_trap`] recomputes the trap conditions, and [`trap_of`] extracts
//!   the complement of the attractor with its escapes.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::vec::Vec;
use proptest::prelude::*;

/// The states reachable from `roots` under `step`, roots included.
pub(super) fn reach<S: Ord + Clone>(
    roots: impl IntoIterator<Item = S>,
    step: impl Fn(&S) -> Vec<S>,
) -> BTreeSet<S> {
    let mut seen = BTreeSet::new();
    let mut queue: VecDeque<S> = roots.into_iter().collect();
    while let Some(x) = queue.pop_front() {
        if seen.insert(x.clone()) {
            queue.extend(step(&x));
        }
    }
    seen
}

/// Breadth-first distances from `source` under `step`.
pub(super) fn distances<S: Ord + Clone>(
    source: S,
    step: impl Fn(&S) -> Vec<S>,
) -> BTreeMap<S, usize> {
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::from([source.clone()]);
    let _origin = dist.insert(source, 0usize);
    while let Some(x) = queue.pop_front() {
        let here = dist[&x];
        for y in step(&x) {
            if !dist.contains_key(&y) {
                let _fresh = dist.insert(y.clone(), here + 1);
                queue.push_back(y);
            }
        }
    }
    dist
}

/// The terminal strongly connected components among `states`: the
/// attractors of the relation.
pub(super) fn attractors<S: Ord + Clone>(
    states: &[S],
    step: impl Fn(&S) -> Vec<S>,
) -> Vec<BTreeSet<S>> {
    let forward: BTreeMap<S, BTreeSet<S>> = states
        .iter()
        .map(|x| (x.clone(), reach([x.clone()], &step)))
        .collect();
    let mut out: Vec<BTreeSet<S>> = Vec::new();
    for x in states {
        let cone = &forward[x];
        let terminal = cone.iter().all(|y| forward[y].contains(x));
        if terminal && !out.iter().any(|a| a.contains(x)) {
            out.push(cone.clone());
        }
    }
    out
}

/// The connected components of `states` under a symmetric `step` restricted
/// to `states`.
pub(super) fn components<S: Ord + Clone>(
    states: &BTreeSet<S>,
    step: impl Fn(&S) -> Vec<S>,
) -> Vec<BTreeSet<S>> {
    let mut remaining = states.clone();
    let mut out = Vec::new();
    while let Some(root) = remaining.iter().next().cloned() {
        let component = reach([root], |x| {
            step(x).into_iter().filter(|y| states.contains(y)).collect()
        });
        for x in &component {
            let _ = remaining.remove(x);
        }
        out.push(component);
    }
    out
}

/// A resource bound on closure: at most this many states are retained. A
/// table that stopped here is sound but need not be complete.
#[derive(Clone, Copy, Debug)]
pub(super) struct Budget(pub(super) usize);

/// Hennessy–Milner formulas over label indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Formula {
    Tt,
    Neg(Box<Self>),
    And(Box<Self>, Box<Self>),
    Dia(usize, Box<Self>),
}

impl Formula {
    pub(super) fn conj(items: Vec<Self>) -> Self {
        items
            .into_iter()
            .rev()
            .fold(Self::Tt, |acc, f| Self::And(Box::new(f), Box::new(acc)))
    }

    pub(super) fn depth(&self) -> usize {
        match self {
            Self::Tt => 0,
            Self::Neg(f) => f.depth(),
            Self::And(f, g) => f.depth().max(g.depth()),
            Self::Dia(_, f) => 1 + f.depth(),
        }
    }
}

/// A ranked spoiler tree: the negative certificate.
#[derive(Clone, Debug)]
pub(super) struct Spoiler {
    /// Challenge from the left (`true`) or the right (`false`).
    pub(super) left: bool,
    pub(super) label: usize,
    /// The challenger's successor, as a table index.
    pub(super) target: usize,
    /// Every reply under the label, each with its own spoiler tree.
    pub(super) replies: Vec<(usize, Self)>,
}

impl Spoiler {
    pub(super) fn rank(&self) -> usize {
        1 + self
            .replies
            .iter()
            .map(|(_, s)| s.rank())
            .max()
            .unwrap_or(0)
    }
}

/// A finite system as explicit successor lists: `sys[p][a]` are the
/// successors of state `p` under label `a`.
pub(super) type Sys = Vec<Vec<Vec<usize>>>;

pub(super) fn arb_sys(max_states: usize, labels: usize) -> impl Strategy<Value = Sys> {
    (1..=max_states).prop_flat_map(move |n| {
        proptest::collection::vec(
            proptest::collection::vec(proptest::collection::vec(0..n, 0..=2), labels),
            n,
        )
    })
}

pub(super) fn labels(sys: &Sys) -> usize {
    sys.first().map_or(0, Vec::len)
}

/// The closed presentation of a system from every state; states index
/// themselves because the roots are admitted in order.
pub(super) fn table(sys: &Sys) -> Table<usize> {
    let t = Table::close(
        0..sys.len(),
        labels(sys),
        |&p, a| sys[p][a].clone(),
        Budget(usize::MAX),
    )
    .expect("exhaustive closure checks");
    assert!(
        (0..sys.len()).all(|p| t.states[p] == p),
        "roots index themselves"
    );
    t
}

/// A system from successor lists: `rows[state][label]` are the targets.
fn sys(rows: &[&[&[usize]]]) -> Sys {
    rows.iter()
        .map(|state| state.iter().map(|targets| targets.to_vec()).collect())
        .collect()
}

/// The systems `a.(b + c)` and `a.b + a.c` read the same words.
pub(super) fn trace_equal_pair() -> (Sys, Sys) {
    let late = sys(&[
        &[&[1], &[], &[]],
        &[&[], &[2], &[3]],
        &[&[], &[], &[]],
        &[&[], &[], &[]],
    ]);
    let early = sys(&[
        &[&[1, 2], &[], &[]],
        &[&[], &[3], &[]],
        &[&[], &[], &[4]],
        &[&[], &[], &[]],
        &[&[], &[], &[]],
    ]);
    (late, early)
}

/// A closed presentation over `labels`: sound and outgoing-complete rows.
#[derive(Clone, Debug)]
pub(super) struct Table<S> {
    pub(super) states: Vec<S>,
    pub(super) index: BTreeMap<S, usize>,
    pub(super) labels: usize,
    /// `out[i][a]` lists the successor indices of state `i` under label `a`.
    pub(super) out: Vec<Vec<Vec<usize>>>,
}

impl<S: Ord + Clone> Table<S> {
    /// Exhaustive closure from `roots`; `None` when the budget stops it.
    pub(super) fn close(
        roots: impl IntoIterator<Item = S>,
        labels: usize,
        step: impl Fn(&S, usize) -> Vec<S>,
        budget: Budget,
    ) -> Option<Self> {
        let mut table = Self::closed_within(roots, labels, &step, budget);
        table.check(&step).then(|| core::mem::take(&mut table))
    }

    /// Closure that stops at the budget: sound, and complete only if it did
    /// not stop.
    pub(super) fn closed_within(
        roots: impl IntoIterator<Item = S>,
        labels: usize,
        step: impl Fn(&S, usize) -> Vec<S>,
        budget: Budget,
    ) -> Self {
        let mut states: Vec<S> = Vec::new();
        let mut index: BTreeMap<S, usize> = BTreeMap::new();
        let mut queue: VecDeque<usize> = VecDeque::new();
        let admit = |s: S,
                     states: &mut Vec<S>,
                     index: &mut BTreeMap<S, usize>,
                     queue: &mut VecDeque<usize>|
         -> Option<usize> {
            if let Some(&i) = index.get(&s) {
                return Some(i);
            }
            if states.len() >= budget.0 {
                return None;
            }
            let i = states.len();
            states.push(s.clone());
            let _fresh = index.insert(s, i);
            queue.push_back(i);
            Some(i)
        };
        for root in roots {
            let _ = admit(root, &mut states, &mut index, &mut queue);
        }
        let mut out: Vec<Vec<Vec<usize>>> = Vec::new();
        while let Some(i) = queue.pop_front() {
            let mut rows = Vec::with_capacity(labels);
            for a in 0..labels {
                let mut row: Vec<usize> = step(&states[i], a)
                    .into_iter()
                    .filter_map(|s| admit(s, &mut states, &mut index, &mut queue))
                    .collect();
                row.sort_unstable();
                row.dedup();
                rows.push(row);
            }
            if out.len() <= i {
                out.resize(i + 1, Vec::new());
            }
            out[i] = rows;
        }
        out.resize(states.len(), Vec::new());
        Self {
            states,
            index,
            labels,
            out,
        }
    }

    /// Recompute every row against the semantic step: soundness and
    /// outgoing completeness, the certificate the Lean `Closed` structure
    /// requires. Trusts nothing the builder recorded.
    pub(super) fn check(&self, step: impl Fn(&S, usize) -> Vec<S>) -> bool {
        self.states.iter().enumerate().all(|(i, s)| {
            self.out
                .get(i)
                .is_some_and(|rows| rows.len() == self.labels)
                && (0..self.labels).all(|a| {
                    let semantic: BTreeSet<usize> = {
                        let mut set = BTreeSet::new();
                        for t in step(s, a) {
                            match self.index.get(&t) {
                                Some(&j) => {
                                    let _ = set.insert(j);
                                }
                                None => return false,
                            }
                        }
                        set
                    };
                    let recorded: BTreeSet<usize> = self.out[i][a].iter().copied().collect();
                    recorded == semantic
                })
        })
    }

    pub(super) fn len(&self) -> usize {
        self.states.len()
    }

    pub(super) fn terminal(&self, i: usize) -> bool {
        self.out[i].iter().all(Vec::is_empty)
    }

    pub(super) fn successors(&self, i: usize) -> Vec<usize> {
        self.out[i].iter().flatten().copied().collect()
    }

    pub(super) fn reach(&self, i: usize) -> BTreeSet<usize> {
        reach([i], |&j| self.successors(j))
    }

    pub(super) fn sat(&self, i: usize, formula: &Formula) -> bool {
        match formula {
            Formula::Tt => true,
            Formula::Neg(f) => !self.sat(i, f),
            Formula::And(f, g) => self.sat(i, f) && self.sat(i, g),
            Formula::Dia(a, f) => self.out[i][*a].iter().any(|&j| self.sat(j, f)),
        }
    }

    /// The ranked apartness relation against `other`: `Some(n)` at the
    /// first rank at which the pair is apart. Pairs that never become apart
    /// are bisimilar.
    pub(super) fn apart(&self, other: &Self) -> BTreeMap<(usize, usize), usize> {
        assert_eq!(self.labels, other.labels, "one alphabet");
        let mut rank: BTreeMap<(usize, usize), usize> = BTreeMap::new();
        let mut n = 0;
        loop {
            n += 1;
            let mut fresh = Vec::new();
            for p in 0..self.len() {
                for (q, _) in other.states.iter().enumerate() {
                    if rank.contains_key(&(p, q)) {
                        continue;
                    }
                    let apart_at =
                        |p2: usize, q2: usize| rank.get(&(p2, q2)).is_some_and(|&r| r < n);
                    let left = (0..self.labels).any(|a| {
                        self.out[p][a]
                            .iter()
                            .any(|&p2| other.out[q][a].iter().all(|&q2| apart_at(p2, q2)))
                    });
                    let right = (0..self.labels).any(|a| {
                        other.out[q][a]
                            .iter()
                            .any(|&q2| self.out[p][a].iter().all(|&p2| apart_at(p2, q2)))
                    });
                    if left || right {
                        fresh.push((p, q));
                    }
                }
            }
            if fresh.is_empty() {
                return rank;
            }
            for pair in fresh {
                let _ = rank.insert(pair, n);
            }
        }
    }

    /// The greatest bisimulation between the two tables, as the complement
    /// of apartness.
    pub(super) fn bisimilar(&self, other: &Self) -> BTreeSet<(usize, usize)> {
        let apart = self.apart(other);
        (0..self.len())
            .flat_map(|p| (0..other.len()).map(move |q| (p, q)))
            .filter(|pair| !apart.contains_key(pair))
            .collect()
    }

    /// Every challenge of the relation has a reply inside it: the positive
    /// certificate, recomputed.
    pub(super) fn check_bisimulation(
        &self,
        other: &Self,
        relation: &BTreeSet<(usize, usize)>,
    ) -> bool {
        relation.iter().all(|&(p, q)| {
            (0..self.labels).all(|a| {
                self.out[p][a].iter().all(|&p2| {
                    other.out[q][a]
                        .iter()
                        .any(|&q2| relation.contains(&(p2, q2)))
                }) && other.out[q][a].iter().all(|&q2| {
                    self.out[p][a]
                        .iter()
                        .any(|&p2| relation.contains(&(p2, q2)))
                })
            })
        })
    }

    /// Extract a spoiler tree for an apart pair from the rank table.
    pub(super) fn spoiler(
        &self,
        other: &Self,
        rank: &BTreeMap<(usize, usize), usize>,
        p: usize,
        q: usize,
    ) -> Option<Spoiler> {
        let n = *rank.get(&(p, q))?;
        let below = |p2: usize, q2: usize| rank.get(&(p2, q2)).is_some_and(|&r| r < n);
        for a in 0..self.labels {
            for &p2 in &self.out[p][a] {
                if other.out[q][a].iter().all(|&q2| below(p2, q2)) {
                    let replies = other.out[q][a]
                        .iter()
                        .map(|&q2| (q2, self.spoiler(other, rank, p2, q2).expect("ranked below")))
                        .collect();
                    return Some(Spoiler {
                        left: true,
                        label: a,
                        target: p2,
                        replies,
                    });
                }
            }
            for &q2 in &other.out[q][a] {
                if self.out[p][a].iter().all(|&p2| below(p2, q2)) {
                    let replies = self.out[p][a]
                        .iter()
                        .map(|&p2| (p2, self.spoiler(other, rank, p2, q2).expect("ranked below")))
                        .collect();
                    return Some(Spoiler {
                        left: false,
                        label: a,
                        target: q2,
                        replies,
                    });
                }
            }
        }
        None
    }

    /// Recompute a spoiler tree at `(p, q)`: the challenge exists, and the
    /// replies are exactly the successors under the label, each apart below.
    pub(super) fn check_spoiler(&self, other: &Self, tree: &Spoiler, p: usize, q: usize) -> bool {
        let (challenger, defender) = if tree.left {
            (&self.out[p][tree.label], &other.out[q][tree.label])
        } else {
            (&other.out[q][tree.label], &self.out[p][tree.label])
        };
        if !challenger.contains(&tree.target) {
            return false;
        }
        let recorded: BTreeSet<usize> = tree.replies.iter().map(|(r, _)| *r).collect();
        let required: BTreeSet<usize> = defender.iter().copied().collect();
        recorded == required
            && tree.replies.iter().all(|(r, sub)| {
                if tree.left {
                    self.check_spoiler(other, sub, tree.target, *r)
                } else {
                    self.check_spoiler(other, sub, *r, tree.target)
                }
            })
    }

    /// Read a spoiler tree out as a distinguishing formula: true at the
    /// left state, false at the right.
    pub(super) fn distinguish(tree: &Spoiler) -> Formula {
        let inner = Formula::conj(
            tree.replies
                .iter()
                .map(|(_, sub)| {
                    let f = Self::distinguish(sub);
                    if tree.left {
                        f
                    } else {
                        Formula::Neg(Box::new(f))
                    }
                })
                .collect(),
        );
        let dia = Formula::Dia(tree.label, Box::new(inner));
        if tree.left {
            dia
        } else {
            Formula::Neg(Box::new(dia))
        }
    }
}

impl<S: Ord + Clone> Default for Table<S> {
    fn default() -> Self {
        Self {
            states: Vec::new(),
            index: BTreeMap::new(),
            labels: 0,
            out: Vec::new(),
        }
    }
}

/// The owned game kernel: the rank at which the existential player attracts
/// each vertex to `target`, choosing at owned vertices and forcing through
/// every successor at the opponent's; a stuck opponent loses.
pub(super) fn attractor<V: Ord + Clone>(
    vertices: &[V],
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
    target: impl Fn(&V) -> bool,
) -> BTreeMap<V, usize> {
    let mut rank: BTreeMap<V, usize> = vertices
        .iter()
        .filter(|v| target(v))
        .map(|v| (v.clone(), 0))
        .collect();
    loop {
        let mut fresh = Vec::new();
        for v in vertices {
            if rank.contains_key(v) {
                continue;
            }
            let next = succ(v);
            let value = if own(v) {
                next.iter().filter_map(|w| rank.get(w)).min().map(|r| r + 1)
            } else if next.iter().all(|w| rank.contains_key(w)) {
                Some(
                    next.iter()
                        .filter_map(|w| rank.get(w))
                        .max()
                        .map_or(1, |r| r + 1),
                )
            } else {
                None
            };
            if let Some(r) = value {
                fresh.push((v.clone(), r));
            }
        }
        if fresh.is_empty() {
            return rank;
        }
        for (v, r) in fresh {
            let _ = rank.insert(v, r);
        }
    }
}

/// A finite owned arena in explicit form: the vertices, their owners, their
/// successor lists, and the target set.
#[derive(Clone, Debug)]
pub(super) struct Graph<V> {
    pub(super) vertices: Vec<V>,
    pub(super) own: BTreeMap<V, bool>,
    pub(super) succ: BTreeMap<V, Vec<V>>,
    pub(super) target: BTreeSet<V>,
}

impl<V: Ord + Clone> Graph<V> {
    /// The closure from `roots` under `succ`, or `None` when the budget stops it.
    pub(super) fn close(
        roots: impl IntoIterator<Item = V>,
        own: impl Fn(&V) -> bool,
        succ: impl Fn(&V) -> Vec<V>,
        target: impl Fn(&V) -> bool,
        budget: Budget,
    ) -> Option<Self> {
        let mut graph = Self {
            vertices: Vec::new(),
            own: BTreeMap::new(),
            succ: BTreeMap::new(),
            target: BTreeSet::new(),
        };
        let mut queue: VecDeque<V> = roots.into_iter().collect();
        while let Some(v) = queue.pop_front() {
            if graph.own.contains_key(&v) {
                continue;
            }
            if graph.vertices.len() >= budget.0 {
                return None;
            }
            let mut next = succ(&v);
            next.sort();
            next.dedup();
            queue.extend(next.iter().cloned());
            graph.vertices.push(v.clone());
            let _ = graph.own.insert(v.clone(), own(&v));
            let _ = graph.succ.insert(v.clone(), next);
            if target(&v) {
                let _ = graph.target.insert(v);
            }
        }
        Some(graph)
    }

    pub(super) fn owns(&self, v: &V) -> bool {
        self.own.get(v).copied().unwrap_or(false)
    }

    pub(super) fn successors(&self, v: &V) -> Vec<V> {
        self.succ.get(v).cloned().unwrap_or_default()
    }

    pub(super) fn is_target(&self, v: &V) -> bool {
        self.target.contains(v)
    }

    /// The attractor ranks of the graph.
    pub(super) fn attractor(&self) -> BTreeMap<V, usize> {
        attractor(
            &self.vertices,
            |v| self.owns(v),
            |v| self.successors(v),
            |v| self.is_target(v),
        )
    }
}

/// A configuration of a priced arena: a vertex with its energy, or the sink
/// every underflow reaches.
pub(super) type Config<V, E> = Option<(V, E)>;

/// The priced expansion from `roots`: the sink is owned by the existential
/// player and has no move, so a stuck owner loses there; a move that
/// underflows reaches the sink. With `prune` the underflowing move is deleted
/// instead, the variant `Priced.Win.pruned` bounds and
/// `Counter.underflow_escapes` separates. `None` when the budget stops the
/// closure.
pub(super) fn expand<V: Ord + Clone, E: Ord + Clone>(
    roots: impl IntoIterator<Item = (V, E)>,
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
    target: impl Fn(&V) -> bool,
    price: impl Fn(&V, &V, &E) -> Option<E>,
    prune: bool,
    budget: Budget,
) -> Option<Graph<Config<V, E>>> {
    Graph::close(
        roots.into_iter().map(Some),
        |c| c.as_ref().is_none_or(|(v, _)| own(v)),
        |c| {
            let Some((v, e)) = c else {
                return Vec::new();
            };
            let mut next = Vec::new();
            for w in succ(v) {
                match price(v, &w, e) {
                    Some(f) => next.push(Some((w, f))),
                    None if prune => {}
                    None => next.push(None),
                }
            }
            next
        },
        |c| c.as_ref().is_some_and(|(v, _)| target(v)),
        budget,
    )
}

/// The negative certificate of the owned kernel as a shared graph: every
/// member carries a rank and, when owned, the one successor it chooses.
pub(super) type RankedCert<V> = BTreeMap<V, (usize, Option<V>)>;

/// Recompute the local rule at every member (`Ranked.attractorAt`): the
/// target, or the chosen successor is a real successor, a member, and of
/// lower rank, or every successor is a member of lower rank. Trusts nothing
/// beyond the rank and the choice; never solves the game.
pub(super) fn check_ranked<V: Ord + Clone>(
    cert: &RankedCert<V>,
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
    target: impl Fn(&V) -> bool,
) -> bool {
    cert.iter().all(|(v, (rank, choice))| {
        if target(v) {
            return true;
        }
        let next = succ(v);
        let below = |w: &V| cert.get(w).is_some_and(|(r, _)| r < rank);
        if own(v) {
            choice
                .as_ref()
                .is_some_and(|w| next.contains(w) && below(w))
        } else {
            next.iter().all(below)
        }
    })
}

/// Extract the ranked certificate from the attractor ranks: at an owned
/// attracted vertex that is not a target, one successor of lower rank
/// (`ranked_attractor`).
pub(super) fn ranked_of<V: Ord + Clone>(
    ranks: &BTreeMap<V, usize>,
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
    target: impl Fn(&V) -> bool,
) -> RankedCert<V> {
    ranks
        .iter()
        .map(|(v, &rank)| {
            let choice = (own(v) && !target(v)).then(|| {
                succ(v)
                    .into_iter()
                    .find(|w| ranks.get(w).is_some_and(|&r| r < rank))
                    .expect("an attracted owned vertex has a successor of lower rank")
            });
            (v.clone(), (rank, choice))
        })
        .collect()
}

/// The positive certificate of the owned kernel: a set the opponent holds
/// forever, with one escaping successor recorded at each opponent member.
pub(super) type TrapCert<V> = BTreeMap<V, Option<V>>;

/// Recompute the trap conditions at every member (`IsTrap.not_attractor`):
/// no target, every successor of an owned member is a member, and the
/// recorded escape of an opponent member is a real successor and a member.
pub(super) fn check_trap<V: Ord + Clone>(
    trap: &TrapCert<V>,
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
    target: impl Fn(&V) -> bool,
) -> bool {
    trap.iter().all(|(v, escape)| {
        if target(v) {
            return false;
        }
        let next = succ(v);
        if own(v) {
            next.iter().all(|w| trap.contains_key(w))
        } else {
            escape
                .as_ref()
                .is_some_and(|w| next.contains(w) && trap.contains_key(w))
        }
    })
}

/// The complement of the attractor as a trap (`isTrap_not_attractor`): every
/// unattracted vertex, with an unattracted successor as the escape at the
/// opponent's.
pub(super) fn trap_of<V: Ord + Clone>(
    vertices: &[V],
    ranks: &BTreeMap<V, usize>,
    own: impl Fn(&V) -> bool,
    succ: impl Fn(&V) -> Vec<V>,
) -> TrapCert<V> {
    vertices
        .iter()
        .filter(|v| !ranks.contains_key(v))
        .map(|v| {
            let escape = (!own(v)).then(|| {
                succ(v)
                    .into_iter()
                    .find(|w| !ranks.contains_key(w))
                    .expect("an unattracted opponent vertex has an unattracted successor")
            });
            (v.clone(), escape)
        })
        .collect()
}
