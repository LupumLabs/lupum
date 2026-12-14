#![no_main]

//! Semantic fuzz target for the `Rhapsody` sequence store (PRD 0017): the crate's
//! second fuzzed *convergence* law (after `causal_convergence`), closing the
//! largest unfuzzed surface, ordering plus GC, which the wire targets
//! (`vv_from_bytes`, `envelope_from_prefix`, `have_set_from_bytes`) do not reach.
//! The input is read as an adversarial *op tape* over a three-replica fleet of
//! `Composer<Rhapsody>`, and the rhapsody frame codec (S117) is folded into every op so the
//! frame is fuzzed *semantically*, over reachable rhapsodies, not just as a parser. The
//! proptest `prop_rhapsody_op_tape_interpreter_matches_the_suite` guards the same laws
//! under `cargo test`; this drives them far deeper.
//!
//! # The op-tape encoding
//!
//! Input bytes are consumed two at a time as `(opcode, argument)`, capped at
//! [`MAX_OPS`] ops per run. `opcode % 7` selects the op; the argument's bits select
//! operands. A global monotonic tick supplies each weave's `Kairos` rank, so ranks
//! are distinct and totally ordered across the fleet.
//!
//! * `0` Weave: replica `argument % 3` weaves a fresh element anchored after one of
//!   its currently visible dots (or the origin), through `Composer::compose`.
//! * `1` Retract: replica `argument % 3` observed-removes one of its visible dots.
//! * `2` GossipDelta: replica `argument % 3` merges what replica `(argument / 3) %
//!   3` owes it (`owed_to(self.context())`).
//! * `3` GossipFull: replica `argument % 3` absorbs replica `(argument / 3) % 3`'s
//!   full state.
//! * `4` Condense: every replica condenses under one honest claim (dots invisible
//!   at every replica and known removed, gathered from the fleet).
//! * `5` OrderRead: replica `argument % 3`'s `order()` is read and checked against
//!   an independent reference walk.
//! * `6` WeaveBefore: replica `argument % 3` inserts BEFORE one of its visible dots
//!   (or the document start) through the `anchor_for_visual_insert` seam, generating
//!   the Fugue backward-run scenario (S127).
//!
//! Every rhapsody shipped or held (delta fragments and full states) is round-tripped
//! through `Rhapsody::to_bytes` / `from_bytes` and asserted byte-identical and
//! value-equal (a dangling anchor is a legal rhapsody the frame carries faithfully).
//!
//! # The laws
//!
//! After the tape, gossiping the fleet to convergence must:
//!
//! 1. reach one `order()` at every replica,
//! 2. be fold-order independent (forward fold equals backward fold),
//! 3. keep the skeleton grow-only across every op but condense (checked
//!    continuously),
//! 4. leave `order()` invariant across every condense cycle (checked at condense), and
//! 5. satisfy the strong list specification's order clause (S288): one total
//!    order must embed every visible order the whole run observed, checked by
//!    the in-run [`OrderLedger`] (the in-tree twin is
//!    `src/metis/tests/strong_list/`); each weave additionally asserts the
//!    parent-with-side to insert-at-position translation (a freshest-rank
//!    mint lands at exactly its intended visible index).

use libfuzzer_sys::fuzz_target;
use minerva::kairos::Kairos;
use minerva::metis::{Anchor, Composer, Dot, DotSet, DotStore, Dotted, Locus, Retired, Rhapsody};
use std::collections::{BTreeMap, BTreeSet};

/// The replica fleet size; station ids are `1..=3` (0 is not a valid station).
const REPLICAS: usize = 3;
/// The per-run op cap: fuzz iterations stay fast even on a long input.
const MAX_OPS: usize = 400;

fuzz_target!(|data: &[u8]| {
    let mut live: Vec<Composer<Rhapsody>> = (0..REPLICAS)
        .map(|i| Composer::new(station_of(i)))
        .collect();
    let mut peak_skeleton: Vec<usize> = vec![0usize; REPLICAS];
    let mut ever_removed: BTreeSet<Dot> = BTreeSet::new();
    let mut ledger = OrderLedger::new();
    let mut tick: u64 = 0;
    let mut condensed = false;

    for pair in data.chunks_exact(2).take(MAX_OPS) {
        let opcode = pair[0];
        let argument = pair[1];
        let replica = usize::from(argument % 3);
        let other = usize::from((argument / 3) % 3);

        match opcode % 7 {
            0 => {
                // Weave: anchor after a visible dot (or the origin), through compose.
                let station = station_of(replica);
                let visible = live[replica].state().store().order();
                let (anchor, intended) = if visible.is_empty() {
                    (Anchor::Origin, 0)
                } else {
                    let slot = usize::from(argument) % visible.len();
                    (Anchor::After(visible[slot].into()), slot + 1)
                };
                let rank = Kairos::new(tick, 0u16, station, 0u16);
                tick += 1;
                let (minted, delta) = live[replica].compose(|assigned| {
                    let mut rhapsody = Rhapsody::new();
                    let _ = rhapsody.weave(assigned, Locus { anchor, rank });
                    (rhapsody, DotSet::new())
                });
                round_trip_rhapsody(delta.store());
                round_trip_rhapsody(live[replica].state().store());
                let post = live[replica].state().store().order();
                assert_index_insertion(&visible, &post, minted, intended);
                ledger.observe(&post);
            }
            1 => {
                // Retract: observed-remove one visible dot (a no-op when none).
                let visible = live[replica].state().store().order();
                if !visible.is_empty() {
                    let victim = visible[usize::from(argument) % visible.len()];
                    let _ = ever_removed.insert(victim);
                    let mut superseded = DotSet::new();
                    let _ = superseded.insert(victim);
                    let _ = live[replica].retract(superseded);
                    round_trip_rhapsody(live[replica].state().store());
                    let post = live[replica].state().store().order();
                    ledger.observe(&post);
                }
            }
            2 => {
                // GossipDelta: merge what `other` owes `replica`.
                if replica != other {
                    let peer_context = live[replica].state().context().clone();
                    let delta = live[other].owed_to(&peer_context);
                    round_trip_rhapsody(delta.store());
                    let _ = live[replica]
                        .absorb(minerva::metis::Vouched::trust(station_of(other), &delta));
                    round_trip_rhapsody(live[replica].state().store());
                    let post = live[replica].state().store().order();
                    ledger.observe(&post);
                }
            }
            3 => {
                // GossipFull: absorb `other`'s full state.
                if replica != other {
                    let full = live[other].state().clone();
                    round_trip_rhapsody(full.store());
                    let _ = live[replica]
                        .absorb(minerva::metis::Vouched::trust(station_of(other), &full));
                    let post = live[replica].state().store().order();
                    ledger.observe(&post);
                }
            }
            4 => {
                // Condense: gather the honest removed-everywhere claim, condense all.
                let mut retired = DotSet::new();
                for &dot in &ever_removed {
                    let invisible_everywhere =
                        live.iter().all(|r| !r.state().store().is_visible(dot));
                    if invisible_everywhere {
                        let _ = retired.insert(dot);
                    }
                }
                // The global-oracle claim is the caller-gathered shape
                // `Retired::trust` documents (S115), not a `Retirement` gossip fold.
                let retired = Retired::trust(retired);
                for i in 0..REPLICAS {
                    let mut rhapsody = live[i].state().store().clone();
                    let before = rhapsody.order();
                    let _ = rhapsody.condense(&retired);
                    let after = rhapsody.order();
                    assert_eq!(before, after, "condense preserves order");
                    let context = live[i].state().context().clone();
                    let rebuilt = Dotted::try_new(rhapsody, context)
                        .unwrap_or_else(|_| live[i].state().clone());
                    live[i] = Composer::adopt(station_of(i), rebuilt);
                    ledger.observe(&after);
                }
                condensed = true;
            }
            5 => {
                // OrderRead: read and check against the independent reference.
                let rhapsody = live[replica].state().store();
                let got = rhapsody.order();
                assert_eq!(
                    got,
                    reference_order(rhapsody),
                    "order() matches the independent reference",
                );
                ledger.observe(&got);
            }
            _ => {
                // WeaveBefore: insert before a visible dot (or the document start)
                // through the visual-insert seam, generating the backward-run
                // scenario (S127).
                let station = station_of(replica);
                let visible = live[replica].state().store().order();
                let intended = if visible.is_empty() {
                    0
                } else {
                    usize::from(argument) % visible.len()
                };
                let after = if intended == 0 {
                    None
                } else {
                    Some(visible[intended - 1])
                };
                let anchor = live[replica]
                    .state()
                    .store()
                    .anchor_for_visual_insert(after.map(Into::into));
                let rank = Kairos::new(tick, 0u16, station, 0u16);
                tick += 1;
                let (minted, delta) = live[replica].compose(|assigned| {
                    let mut rhapsody = Rhapsody::new();
                    let _ = rhapsody.weave(assigned, Locus { anchor, rank });
                    (rhapsody, DotSet::new())
                });
                round_trip_rhapsody(delta.store());
                round_trip_rhapsody(live[replica].state().store());
                let post = live[replica].state().store().order();
                assert_index_insertion(&visible, &post, minted, intended);
                ledger.observe(&post);
            }
        }

        // The grow-only law, checked continuously: before any condense the skeleton
        // only grows (peak equals current); after a condense the peak only bounds it.
        for i in 0..REPLICAS {
            let now = live[i].state().store().skeleton_len();
            peak_skeleton[i] = peak_skeleton[i].max(now);
            if condensed {
                assert!(now <= peak_skeleton[i], "skeleton bounded by its peak");
            } else {
                assert_eq!(peak_skeleton[i], now, "skeleton is grow-only pre-condense");
            }
        }
    }

    assert_convergence(&live, &mut ledger);
});

/// Replica `i` writes as station `i + 1` (0 is not a valid station).
fn station_of(i: usize) -> u32 {
    u32::try_from(i + 1).unwrap_or(u32::MAX)
}

/// The wire round-trip law for one rhapsody frame: encode, decode, assert byte- and
/// value-identity. Dangling anchors are legal rhapsodies the frame carries faithfully.
///
/// The visible set embeds as a have-set frame whose decoder bounds dot
/// materialization by the input byte length (PRD 0016 anti-DoS budget). A dense-
/// above-a-hole visible set (a run materializing more dots than its bytes) does not
/// re-decode standalone, so the rhapsody frame around it does not either; the law is
/// asserted exactly where the have-set layer is total and skipped otherwise (the
/// S117 finding: the rhapsody codec is faithful, the limit is the inherited have-set
/// budget).
fn round_trip_rhapsody(rhapsody: &Rhapsody) {
    if !have_set_decodes(rhapsody) {
        return;
    }
    let Ok(bytes) = rhapsody.to_bytes() else {
        return;
    };
    let decoded =
        Rhapsody::from_bytes(&bytes).expect("a have-set-decodable rhapsody frame decodes");
    assert_eq!(
        decoded
            .to_bytes()
            .expect("an accepted frame remains v1-encodable"),
        bytes,
        "an accepted rhapsody frame must re-encode identically"
    );
    assert_eq!(
        &decoded, rhapsody,
        "the round trip must preserve the rhapsody"
    );
}

/// Whether the rhapsody's visible have-set re-decodes standalone under its own anti-DoS
/// dot budget (PRD 0016); the rhapsody frame inherits its refusals.
fn have_set_decodes(rhapsody: &Rhapsody) -> bool {
    let mut visible = DotSet::new();
    for dot in rhapsody.dots() {
        let _ = visible.insert(dot);
    }
    visible
        .encode_v1()
        .is_ok_and(|frame| DotSet::from_bytes(frame.as_bytes()).is_ok())
}

/// The naive reference order, independent of `Rhapsody::order`: gather every locus
/// reachable from the visible dots (chasing anchors to the origin), bucket by
/// [`Anchor`], rank-descending (dot-ascending on ties), and IN-ORDER walk
/// (Before-reversed, self, After), yielding visible dots and descending through
/// tombstones (S127).
fn reference_order(rhapsody: &Rhapsody) -> Vec<Dot> {
    let mut loci: BTreeMap<Dot, Locus> = BTreeMap::new();
    let mut frontier: Vec<Dot> = rhapsody.dots().collect();
    while let Some(dot) = frontier.pop() {
        if loci.contains_key(&dot) {
            continue;
        }
        if let Some(locus) = rhapsody.locus(dot) {
            let _ = loci.insert(dot, locus);
            // An anchor is a raw payload coordinate: one naming the non-dot
            // zero holds no locus, so the walk skips it exactly as the
            // `locus` lookup used to (ruling R-91).
            if let Some(anchor) = locus.anchor.dot().and_then(|raw| Dot::try_from(raw).ok()) {
                frontier.push(anchor);
            }
        }
    }

    let mut children: BTreeMap<Anchor, Vec<Dot>> = BTreeMap::new();
    for (&dot, locus) in &loci {
        children.entry(locus.anchor).or_default().push(dot);
    }
    for bucket in children.values_mut() {
        bucket.sort_by(|a, b| {
            let (ra, rb): (Kairos, Kairos) = (loci[a].rank, loci[b].rank);
            rb.cmp(&ra).then_with(|| a.cmp(b))
        });
    }

    enum Frame {
        Visit(Dot),
        Emit(Dot),
    }
    let mut order = Vec::new();
    let mut stack: Vec<Frame> = children
        .get(&Anchor::Origin)
        .map(|roots| roots.iter().rev().map(|&d| Frame::Visit(d)).collect())
        .unwrap_or_default();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Emit(dot) => {
                if rhapsody.is_visible(dot) {
                    order.push(dot);
                }
            }
            Frame::Visit(dot) => {
                if let Some(kids) = children.get(&Anchor::After(dot.into())) {
                    for &kid in kids.iter().rev() {
                        stack.push(Frame::Visit(kid));
                    }
                }
                stack.push(Frame::Emit(dot));
                if let Some(kids) = children.get(&Anchor::Before(dot.into())) {
                    for &kid in kids {
                        stack.push(Frame::Visit(kid));
                    }
                }
            }
        }
    }
    order
}

/// Gossip the fleet to convergence and assert the convergence laws, then the
/// strong-list verdict over every order the whole run observed (S288).
fn assert_convergence(live: &[Composer<Rhapsody>], ledger: &mut OrderLedger) {
    let states: Vec<Dotted<Rhapsody>> = live.iter().map(|r| r.state().clone()).collect();
    // Every pairwise merge from the pre-convergence snapshot is observed
    // first: the in-place loop below walks only one merge path, and a
    // transient contradiction in a skipped pair could hide behind the
    // healed full join (the S288 review's second finding; the in-tree
    // ledger exhibit pins the detection power).
    for i in 0..REPLICAS {
        for j in 0..REPLICAS {
            if i != j {
                let pairwise = states[i].merge(&states[j]);
                let order = pairwise.store().order();
                ledger.observe(&order);
            }
        }
    }
    let mut states = states;
    for _ in 0..REPLICAS {
        for i in 0..REPLICAS {
            for j in 0..REPLICAS {
                if i != j {
                    states[i] = states[i].merge(&states[j]);
                    // Every intermediate post-merge order is an observed
                    // state: a transient contradiction that later merges
                    // would heal must not escape the oracle (the S288
                    // review's first finding).
                    let order = states[i].store().order();
                    ledger.observe(&order);
                }
            }
        }
    }

    let forward = states
        .iter()
        .fold(Dotted::<Rhapsody>::new(), |acc, s| acc.merge(s));
    let backward = states
        .iter()
        .rev()
        .fold(Dotted::<Rhapsody>::new(), |acc, s| acc.merge(s));
    assert_eq!(forward, backward, "the fold must not depend on order");

    let target = forward.store().order();
    for state in &states {
        assert_eq!(
            state.store().order(),
            target,
            "every converged replica reads the one order"
        );
    }
    round_trip_rhapsody(forward.store());

    ledger.observe(&target);
    assert!(
        ledger.acyclic(),
        "the run's observed orders admit no single total order \
         (the strong list specification's order clause)"
    );
}

/// The parent-with-side to insert-at-position translation law (S288): under
/// the tape's freshest-rank mint (the global tick makes every new rank the
/// strict maximum, so the new element heads its sibling bucket), a weave
/// realizes exact index insertion: the post-op visible order is the pre-op
/// order with the minted dot at exactly the intended index. The in-tree twin
/// lives in `src/metis/tests/rhapsody_convergence/tape/ops.rs`.
fn assert_index_insertion(pre: &[Dot], post: &[Dot], minted: Dot, index: usize) {
    let mut expected: Vec<Dot> = pre.to_vec();
    expected.insert(index, minted);
    assert_eq!(
        post, expected,
        "a freshest-rank weave must land at its intended index"
    );
}

/// The strong-list oracle's ledger (S288): every element and every
/// adjacent-pair constraint any observed visible order has asserted. The
/// in-tree twin, with the cycle-witness refusal evidence and its own
/// falsifier exhibits, is `src/metis/tests/strong_list/`; this copy keeps
/// the op-tape discipline (the fuzz target carries its own logic) and asks
/// only the yes/no question.
struct OrderLedger {
    nodes: BTreeSet<Dot>,
    edges: BTreeSet<(Dot, Dot)>,
}

impl OrderLedger {
    const fn new() -> Self {
        Self {
            nodes: BTreeSet::new(),
            edges: BTreeSet::new(),
        }
    }

    /// Records one observed visible order: every element, every adjacent pair.
    fn observe(&mut self, state: &[Dot]) {
        for &dot in state {
            let _ = self.nodes.insert(dot);
        }
        for pair in state.windows(2) {
            let _ = self.edges.insert((pair[0], pair[1]));
        }
    }

    /// Whether one total order extends every recorded constraint (Kahn).
    fn acyclic(&self) -> bool {
        let mut incoming: BTreeMap<Dot, usize> = self.nodes.iter().map(|&n| (n, 0)).collect();
        let mut forward: BTreeMap<Dot, Vec<Dot>> = BTreeMap::new();
        for &(u, v) in &self.edges {
            forward.entry(u).or_default().push(v);
            *incoming.entry(v).or_default() += 1;
        }
        let mut ready: Vec<Dot> = incoming
            .iter()
            .filter_map(|(&n, &degree)| (degree == 0).then_some(n))
            .collect();
        let mut emitted = 0usize;
        while let Some(next) = ready.pop() {
            emitted += 1;
            if let Some(successors) = forward.get(&next) {
                for &v in successors {
                    let degree = incoming.get_mut(&v).expect("every edge end is a node");
                    *degree -= 1;
                    if *degree == 0 {
                        ready.push(v);
                    }
                }
            }
        }
        emitted == self.nodes.len()
    }
}
