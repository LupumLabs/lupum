#![no_main]

//! Semantic fuzz target for the causal store kernel (PRD 0015): the crate's first
//! fuzzed *convergence* law, where the wire targets (`vv_from_bytes`,
//! `envelope_from_prefix`, `have_set_from_bytes`) fuzz only the parsers. The input
//! is read as an adversarial *op tape* over a three-replica fleet, and after
//! interpreting the whole tape the kernel's semantic laws are asserted on the
//! resulting states. The proptest `prop_op_tape_interpreter_matches_the_suite`
//! guards the same five laws under `cargo test`; this drives them far deeper, over
//! op schedules a bounded proptest run never reaches.
//!
//! # The op-tape encoding
//!
//! Input bytes are consumed two at a time as `(opcode, argument)`, capped at
//! [`MAX_OPS`] ops per run so a single fuzz iteration stays fast. `opcode % 5`
//! selects the op; the argument's bits select the operands:
//!
//! * `0` Add: replica `argument % 3` mints a fresh dot under key `(argument / 3) %
//!   KEYS` and merges the singleton write delta.
//! * `1` RemoveObserved: replica `argument % 3` supersedes the dots it currently
//!   holds under key `(argument / 3) % KEYS`.
//! * `2` GossipFull: replica `argument % 3` merges replica `(argument / 3) % 3`'s
//!   full state.
//! * `3` GossipDelta: replica `argument % 3` merges what replica `(argument / 3) %
//!   3` owes it (`other.delta_for(self.context())`), exercising the delta theorem
//!   under adversarial schedules.
//! * `4` ContextRoundTrip: replica `argument % 3`'s context is encoded with
//!   `to_bytes`, decoded with `from_bytes`, and the round trip is asserted
//!   byte-identical and value-equal (the wire laws under semantic states rather
//!   than raw bytes).
//!
//! # The oracle and the five laws
//!
//! A global oracle records every minted dot with its key and every dot a removal
//! superseded. After the tape, folding all replicas together must:
//!
//! 1. be fold-order invariant (forward fold equals backward fold),
//! 2. match the oracle (store holds exactly the never-expelled minted dots under
//!    their keys; context holds exactly the minted dots),
//! 3. absorb every replica (the fold merged with each replica equals the fold),
//! 4. satisfy the delta theorem per ordered pair (`b.merge(a.delta_for(b.ctx))`
//!    equals `b.merge(a)`), and
//! 5. be coverable (each replica, rebuilt from its own parts via `try_new`, is
//!    `Ok`).

use libfuzzer_sys::fuzz_target;
use minerva::metis::{Dot, DotMap, DotSet, Dotted};
use std::collections::{BTreeMap, BTreeSet};

/// The document shape: caller keys over bare presence dots (observed-remove).
type Doc = Dotted<DotMap<u8, DotSet>>;

/// The replica fleet size; station ids are `0..=2`.
const REPLICAS: usize = 3;
/// The key domain, kept small so removals and concurrent writes actually collide.
const KEYS: u8 = 3;
/// The per-run op cap: fuzz iterations stay fast even on a long input.
const MAX_OPS: usize = 400;

fuzz_target!(|data: &[u8]| {
    let mut live: Vec<Doc> = (0..REPLICAS).map(|_| Dotted::new()).collect();
    let mut minted: BTreeMap<Dot, u8> = BTreeMap::new();
    let mut expelled: BTreeSet<Dot> = BTreeSet::new();

    for pair in data.chunks_exact(2).take(MAX_OPS) {
        let opcode = pair[0];
        let argument = pair[1];
        let replica = usize::from(argument % 3);
        let other = usize::from((argument / 3) % 3);
        let key = (argument / 3) % KEYS;
        match opcode % 5 {
            0 => {
                // Add: mint a fresh dot under `key`, merge the singleton delta.
                let station = replica as u32;
                let dot = live[replica].next_dot(station);
                let mut held = DotSet::new();
                assert!(held.insert(dot), "a fresh dot is always new");
                let delta = Dotted::from_store(DotMap::singleton(key, held));
                live[replica] = live[replica].merge(&delta);
                let _ = minted.insert(dot, key);
            }
            1 => {
                // RemoveObserved: supersede the dots held under `key`.
                let observed = live[replica].store().get(&key).cloned().unwrap_or_default();
                for dot in observed.dots() {
                    let _ = expelled.insert(dot);
                }
                let delta: Doc = Dotted::from_context(observed);
                live[replica] = live[replica].merge(&delta);
            }
            2 => {
                // GossipFull: merge the other replica's full state.
                let learned = live[replica].merge(&live[other]);
                live[replica] = learned;
            }
            3 => {
                // GossipDelta: merge exactly what the other replica owes this one.
                let delta = live[other].delta_for(live[replica].context());
                live[replica] = live[replica].merge(&delta);
            }
            _ => {
                // ContextRoundTrip: the have-set wire laws under a semantic state.
                let context = live[replica].context();
                let frame = context.encode_v1().expect("the bounded context is v1-encodable");
                let decoded = DotSet::from_bytes_with_budget(
                    frame.as_bytes(),
                    frame.required_budget(),
                )
                .expect("the frame's exact budget admits it");
                assert_eq!(
                    decoded
                        .encode_v1()
                        .expect("decoded v1 counts remain representable")
                        .as_bytes(),
                    frame.as_bytes(),
                    "an accepted context frame must re-encode identically"
                );
                assert_eq!(
                    &decoded, context,
                    "the round trip must preserve the context"
                );
            }
        }
    }

    assert_laws(&live, &minted, &expelled);
});

/// Asserts the five convergence laws on the post-tape fleet against the oracle.
///
/// The high-volume twin of `prop_op_tape_interpreter_matches_the_suite`; the two
/// copies are kept structurally parallel on purpose.
fn assert_laws(live: &[Doc], minted: &BTreeMap<Dot, u8>, expelled: &BTreeSet<Dot>) {
    // Law 1: fold-order invariance.
    let forward = live.iter().fold(Doc::new(), |acc, doc| acc.merge(doc));
    let backward = live
        .iter()
        .rev()
        .fold(Doc::new(), |acc, doc| acc.merge(doc));
    assert_eq!(forward, backward, "the fold must not depend on order");

    // Law 2: the oracle. The fold's store is exactly the never-expelled minted
    // dots under their keys, and its context is exactly the minted dots.
    let mut survivors: DotMap<u8, DotSet> = DotMap::new();
    for (&dot, &key) in minted {
        if expelled.contains(&dot) {
            continue;
        }
        let mut held: DotSet = survivors.get(&key).cloned().unwrap_or_default();
        assert!(held.insert(dot), "each minted dot is distinct");
        let _ = survivors.insert(key, held);
    }
    assert_eq!(
        forward.store(),
        &survivors,
        "the store must be the oracle's survivors"
    );
    let mut seen = DotSet::new();
    for &dot in minted.keys() {
        let _ = seen.insert(dot);
    }
    assert_eq!(
        forward.context(),
        &seen,
        "the context must be every minted dot"
    );

    // Law 3: absorption. The fold merged with each replica is the fold.
    for doc in live {
        assert_eq!(
            &forward.merge(doc),
            &forward,
            "the fold absorbs every replica"
        );
    }

    // Law 4: the delta theorem, per ordered replica pair.
    for a in live {
        for b in live {
            let via_delta = b.merge(&a.delta_for(b.context()));
            let via_full = b.merge(a);
            assert_eq!(via_delta, via_full, "a delta is as good as the full state");
        }
    }

    // Law 5: coveredness. Each replica rebuilt from its own parts is Ok.
    for doc in live {
        let rebuilt = Dotted::try_new(doc.store().clone(), doc.context().clone());
        assert!(
            rebuilt.is_ok(),
            "every live pair is covered by its own context"
        );
    }
}
