use super::super::super::support::dot;
use super::{Doc, arb_ops, run};
use crate::metis::{DotSet, DotStore};
use proptest::prelude::*;

proptest! {
    /// The pair merge is the semilattice join over run-reached states.
    #[test]
    fn prop_merge_is_a_semilattice_join(ops in arb_ops()) {
        let (live, _) = run(&ops);
        let (a, b, c) = (&live[0], &live[1], &live[2]);
        prop_assert_eq!(a.merge(b), b.merge(a));
        prop_assert_eq!(a.merge(b).merge(c), a.merge(&b.merge(c)));
        prop_assert_eq!(&a.merge(a), a);
        prop_assert_eq!(&a.merge(&Doc::new()), a);
    }

    /// A dot survives iff no side that saw it has dropped it.
    #[test]
    fn prop_survivor_law_is_exact(
        (a_ctx, a_keep) in arb_covered(), (b_ctx, b_keep) in arb_covered(),
    ) {
        let merged = a_keep.causal_merge(&a_ctx, &b_keep, &b_ctx);
        for station in 0u32..3 {
            for counter in 1u64..8 {
                let probe = dot(station, counter);
                let survives = (a_keep.contains(probe) && b_keep.contains(probe))
                    || (a_keep.contains(probe) && !b_ctx.contains(probe))
                    || (b_keep.contains(probe) && !a_ctx.contains(probe));
                prop_assert_eq!(merged.contains(probe), survives);
            }
        }
    }

    /// The in-place pair fold agrees with the pure merge on every run-reached
    /// state: `merge_from` is `merge` in cost clothing (S182). Exercises the
    /// `DotMap` override, the `DotSet` override underneath it, and the
    /// in-place context union in one law.
    #[test]
    fn prop_merge_from_agrees_with_merge(ops in arb_ops()) {
        let (live, _) = run(&ops);
        for a in &live {
            for b in &live {
                let mut folded = a.clone();
                folded.merge_from(b);
                prop_assert_eq!(folded, a.merge(b));
            }
        }
    }

    /// The `DotSet` store override agrees with the pure survivor merge on
    /// arbitrary covered pairs, including mid-prefix removals (the floor
    /// retraction path).
    #[test]
    fn prop_dot_set_in_place_fold_agrees(
        (a_ctx, a_keep) in arb_covered(), (b_ctx, b_keep) in arb_covered(),
    ) {
        let pure = a_keep.causal_merge(&a_ctx, &b_keep, &b_ctx);
        let mut folded = a_keep;
        folded.causal_merge_from(&a_ctx, &b_keep, &b_ctx);
        prop_assert_eq!(folded, pure);
    }

    /// Dense prefixes exercise compact rebuilds as well as point removal;
    /// sparse exceptions and unrelated station history share the same law.
    #[test]
    fn prop_dot_set_hybrid_matches_pure_on_compact_prefixes(
        (a_ctx, mut a_keep) in arb_compact_covered(),
        (b_ctx, b_keep) in arb_compact_covered(),
    ) {
        let pure = a_keep.causal_merge(&a_ctx, &b_keep, &b_ctx);
        a_keep.causal_merge_from(&a_ctx, &b_keep, &b_ctx);
        prop_assert_eq!(a_keep, pure);
    }

    /// Sparse context selection and the no-removal shortcut do not require
    /// either representable pair to satisfy the coverage invariant.
    #[test]
    fn prop_dot_set_sparse_context_matches_pure_without_coverage(
        (self_context, _) in arb_covered(),
        (_, held) in arb_compact_covered(),
        (_, other) in arb_covered(),
        seen in prop::collection::vec((0u32..6, 1u64..97), 0..8),
    ) {
        let mut sparse_context = DotSet::new();
        for (station, counter) in seen {
            let _ = sparse_context.insert(dot(station, counter));
        }
        for other_context in [&sparse_context, &other.intersect(&sparse_context)] {
            let pure = held.causal_merge(&self_context, &other, other_context);
            let mut folded = held.clone();
            folded.causal_merge_from(&self_context, &other, other_context);
            prop_assert_eq!(folded, pure);
        }
    }

    /// Context is the knowledge join; store sits below the plain union.
    #[test]
    fn prop_projections_split_knowledge_from_survival(ops in arb_ops()) {
        let (live, _) = run(&ops);
        let (a, b) = (&live[0], &live[1]);
        let merged = a.merge(b);
        prop_assert_eq!(merged.context(), &a.context().merge(b.context()));

        let store_union = a
            .store()
            .causal_merge(&DotSet::new(), b.store(), &DotSet::new());
        for (key, held) in merged.store() {
            let both = store_union.get(key).expect("survivors come from the union");
            for held_dot in held.difference(&DotSet::new()) {
                prop_assert!(both.contains(held_dot));
            }
        }
    }
}

fn arb_covered() -> impl Strategy<Value = (DotSet, DotSet)> {
    prop::collection::vec(((0u32..3, 1u64..8), prop::bool::ANY), 0..16).prop_map(|seen| {
        let mut context = DotSet::new();
        let mut store = DotSet::new();
        for ((station, counter), keep) in seen {
            let _ = context.insert(dot(station, counter));
            if keep {
                let _ = store.insert(dot(station, counter));
            }
        }
        (context, store)
    })
}

fn arb_compact_covered() -> impl Strategy<Value = (DotSet, DotSet)> {
    prop::collection::vec(
        (
            0u32..4,
            0u64..65,
            0u64..65,
            prop::collection::vec((1u64..97, prop::bool::ANY), 0..8),
        ),
        0..6,
    )
    .prop_map(|rows| {
        let mut context = DotSet::new();
        let mut store = DotSet::new();
        for (station, held_floor, seen_floor, exceptions) in rows {
            for counter in 1..=held_floor.max(seen_floor) {
                let _ = context.insert(dot(station, counter));
                if counter <= held_floor {
                    let _ = store.insert(dot(station, counter));
                }
            }
            for (counter, keep) in exceptions {
                let _ = context.insert(dot(station, counter));
                if keep {
                    let _ = store.insert(dot(station, counter));
                }
            }
        }
        (context, store)
    })
}
