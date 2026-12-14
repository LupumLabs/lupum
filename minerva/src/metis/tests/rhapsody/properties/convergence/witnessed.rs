extern crate alloc;

use alloc::collections::BTreeSet;

use crate::metis::{Dot, DotSet, DotStore};
use proptest::prelude::*;

use super::super::{Seq, arb_ops_with_paste, run};

proptest! {
    /// The witnessed owed delta converges like the full state whenever the
    /// witness is honest (the peer's own maintained recording read, which
    /// cannot over-claim by construction), and its recording plane is
    /// exactly the owed residual: `woven \ witness`, bounded by what is
    /// owed, never the document. This is the arc-10 law over the store the
    /// witness exists for.
    #[test]
    fn prop_witnessed_delta_is_as_good_as_the_full_state(ops in arb_ops_with_paste()) {
        let (live, _) = run(&ops);
        for state in &live {
            for peer in &live {
                let witness = peer.store().woven();
                let delta = state.delta_for_witnessed(peer.context(), witness);

                let via_delta = peer.merge(&delta);
                let via_full = peer.merge(state);
                prop_assert_eq!(&via_delta, &via_full);
                prop_assert_eq!(via_delta.store().order(), via_full.store().order());

                let owed: BTreeSet<Dot> =
                    state.store().woven().difference(witness).collect();
                prop_assert_eq!(delta.store().skeleton_len(), owed.len());
            }
        }
    }

    /// An under-claiming witness stays exact: dropping claims can only
    /// over-serve, and the grow-only skeleton union absorbs the redundancy.
    /// The bottom witness is the extreme case and equals the bare read.
    #[test]
    fn prop_an_under_claiming_witness_stays_exact(ops in arb_ops_with_paste()) {
        let (live, _) = run(&ops);
        for state in &live {
            for peer in &live {
                let mut half = DotSet::new();
                for (index, dot) in peer.store().woven().dots().enumerate() {
                    if index % 2 == 0 {
                        let _ = half.insert(dot);
                    }
                }
                for witness in [&half, &DotSet::new()] {
                    let delta = state.delta_for_witnessed(peer.context(), witness);
                    let via_delta = peer.merge(&delta);
                    let via_full = peer.merge(state);
                    prop_assert_eq!(&via_delta, &via_full);
                }
                let bottomed = state.delta_for_witnessed(peer.context(), &DotSet::new());
                prop_assert_eq!(&bottomed, &state.delta_for(peer.context()));
            }
        }
    }

    /// An over-claiming witness cannot corrupt the fragment: every visible
    /// dot it ships rides with its locus (the visible-subset-of-skeleton
    /// value invariant), whatever the witness claims, and a peer merging
    /// the fragment stays internally valid. The maximal over-claim relative
    /// to any peer is the writer's own woven set (it claims every locus the
    /// fragment could otherwise carry), so that is the witness generated.
    #[test]
    fn prop_an_over_claiming_witness_cannot_corrupt_the_fragment(ops in arb_ops_with_paste()) {
        let (live, _) = run(&ops);
        for state in &live {
            for peer in &live {
                let over_claim = state.store().woven();
                let delta = state.delta_for_witnessed(peer.context(), over_claim);
                for dot in DotStore::dots(delta.store()) {
                    prop_assert!(delta.store().locus(dot).is_some());
                }
                let merged = peer.merge(&delta);
                for dot in DotStore::dots(merged.store()) {
                    prop_assert!(merged.store().locus(dot).is_some());
                }
            }
        }
    }

    /// The maintained recording have-set is the skeleton's key set: for
    /// every dot the run ever wove, membership in `woven()` coincides with
    /// the skeleton holding its locus, at every replica and at the fold.
    #[test]
    fn prop_woven_is_the_skeleton_key_set(ops in arb_ops_with_paste()) {
        let (live, record) = run(&ops);
        let forward = live.iter().fold(Seq::new(), |acc, r| acc.merge(r));
        for replica in live.iter().chain(core::iter::once(&forward)) {
            for &dot in record.woven.keys() {
                prop_assert_eq!(
                    replica.store().woven().contains(dot),
                    replica.store().locus(dot).is_some(),
                );
            }
            prop_assert_eq!(
                replica.store().woven().dots().count(),
                replica.store().skeleton_len(),
            );
        }
    }
}
