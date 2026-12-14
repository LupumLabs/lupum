extern crate alloc;

use alloc::collections::BTreeMap;

use super::{arb_notes, roster};
use crate::metis::{DotSet, Purview, Received};
use proptest::prelude::*;

proptest! {
    /// Rows are evidence-order-invariant: any permutation and duplication of a
    /// fixed multiset of `note` calls yields the identical tracker.
    #[test]
    fn prop_rows_are_evidence_order_invariant(
        (notes, permuted) in arb_notes()
            .prop_flat_map(|n| (Just(n.clone()), Just(n).prop_shuffle())),
    ) {
        let mut a = Purview::new(roster());
        for (peer, seen) in &notes {
            a.note(&Received::trust(*peer, seen.clone())).unwrap();
        }
        // Duplicate every note in the permuted stream: duplication is absorbed.
        let mut b = Purview::new(roster());
        for (peer, seen) in &permuted {
            b.note(&Received::trust(*peer, seen.clone())).unwrap();
            b.note(&Received::trust(*peer, seen.clone())).unwrap();
        }
        prop_assert_eq!(&a, &b);
    }

    /// Rows are monotone: no row ever regresses across a note, whatever its
    /// staleness.
    #[test]
    fn prop_rows_never_regress(notes in arb_notes()) {
        let roster = roster();
        let mut purview = Purview::new(roster.iter().copied());
        let mut last: BTreeMap<u32, DotSet> =
            roster.iter().map(|&p| (p, DotSet::new())).collect();
        for (peer, seen) in &notes {
            purview.note(&Received::trust(*peer, seen.clone())).unwrap();
            for &p in &roster {
                let now = purview.of(p).unwrap();
                let before = &last[&p];
                // Monotone growth: the row is its own merge with the prior row.
                let rejoin = now.merge(before);
                prop_assert_eq!(&rejoin, now);
                let _ = last.insert(p, now.clone());
            }
        }
    }
}
