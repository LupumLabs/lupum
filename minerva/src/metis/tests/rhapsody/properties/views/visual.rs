extern crate alloc;

use crate::kairos::{Clock, TickCounter};
use crate::metis::{Anchor, DotSet, DotStore, Dotted, Locus, Retired, Rhapsody};
use proptest::prelude::*;

use super::super::super::{check_store_visual_anchors, d};
use super::super::{REPLICAS, Seq, arb_ops, arb_ops_with_paste, run};
use super::walk::enrich_with_sided_edits;

proptest! {
    /// C7: a visual insert round-trips through `order()` for arbitrary weave
    /// schedules. After any history, pick a caret at each visible position (and
    /// the document start), weave a fresh element at
    /// `anchor_for_visual_insert(after)` with a rank ABOVE `children_of(after)`,
    /// and the new element reads at exactly that slot: immediately after `after`
    /// (or first, when `after` is `None`).
    #[test]
    fn prop_visual_insert_round_trips_through_order(
        ops in arb_ops(), caret_pick in 0usize..16,
    ) {
        let (live, _) = run(&ops);
        // Insert at the last replica (station REPLICAS), a fresh station so its
        // dots are novel and its clock is its own.
        let station = u32::try_from(REPLICAS + 1).unwrap();
        let clk = Clock::with_default_config(TickCounter::new(), station).unwrap();
        let mut seq = live.iter().fold(Seq::new(), |acc, r| acc.merge(r));

        let visible_before = seq.store().order();
        // The caret sits after `after` (None = document start).
        let after = if visible_before.is_empty() {
            None
        } else {
            Some(visible_before[caret_pick % visible_before.len()])
        };
        let anchor = seq.store().anchor_for_visual_insert(after.map(Into::into));
        // Mint a rank above the anchor's current children (the visual-insert
        // rule's rank half): observe the highest-ranked current child, then mint.
        if let Some(top) = seq.store().children_of(anchor).next()
            && let Some(locus) = seq.store().locus(top)
        {
            clk.observe(locus.rank);
        }
        let dot = seq.next_dot(station);
        let rank = clk.now(0u16);
        let locus = Locus { anchor, rank };
        let mut rhapsody = Rhapsody::new();
        prop_assert!(rhapsody.weave(dot, locus));
        seq = seq.merge(&Dotted::from_store(rhapsody));

        // The new element reads at exactly the intended slot.
        let after_order = seq.store().order();
        let idx = after_order.iter().position(|&d| d == dot).unwrap();
        match after {
            None => prop_assert_eq!(idx, 0, "document-start insert reads first"),
            Some(a) => {
                let a_idx = after_order.iter().position(|&d| d == a).unwrap();
                prop_assert_eq!(idx, a_idx + 1, "the insert reads immediately after the caret element");
            }
        }
    }

    /// The anchor read off the order thread is the `Before`-chain descent at
    /// every caret, on every path that maintains the thread: the pure merge's
    /// rebuild, the in-place fold, stranding and repair, and excision. Few
    /// caret positions make the sided edits pile into deep chains.
    #[test]
    fn prop_visual_insert_anchor_agrees_with_the_chain_walk(
        ops in arb_ops_with_paste(),
        edits in prop::collection::vec((0usize..3, any::<bool>()), 0..12),
    ) {
        let (live, mut record) = run(&ops);
        for replica in &live {
            check_store_visual_anchors(replica.store());
        }
        let seq = enrich_with_sided_edits(&live, &mut record, &edits);
        check_store_visual_anchors(seq.store());
        for mut replica in live {
            replica.merge_from(&seq);
            check_store_visual_anchors(replica.store());
        }

        // Dropping one station strands whatever hangs on its dots; folding the
        // whole back repairs the stranded regions in place.
        let stations = 1..=u32::try_from(REPLICAS + 1).unwrap();
        for dropped in stations.clone() {
            let kept = stations.clone().filter(|&station| station != dropped);
            let mut partial = Dotted::from_store(seq.store().restrict(kept));
            check_store_visual_anchors(partial.store());
            partial.merge_from(&seq);
            check_store_visual_anchors(partial.store());
        }

        // Excision, then late arrivals still anchored on excised dots.
        let mut retired = DotSet::new();
        for &dot in &record.expelled {
            let _ = retired.insert(dot);
        }
        let mut condensed = seq.store().clone();
        let _ = condensed.condense(&Retired::trust(retired));
        check_store_visual_anchors(&condensed);
        let clk = Clock::with_default_config(TickCounter::new(), 9).unwrap();
        for (&gone, counter) in record.expelled.iter().zip((1..).step_by(2)) {
            let (late, ahead) = (d(9, counter), d(9, counter + 1));
            for (dot, anchor) in [
                (late, Anchor::After(gone.into())),
                (ahead, Anchor::Before(late.into())),
            ] {
                let rank = clk.now(0u16);
                let woven = condensed.weave(dot, Locus { anchor, rank });
                prop_assert!(woven);
            }
        }
        check_store_visual_anchors(&condensed);
    }
}
