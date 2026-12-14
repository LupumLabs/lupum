extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::{Record, Seq, arb_ops_with_paste, reference_order, run};
use crate::metis::Dot;
use proptest::prelude::*;

/// The naive order of a per-replica record slice: the reference algorithm run
/// against exactly the dots one replica holds. Used by the per-replica reads so
/// the oracle matches what a single replica (not the fold) can see.
fn naive_order_of(seq: &Seq, record: &Record) -> Vec<Dot> {
    // Restrict the oracle to the loci this replica actually carries (a
    // replica may hold a strict subset after partial gossip), and expel the
    // dots it does not currently show.
    let mut woven = BTreeMap::new();
    let mut expelled = BTreeSet::new();
    for (&dot, &locus) in &record.woven {
        if seq.store().locus(dot).is_some() {
            let _ = woven.insert(dot, locus);
            if !seq.store().is_visible(dot) {
                let _ = expelled.insert(dot);
            }
        }
    }
    reference_order(&Record { woven, expelled })
}

proptest! {
    /// C8 law: the maintained (cached) `order()` agrees with the naive
    /// independent reference on EVERY reachable state, not just the fold. After
    /// any history, each individual replica's `order()` equals the reference
    /// order built from the oracle restricted to that replica's loci. The
    /// cache never diverges from the algorithm it accelerates.
    #[test]
    fn prop_cached_order_agrees_with_naive_on_every_replica(ops in arb_ops_with_paste()) {
        let (live, record) = run(&ops);
        for seq in &live {
            let got = seq.store().order();
            let expected = naive_order_of(seq, &record);
            prop_assert_eq!(got, expected);
        }
    }
}
