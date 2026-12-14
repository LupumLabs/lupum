extern crate alloc;

use super::super::{Seq, clock, insert, position_of_run};
use alloc::vec::Vec;

#[test]
fn test_sibling_determinism() {
    let mut a = Seq::new();
    let mut b = Seq::new();
    let ca = clock(1);
    let cb = clock(2);

    let da = insert(&mut a, &ca, 1, None);
    let db = insert(&mut b, &cb, 2, None);

    let ra = a.store().locus(da).unwrap().rank;
    let rb = b.store().locus(db).unwrap().rank;

    let ab = a.merge(&b);
    let ba = b.merge(&a);
    assert_eq!(ab.store().order(), ba.store().order());

    let order = ab.store().order();
    let expected = if ra > rb { [da, db] } else { [db, da] };
    assert_eq!(order, expected);
}

#[test]
fn test_chain_reads_in_typing_order() {
    let mut r = Seq::new();
    let clk = clock(1);
    let mut anchor = None;
    let mut typed = Vec::new();
    for _ in 0..5 {
        let dot = insert(&mut r, &clk, 1, anchor);
        typed.push(dot);
        anchor = Some(dot);
    }
    assert_eq!(r.store().order(), typed);
}

#[test]
fn test_two_chains_at_the_origin_stay_contiguous() {
    let mut a = Seq::new();
    let mut b = Seq::new();
    let ca = clock(1);
    let cb = clock(2);

    let mut a_chain = Vec::new();
    let mut a_anchor = None;
    for _ in 0..3 {
        let dot = insert(&mut a, &ca, 1, a_anchor);
        a_chain.push(dot);
        a_anchor = Some(dot);
    }
    let mut b_chain = Vec::new();
    let mut b_anchor = None;
    for _ in 0..3 {
        let dot = insert(&mut b, &cb, 2, b_anchor);
        b_chain.push(dot);
        b_anchor = Some(dot);
    }

    let merged = a.merge(&b);
    let order = merged.store().order();

    let a_pos = position_of_run(&order, &a_chain);
    let b_pos = position_of_run(&order, &b_chain);
    assert!(a_pos.is_some(), "a-chain not contiguous: {order:?}");
    assert!(b_pos.is_some(), "b-chain not contiguous: {order:?}");
    assert_eq!(order.len(), a_chain.len() + b_chain.len());

    let ra = merged.store().locus(a_chain[0]).unwrap().rank;
    let rb = merged.store().locus(b_chain[0]).unwrap().rank;
    if ra > rb {
        assert!(a_pos.unwrap() < b_pos.unwrap());
    } else {
        assert!(b_pos.unwrap() < a_pos.unwrap());
    }
}
