//! The Verus micro-benchmark ruling R-112 owes beside the Aeneas pilot.
//!
//! One pointwise lattice operation and one genuinely quantified law: the
//! array spelling of the version-vector merge, with the upper-bound law
//! quantified over every index. The point is not this lemma; the point
//! is the specification and trigger burden, recorded in the pilot record
//! beside the Aeneas result for the same shape of fact.
//!
//! Run with `../verify.sh`; it checks the Verus version and binary hash first.

use vstd::prelude::*;

verus! {

/// Pointwise join of two equal-length counter rows.
fn join(a: &Vec<u64>, b: &Vec<u64>) -> (out: Vec<u64>)
    requires
        a.len() == b.len(),
    ensures
        out.len() == a.len(),
        forall|i: int|
            0 <= i < out.len() ==> out[i] == if a[i] >= b[i] { a[i] } else { b[i] },
{
    let mut out: Vec<u64> = Vec::new();
    let mut k: usize = 0;
    while k < a.len()
        invariant
            k <= a.len(),
            a.len() == b.len(),
            out.len() == k,
            forall|i: int|
                0 <= i < k ==> out[i] == if a[i] >= b[i] { a[i] } else { b[i] },
        decreases a.len() - k,
    {
        let x = a[k];
        let y = b[k];
        out.push(if x >= y { x } else { y });
        k += 1;
    }
    out
}

/// The quantified law: the pointwise join bounds both rows from above.
proof fn join_is_upper_bound(a: Seq<u64>, b: Seq<u64>, out: Seq<u64>)
    requires
        a.len() == b.len(),
        out.len() == a.len(),
        forall|i: int|
            0 <= i < out.len() ==> out[i] == if a[i] >= b[i] { a[i] } else { b[i] },
    ensures
        forall|i: int| 0 <= i < out.len() ==> a[i] <= out[i] && b[i] <= out[i],
{
}

} // verus!
