//! Crate-private initial issuance boundary; there is no public issuer or refill.
//!
//! Crate privacy prevents external callers from issuing grants, but does not
//! isolate sibling modules. The maintained crate must preserve this issuance
//! discipline; Rust ownership alone does not establish external authority or
//! effect completion.

use super::bounds::{Bounds, UnorderedBounds};
use super::shared_bounds::{Allowance, SharedBounds};

pub(crate) fn issue(
    left_lower: u32,
    left_upper: u32,
    right_lower: u32,
    right_upper: u32,
    credits: u32,
) -> Result<SharedBounds, UnorderedBounds> {
    let left = Bounds::new(left_lower, left_upper)?;
    let right = Bounds::new(right_lower, right_upper)?;
    Ok(SharedBounds::from_issued(
        left,
        right,
        Allowance::issue(credits),
    ))
}

/// Keep grant creation crate-private; sibling modules remain inside the trust boundary.
pub(crate) fn grant_for_client(credits: u32) -> Allowance {
    Allowance::issue(credits)
}
