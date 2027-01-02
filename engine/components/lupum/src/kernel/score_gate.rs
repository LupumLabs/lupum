//! Penalize before clipping. A common ceiling midpoint moves by no more
//! than the score that moved it, even when crossing into overlap.

pub(crate) fn valid(score: i32) -> bool {
    matches!(score, -10_000..=10_000)
}

/// A zero divisor disables the penalty. The input is an admitted score.
pub(crate) fn adjust(score: i32, work: u64, unit: u64) -> i32 {
    let Some(cost) = work.checked_div(unit) else {
        return score;
    };
    if cost >= 20_000 {
        return -10_000;
    }
    let net = score as i64 - cost as i64;
    if net < -10_000 { -10_000 } else { net as i32 }
}

/// Extrema use MIN for an absent failure and MAX for an absent pass.
pub(crate) fn floor(best_fail: i32, worst_pass: i32) -> Option<i32> {
    if best_fail < worst_pass {
        return None;
    }
    // Widen to i64 so arbitrary i32 inputs never overflow; shift into the
    // nonnegative range so division rounds down on both sides of zero.
    let midpoint = (worst_pass as i64 + best_fail as i64 + 20_001) / 2 - 10_000;
    if midpoint <= -10_000 {
        Some(-9_999)
    } else if midpoint > 10_000 {
        Some(10_000)
    } else {
        Some(midpoint as i32)
    }
}

pub(crate) fn clip(passed: bool, score: i32, boundary: i32) -> i32 {
    if passed && score < boundary {
        boundary
    } else if !passed && score >= boundary {
        if boundary == i32::MIN {
            i32::MIN
        } else {
            boundary - 1
        }
    } else {
        score
    }
}
