//! The forward cube axiom of a marked box, and the table of the count
//! recursion that it certifies.
//!
//! The cube at `x` on distinct axes `a, b, c` has the eight vertices
//! `x + 1(A)`, `A` a subset of `{a, b, c}`. The forward cube axiom
//! (`ForwardCube` of the Lean definitions) forbids a reached `x` whose cube
//! has `x + e_a + e_c` as its only illegal vertex. The condition is symmetric
//! in `a` and `c`, so the scan takes `a < c` and `b` different from both.
//! Under the axiom the count recursion counts run classes, chordal or not.
//!
//! A child of the table module, declared after `reach`, so that it uses the
//! private helpers there unchanged; same extraction shape as that module.

use super::reach::reach_table;
use super::{KernelError, above_at, admit, bit, digits, euler_table};

/// Whether `x + e_a + e_c` is the only illegal vertex of the cube at `x` on
/// the axes `a, b, c`: illegal, while the seven vertices `x + 1(A)` with `A`
/// a subset of `{a, b, c}` other than `{a, c}` are legal. For distinct axes
/// below `K`.
fn lone_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    a: usize,
    b: usize,
    c: usize,
) -> bool {
    let ea = bit(a);
    let eb = bit(b);
    let ec = bit(c);
    !above_at(extent, marks, x, ea | ec)
        && above_at(extent, marks, x, 0)
        && above_at(extent, marks, x, ea)
        && above_at(extent, marks, x, eb)
        && above_at(extent, marks, x, ec)
        && above_at(extent, marks, x, ea | eb)
        && above_at(extent, marks, x, eb | ec)
        && above_at(extent, marks, x, ea | eb | ec)
}

/// Whether some axis `b` other than `a` and `c` has [`lone_at`] at `x`.
fn lone_third<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    a: usize,
    c: usize,
) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < K && !found {
        if b != a && b != c && lone_at(extent, marks, x, a, b, c) {
            found = true;
        }
        b += 1;
    }
    found
}

/// Whether some axis `c` above `a` has [`lone_third`] at `x`.
fn lone_pair<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    a: usize,
) -> bool {
    let mut found = false;
    let mut c = 0;
    while c < K && !found {
        if a < c && lone_third(extent, marks, x, a, c) {
            found = true;
        }
        c += 1;
    }
    found
}

/// The forward cube axiom at `x`: no axis `a` has [`lone_pair`] at `x`.
fn forward_at<const K: usize>(extent: &[usize; K], marks: &[bool], x: &[usize; K]) -> bool {
    let mut holds = true;
    let mut a = 0;
    while a < K && holds {
        if lone_pair(extent, marks, x, a) {
            holds = false;
        }
        a += 1;
    }
    holds
}

/// Whether [`forward_at`] holds at the vertex of every cell true in `seen`.
fn forward_on<const K: usize>(extent: &[usize; K], marks: &[bool], seen: &[bool]) -> bool {
    let mut holds = true;
    let mut c = 0;
    while c < seen.len() && holds {
        if seen[c] && !forward_at(extent, marks, &digits(extent, c)) {
            holds = false;
        }
        c += 1;
    }
    holds
}

/// Decides the forward cube axiom of the marked box: at no reached vertex `x`
/// and distinct axes `a, b, c` is `x + e_a + e_c` the only illegal vertex of
/// the cube at `x` on those axes. Fills `scratch` with the reach table. Errors
/// as [`reach_table`], with `scratch` for `out`.
pub fn forward<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    scratch: &mut [bool],
) -> Result<bool, KernelError> {
    reach_table(extent, marks, scratch)?;
    Ok(forward_on(extent, marks, scratch))
}

/// Fills `out` with the table of the count recursion if the forward cube
/// axiom holds, and answers whether it does; under that axiom the table
/// counts the run classes to each vertex. `out` is untouched unless the
/// answer is `Ok(true)` or the count overflows (`Overflow`, as
/// [`euler_table`]: the cells below the refused one are written). Errors as
/// [`forward`] and [`euler_table`]; `Length` if `out.len()` is not the number
/// of cells (checked before anything is written).
pub fn forward_table<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    scratch: &mut [bool],
    out: &mut [i64],
) -> Result<bool, KernelError> {
    let n = admit(extent, marks)?;
    if out.len() != n {
        return Err(KernelError::Length);
    }
    if !forward(extent, marks, scratch)? {
        return Ok(false);
    }
    euler_table(extent, marks, out)?;
    Ok(true)
}
