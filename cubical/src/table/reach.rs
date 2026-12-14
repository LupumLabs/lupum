//! Reachability, dead vertices and deadlocks of a marked box.
//!
//! A unit step on axis `i` moves `v` to `v + e_i`. A run to `v` is a sequence
//! of unit steps from the origin along which every vertex, the origin and `v`
//! included, is legal. A predecessor `v - e_i` has a smaller index than `v`,
//! so one pass in index order decides reachability. A run is written as its
//! axes, one `u8` per step; `K <= MAX_AXES` keeps an axis below 16.
//!
//! A child of the table module, so that it uses the private helpers there
//! unchanged; same extraction shape as that module.

use super::{KernelError, above_at, admit, bit, digits, inside, legal_at, lower, offset, origin};

/// Whether `t[i] > 0` and the cell of `t - e_i` is true in `seen`; false if
/// that cell is not an index of `seen`. For `i < K <= MAX_AXES`.
fn earlier<const K: usize>(extent: &[usize; K], seen: &[bool], t: &[usize; K], i: usize) -> bool {
    match lower(t, bit(i)) {
        Some(d) => match offset(extent, &d) {
            Some(c) => c < seen.len() && seen[c],
            None => false,
        },
        None => false,
    }
}

/// The least axis `i` with [`earlier`] at `t`, if any.
fn back<const K: usize>(extent: &[usize; K], seen: &[bool], t: &[usize; K]) -> Option<usize> {
    let mut found = None;
    let mut stop = false;
    let mut i = 0;
    while i < K && !stop {
        if earlier(extent, seen, t, i) {
            found = Some(i);
            stop = true;
        }
        i += 1;
    }
    found
}

/// Whether `v` is legal and is the origin or has a predecessor true in `seen`.
fn reached_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    seen: &[bool],
    v: &[usize; K],
) -> bool {
    legal_at(extent, marks, v) && (origin(v) || back(extent, seen, v).is_some())
}

/// Fills `out` so that `out[c]` holds iff some run of legal unit steps from the
/// origin ends at the vertex of index `c`; by increasing index, so cell `c`
/// reads only cells below it, already final. Errors as [`legal`](super::legal);
/// `Length` if `out.len()` is not the number of cells. `out` is untouched on
/// error.
pub fn reach_table<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &mut [bool],
) -> Result<(), KernelError> {
    let n = admit(extent, marks)?;
    if out.len() != n {
        return Err(KernelError::Length);
    }
    let mut c = 0;
    while c < n {
        let v = digits(extent, c);
        let r = reached_at(extent, marks, out, &v);
        if c < out.len() {
            out[c] = r;
        }
        c += 1;
    }
    Ok(())
}

/// [`dead`] without validation.
fn dead_at<const K: usize>(extent: &[usize; K], marks: &[bool], v: &[usize; K]) -> bool {
    let mut stuck = true;
    let mut i = 0;
    while i < K && stuck {
        if above_at(extent, marks, v, bit(i)) {
            stuck = false;
        }
        i += 1;
    }
    stuck
}

/// No axis can step from `v`: each successor is outside the box or unmarked.
/// Says nothing of `v` itself. Errors as [`legal`](super::legal); `Vertex` if
/// `v` is outside the box.
pub fn dead<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    v: &[usize; K],
) -> Result<bool, KernelError> {
    admit(extent, marks)?;
    if inside(extent, v) {
        Ok(dead_at(extent, marks, v))
    } else {
        Err(KernelError::Vertex)
    }
}

/// The least cell `c` with `seen[c]`, `c + 1 < seen.len()` and the vertex of
/// `c` dead, if any.
fn first_dead<const K: usize>(extent: &[usize; K], marks: &[bool], seen: &[bool]) -> Option<usize> {
    let mut found = None;
    let mut stop = false;
    let mut c = 0;
    while c < seen.len() && !stop {
        if seen[c] && c + 1 < seen.len() && dead_at(extent, marks, &digits(extent, c)) {
            found = Some(c);
            stop = true;
        }
        c += 1;
    }
    found
}

/// The least index of a reached dead vertex other than the top vertex
/// `extent` (the last index), if any. `None` means every maximal run ends at
/// the top. Fills `scratch` with the reach table. Errors as [`reach_table`],
/// with `scratch` for `out`.
pub fn deadlock<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    scratch: &mut [bool],
) -> Result<Option<usize>, KernelError> {
    reach_table(extent, marks, scratch)?;
    Ok(first_dead(extent, marks, scratch))
}

/// The sum of the coordinates of `v`, or `None` on overflow.
fn height<const K: usize>(v: &[usize; K]) -> Option<usize> {
    let mut sum: usize = 0;
    let mut fits = true;
    let mut i = 0;
    while i < K && fits {
        match sum.checked_add(v[i]) {
            Some(next) => sum = next,
            None => fits = false,
        }
        i += 1;
    }
    if fits { Some(sum) } else { None }
}

/// One step back from `v`: the axis `i` of [`back`] on `guide` and the vertex
/// `v - e_i`; `None` if `v` is not legal or no such axis exists.
fn hop<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    guide: &[bool],
    v: &[usize; K],
) -> Option<(usize, [usize; K])> {
    if legal_at(extent, marks, v)
        && let Some(i) = back(extent, guide, v)
        && let Some(d) = lower(v, bit(i))
    {
        Some((i, d))
    } else {
        None
    }
}

/// From `start`, whose coordinates sum to `total`, takes `total` steps of
/// [`hop`], writing the axis of the `j`-th step at `run[total - j]`.
/// `Some(total)` iff every step succeeds and the end, the origin, is legal.
/// Invariant: while `alive`, `k` is the sum of the coordinates of `v`; every
/// round decrements `k`, so `k` is the measure.
fn trace<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    guide: &[bool],
    start: &[usize; K],
    total: usize,
    run: &mut [u8],
) -> Option<usize> {
    let mut v = *start;
    let mut alive = true;
    let mut k = total;
    while k > 0 && alive {
        k -= 1;
        match hop(extent, marks, guide, &v) {
            Some((i, d)) => {
                if k < run.len() {
                    // i < K <= MAX_AXES = 16, so the cast keeps the axis.
                    run[k] = i as u8;
                }
                v = d;
            }
            None => alive = false,
        }
    }
    if alive && legal_at(extent, marks, &v) {
        Some(total)
    } else {
        None
    }
}

/// Writes a run to the vertex of index `c` into `run[..n]` (one axis per step,
/// in order) and returns `Some(n)`, `n` the sum of the coordinates of `c`,
/// walking back from `c` along predecessors that `guide` marks, least axis
/// first, and checking every vertex on the way against `marks`. `guide` is not
/// trusted: any guide gives `None` or a genuine run. With the table of
/// [`reach_table`] as guide the answer is `Some` iff `c` is reached. On `None`
/// a suffix of `run[..n]` may be written. Errors, in this order: as
/// [`legal`](super::legal); `Length` if `guide.len()` is not the number of
/// cells; `Vertex` if `c` is not an index of the box; `Overflow` if `n` does
/// not fit `usize` (unreachable: `n` is below the number of cells); `Length`
/// if `run.len() < n`. `run` is untouched on error.
pub fn witness<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    guide: &[bool],
    c: usize,
    run: &mut [u8],
) -> Result<Option<usize>, KernelError> {
    let n = admit(extent, marks)?;
    if guide.len() != n {
        return Err(KernelError::Length);
    }
    if c >= n {
        return Err(KernelError::Vertex);
    }
    let v = digits(extent, c);
    match height(&v) {
        Some(total) => {
            if run.len() < total {
                Err(KernelError::Length)
            } else {
                Ok(trace(extent, marks, guide, &v, total, run))
            }
        }
        None => Err(KernelError::Overflow),
    }
}
