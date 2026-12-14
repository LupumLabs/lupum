//! A box of positions with a table of legal vertices, the local checks of the
//! count recursion, and the recursion itself.
//!
//! A box with `K` axes has positions `0..=extent[i]` on axis `i`. Vertices
//! are numbered in mixed radix order, axis 0 least significant; this order
//! extends the componentwise order, so every vertex below `t` has a smaller
//! index than `t`. The table `marks` holds one Boolean per vertex (the
//! parameter is not called `table`: Aeneas names the functions `table.*` and
//! a local of that name would shadow them). A subset of axes is a `u32`
//! mask, bit `i` for axis `i`; masks with a bit at `K` or above name no
//! subset. Counts are `i64`.
//!
//! Extraction shape: free functions; `while` loops over an index, one loop
//! per function, a stop flag in the loop condition and a single return after
//! the loop; explicit matches; checked arithmetic, or a local guard that
//! rules overflow out. Every loop counter `i` is incremented only under
//! `i < bound`, so `i + 1` fits. Public functions validate their arguments
//! once (`admit`); the private helpers they call are total and refuse
//! nothing, and return `false` or `None` where an argument is out of range.

/// The largest number of axes. Masks then fit `u32` with room to shift.
pub const MAX_AXES: usize = 16;

/// A refused argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// More than [`MAX_AXES`] axes.
    Axes,
    /// The number of vertices, or an extent plus one, does not fit `usize`.
    Size,
    /// A table or buffer length differs from the number of vertices.
    Length,
    /// A vertex or cell index outside the box where one inside is required.
    Vertex,
    /// A count does not fit `i64`.
    Overflow,
}

/// The number of vertices of the box, the product of `extent[i] + 1`.
pub fn cells<const K: usize>(extent: &[usize; K]) -> Result<usize, KernelError> {
    if K > MAX_AXES {
        return Err(KernelError::Axes);
    }
    let mut count: usize = 1;
    let mut fits = true;
    let mut i = 0;
    while i < K && fits {
        match extent[i].checked_add(1) {
            Some(radix) => match count.checked_mul(radix) {
                Some(next) => count = next,
                None => fits = false,
            },
            None => fits = false,
        }
        i += 1;
    }
    if fits {
        Ok(count)
    } else {
        Err(KernelError::Size)
    }
}

/// Whether every coordinate of `v` is at most its extent.
pub fn inside<const K: usize>(extent: &[usize; K], v: &[usize; K]) -> bool {
    let mut within = true;
    let mut i = 0;
    while i < K && within {
        if v[i] > extent[i] {
            within = false;
        }
        i += 1;
    }
    within
}

/// The mixed radix index of a vertex inside the box, below [`cells`].
pub fn index<const K: usize>(extent: &[usize; K], v: &[usize; K]) -> Result<usize, KernelError> {
    cells(extent)?;
    if !inside(extent, v) {
        return Err(KernelError::Vertex);
    }
    match offset(extent, v) {
        Some(c) => Ok(c),
        // Unreachable: a vertex inside a box whose size fits has an index below that size.
        None => Err(KernelError::Size),
    }
}

/// One mixed radix place: `sum + digit * stride` and `stride * (extent + 1)`,
/// or `None` on overflow.
fn place(sum: usize, stride: usize, digit: usize, extent: usize) -> Option<(usize, usize)> {
    if let Some(weight) = digit.checked_mul(stride)
        && let Some(next) = sum.checked_add(weight)
        && let Some(radix) = extent.checked_add(1)
        && let Some(wider) = stride.checked_mul(radix)
    {
        Some((next, wider))
    } else {
        None
    }
}

/// The mixed radix index of `v`, or `None` if a partial sum or stride overflows.
fn offset<const K: usize>(extent: &[usize; K], v: &[usize; K]) -> Option<usize> {
    let mut sum: usize = 0;
    let mut stride: usize = 1;
    let mut fits = true;
    let mut i = 0;
    while i < K && fits {
        match place(sum, stride, v[i], extent[i]) {
            Some((next, wider)) => {
                sum = next;
                stride = wider;
            }
            None => fits = false,
        }
        i += 1;
    }
    if fits { Some(sum) } else { None }
}

/// The vertex of cell index `c`: the inverse of [`index`] for `c` below [`cells`].
pub fn decode<const K: usize>(extent: &[usize; K], c: usize) -> Result<[usize; K], KernelError> {
    let n = cells(extent)?;
    if c >= n {
        return Err(KernelError::Vertex);
    }
    Ok(digits(extent, c))
}

/// The mixed radix digits of `c`, axis 0 first.
fn digits<const K: usize>(extent: &[usize; K], c: usize) -> [usize; K] {
    let mut v = [0usize; K];
    let mut rest = c;
    let mut i = 0;
    while i < K {
        match extent[i].checked_add(1) {
            // The radix is at least one, so the remainder and quotient are defined.
            Some(radix) => {
                v[i] = rest % radix;
                rest /= radix;
            }
            // An axis of 2^64 positions holds the whole remaining quotient.
            None => {
                v[i] = rest;
                rest = 0;
            }
        }
        i += 1;
    }
    v
}

/// The number of vertices, if the box is admitted and `marks` has one entry per vertex.
fn admit<const K: usize>(extent: &[usize; K], marks: &[bool]) -> Result<usize, KernelError> {
    let n = cells(extent)?;
    if marks.len() == n {
        Ok(n)
    } else {
        Err(KernelError::Length)
    }
}

/// Whether `v` is a legal vertex: inside the box and marked in `marks`.
pub fn legal<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    v: &[usize; K],
) -> Result<bool, KernelError> {
    admit(extent, marks)?;
    Ok(legal_at(extent, marks, v))
}

/// [`legal`] without validation; false wherever an index is out of range.
fn legal_at<const K: usize>(extent: &[usize; K], marks: &[bool], v: &[usize; K]) -> bool {
    if inside(extent, v) {
        match offset(extent, v) {
            Some(c) => c < marks.len() && marks[c],
            None => false,
        }
    } else {
        false
    }
}

/// Whether `mask` names only axes below `K`.
fn fits<const K: usize>(mask: u32) -> bool {
    // K < 32 keeps the shift amount in range.
    if K < 32 { mask >> K == 0 } else { true }
}

/// Whether axis `i` is in `mask`.
fn has(mask: u32, i: usize) -> bool {
    // i < 32 keeps the shift amount in range.
    i < 32 && (mask >> i) & 1 == 1
}

/// The mask of axis `i` alone, or the empty mask if `i` has no bit.
fn bit(i: usize) -> u32 {
    // i < 32 keeps the shift amount in range.
    if i < 32 { 1 << i } else { 0 }
}

/// The number of masks of `K` axes, `2^K`, or 0 above [`MAX_AXES`].
fn span<const K: usize>() -> u32 {
    // K <= MAX_AXES < 32 keeps the shift amount in range.
    if K <= MAX_AXES { 1 << K } else { 0 }
}

/// `t - 1(mask)`, or `None` if the mask names an axis at or above `K` or an
/// axis where `t` is zero.
fn lower<const K: usize>(t: &[usize; K], mask: u32) -> Option<[usize; K]> {
    let mut d = *t;
    let mut ok = fits::<K>(mask);
    let mut i = 0;
    while i < K && ok {
        if has(mask, i) {
            if t[i] == 0 {
                ok = false;
            } else {
                // t[i] is not zero, so the subtraction does not underflow.
                d[i] = t[i] - 1;
            }
        }
        i += 1;
    }
    if ok { Some(d) } else { None }
}

/// `x + 1(mask)`, or `None` if the mask names an axis at or above `K` or a
/// coordinate overflows.
fn raise<const K: usize>(x: &[usize; K], mask: u32) -> Option<[usize; K]> {
    let mut u = *x;
    let mut ok = fits::<K>(mask);
    let mut i = 0;
    while i < K && ok {
        if has(mask, i) {
            match x[i].checked_add(1) {
                Some(next) => u[i] = next,
                None => ok = false,
            }
        }
        i += 1;
    }
    if ok { Some(u) } else { None }
}

/// Whether `t - 1(mask)` is a legal vertex; false if some `t[i]` is zero
/// with `i` in the mask, or if the mask has a bit at `K` or above.
pub fn below<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    t: &[usize; K],
    mask: u32,
) -> Result<bool, KernelError> {
    admit(extent, marks)?;
    Ok(below_at(extent, marks, t, mask))
}

/// [`below`] without validation.
fn below_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    t: &[usize; K],
    mask: u32,
) -> bool {
    match lower(t, mask) {
        Some(d) => legal_at(extent, marks, &d),
        None => false,
    }
}

/// Whether `x + 1(mask)` is a legal vertex; false outside the box or if the
/// mask has a bit at `K` or above.
pub fn above<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    mask: u32,
) -> Result<bool, KernelError> {
    admit(extent, marks)?;
    Ok(above_at(extent, marks, x, mask))
}

/// [`above`] without validation.
fn above_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    mask: u32,
) -> bool {
    match raise(x, mask) {
        Some(u) => legal_at(extent, marks, &u),
        None => false,
    }
}

/// Whether the cube below `t` in the directions `a` is legal: `t - 1(b)` is
/// legal for every submask `b` of `a` (`Cube S t A` of the Lean definitions).
pub fn cube_below<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    t: &[usize; K],
    a: u32,
) -> Result<bool, KernelError> {
    admit(extent, marks)?;
    Ok(cube_at(extent, marks, t, a))
}

/// [`cube_below`] without validation; scans every mask below `2^K`.
fn cube_at<const K: usize>(extent: &[usize; K], marks: &[bool], t: &[usize; K], a: u32) -> bool {
    let top = span::<K>();
    let mut full = fits::<K>(a);
    let mut b: u32 = 0;
    while b < top && full {
        if b & a == b && !below_at(extent, marks, t, b) {
            full = false;
        }
        b += 1;
    }
    full
}

/// The number of set bits of `a`.
pub fn card(a: u32) -> u32 {
    let mut m = a;
    let mut c: u32 = 0;
    // Each round clears one set bit, so at most 32 rounds; the guard c < 32
    // keeps c + 1 in range and m != 0 keeps m - 1 in range.
    while m != 0 && c < 32 {
        m &= m - 1;
        c += 1;
    }
    c
}

/// Whether `a` has an odd number of set bits.
pub fn odd(a: u32) -> bool {
    card(a) & 1 == 1
}

/// Whether every coordinate of `t` is zero.
fn origin<const K: usize>(t: &[usize; K]) -> bool {
    let mut zero = true;
    let mut i = 0;
    while i < K && zero {
        if t[i] != 0 {
            zero = false;
        }
        i += 1;
    }
    zero
}

/// The count of the class table at `t - 1(a)`, read from `out`; `None` if
/// that vertex has no index in `out`.
fn term<const K: usize>(extent: &[usize; K], out: &[i64], t: &[usize; K], a: u32) -> Option<i64> {
    match lower(t, a) {
        Some(d) => match offset(extent, &d) {
            Some(c) => {
                if c < out.len() {
                    Some(out[c])
                } else {
                    None
                }
            }
            None => None,
        },
        None => None,
    }
}

/// `sum + value` if `plus`, else `sum - value`, or `None` on overflow.
fn accumulate(sum: i128, value: i64, plus: bool) -> Option<i128> {
    if plus {
        sum.checked_add(value as i128)
    } else {
        sum.checked_sub(value as i128)
    }
}

/// `sum` as an `i64`, refused if it does not fit.
fn narrow(sum: i128) -> Result<i64, KernelError> {
    if sum < i64::MIN as i128 || sum > i64::MAX as i128 {
        Err(KernelError::Overflow)
    } else {
        Ok(sum as i64)
    }
}

/// The alternating sum over the nonempty legal cubes below `t`, of `+out` at
/// odd cubes and `-out` at even ones. The accumulator is `i128`: at most
/// `2^16` terms of magnitude at most `2^63` stay far inside it, so only the
/// final narrowing to `i64` can refuse. A cube whose bottom has no index in
/// `out` (unreachable after validation) is refused as `Vertex`.
fn euler_sum<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &[i64],
    t: &[usize; K],
) -> Result<i64, KernelError> {
    let top = span::<K>();
    let mut sum: i128 = 0;
    let mut fault = KernelError::Overflow;
    let mut stop = false;
    let mut a: u32 = 1;
    while a < top && !stop {
        if cube_at(extent, marks, t, a) {
            match term(extent, out, t, a) {
                Some(value) => match accumulate(sum, value, odd(a)) {
                    Some(next) => sum = next,
                    None => {
                        fault = KernelError::Overflow;
                        stop = true;
                    }
                },
                None => {
                    fault = KernelError::Vertex;
                    stop = true;
                }
            }
        }
        a += 1;
    }
    if stop { Err(fault) } else { narrow(sum) }
}

/// [`euler_at`] without validation.
fn euler_value<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &[i64],
    t: &[usize; K],
) -> Result<i64, KernelError> {
    if origin(t) {
        if legal_at(extent, marks, t) {
            Ok(1)
        } else {
            Ok(0)
        }
    } else {
        euler_sum(extent, marks, out, t)
    }
}

/// The count recursion at `t`, reading the counts below `t` from `out`: at
/// the origin 1 if legal, else 0; elsewhere the sum over the nonempty legal
/// cubes `a` below `t` of `out[index(t - 1(a))]`, added if `a` is odd and
/// subtracted if even. Refuses `Overflow` if the sum does not fit `i64`.
pub fn euler_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &[i64],
    t: &[usize; K],
) -> Result<i64, KernelError> {
    let n = admit(extent, marks)?;
    if out.len() != n {
        return Err(KernelError::Length);
    }
    euler_value(extent, marks, out, t)
}

/// Fill `out` with the count recursion, by increasing cell index: when cell
/// `c` is written, every cell it reads is below `c` and already final. On a
/// refusal after validation (`Overflow`), the cells below the refused one are
/// written and the rest are untouched.
pub fn euler_table<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &mut [i64],
) -> Result<(), KernelError> {
    let n = admit(extent, marks)?;
    if out.len() != n {
        return Err(KernelError::Length);
    }
    let mut fault = KernelError::Overflow;
    let mut stop = false;
    let mut c = 0;
    while c < n && !stop {
        let t = digits(extent, c);
        match euler_value(extent, marks, out, &t) {
            Ok(value) => {
                if c < out.len() {
                    out[c] = value;
                }
            }
            Err(e) => {
                fault = e;
                stop = true;
            }
        }
        c += 1;
    }
    if stop { Err(fault) } else { Ok(()) }
}

/// Whether, for every axis `i` in `a`, `x + 1(a without i)` is legal: for `a`
/// of three axes, the three squares of the cube at `x` are legal.
fn squares_at<const K: usize>(extent: &[usize; K], marks: &[bool], x: &[usize; K], a: u32) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < K && all {
        if has(a, i) && !above_at(extent, marks, x, a ^ bit(i)) {
            all = false;
        }
        i += 1;
    }
    all
}

/// The top-filling axiom at `x`: every mask of three axes whose three squares
/// are legal at `x` has `x + 1(a)` legal.
fn filling_at<const K: usize>(extent: &[usize; K], marks: &[bool], x: &[usize; K]) -> bool {
    let top = span::<K>();
    let mut holds = true;
    let mut a: u32 = 0;
    while a < top && holds {
        if card(a) == 3 && squares_at(extent, marks, x, a) && !above_at(extent, marks, x, a) {
            holds = false;
        }
        a += 1;
    }
    holds
}

/// The top-filling axiom (`CubeAxiom`): at every vertex `x` of the box, three
/// legal squares on axes `i, j, k` close to a legal cube. Vertices outside the
/// box have no legal vertex above them, so they hold vacuously.
pub fn top_filling<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
) -> Result<bool, KernelError> {
    let n = admit(extent, marks)?;
    let mut holds = true;
    let mut c = 0;
    while c < n && holds {
        let x = digits(extent, c);
        if !filling_at(extent, marks, &x) {
            holds = false;
        }
        c += 1;
    }
    Ok(holds)
}

/// Row `i` of the pair graph at `x`.
fn row_at<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
    i: usize,
) -> [bool; K] {
    let mut row = [false; K];
    let mut j = 0;
    while j < K {
        row[j] = i != j
            && above_at(extent, marks, x, bit(i))
            && above_at(extent, marks, x, bit(j))
            && above_at(extent, marks, x, bit(i) | bit(j));
        j += 1;
    }
    row
}

/// [`pair_graph`] without validation.
fn graph_at<const K: usize>(extent: &[usize; K], marks: &[bool], x: &[usize; K]) -> [[bool; K]; K] {
    let mut adj = [[false; K]; K];
    let mut i = 0;
    while i < K {
        adj[i] = row_at(extent, marks, x, i);
        i += 1;
    }
    adj
}

/// The pair graph at `x` (`PairAdj` of the shifted system): `adj[i][j]` iff
/// `i != j` and `x + 1({i})`, `x + 1({j})`, `x + 1({i, j})` are legal.
pub fn pair_graph<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
) -> Result<[[bool; K]; K], KernelError> {
    admit(extent, marks)?;
    Ok(graph_at(extent, marks, x))
}

/// Whether `a` is adjacent to every remaining neighbour `b` of `v` other than `a`.
fn covers<const K: usize>(adj: &[[bool; K]; K], removed: &[bool; K], v: usize, a: usize) -> bool {
    let mut all = v < K && a < K;
    let mut b = 0;
    while b < K && all {
        if b != v && b != a && !removed[b] && adj[v][b] && !adj[a][b] {
            all = false;
        }
        b += 1;
    }
    all
}

/// Whether the remaining neighbours of `v` are pairwise adjacent.
fn simplicial<const K: usize>(adj: &[[bool; K]; K], removed: &[bool; K], v: usize) -> bool {
    let mut all = v < K;
    let mut a = 0;
    while a < K && all {
        if a != v && !removed[a] && adj[v][a] && !covers(adj, removed, v, a) {
            all = false;
        }
        a += 1;
    }
    all
}

/// The least remaining vertex whose remaining neighbours are pairwise adjacent.
fn pick<const K: usize>(adj: &[[bool; K]; K], removed: &[bool; K]) -> Option<usize> {
    let mut found = None;
    let mut stop = false;
    let mut v = 0;
    while v < K && !stop {
        if !removed[v] && simplicial(adj, removed, v) {
            found = Some(v);
            stop = true;
        }
        v += 1;
    }
    found
}

/// Greedy simplicial elimination on the vertices `0..K`: `K` rounds, each
/// removing a remaining vertex whose remaining neighbours are pairwise
/// adjacent; false as soon as none exists. Reads `adj[v][b]` as the edge
/// `vb` and ignores the diagonal. True iff the graph is chordal; on true, the
/// removal order is a perfect elimination order.
pub fn eliminate<const K: usize>(adj: &[[bool; K]; K]) -> bool {
    let mut removed = [false; K];
    let mut ok = true;
    let mut round = 0;
    while round < K && ok {
        match pick(adj, &removed) {
            Some(v) => {
                if v < K {
                    removed[v] = true;
                }
            }
            None => ok = false,
        }
        round += 1;
    }
    ok
}

/// Whether every legal vertex of the box has a chordal pair graph (`Chordal`).
pub fn chordal<const K: usize>(extent: &[usize; K], marks: &[bool]) -> Result<bool, KernelError> {
    let n = admit(extent, marks)?;
    let mut holds = true;
    let mut c = 0;
    while c < n && holds {
        let x = digits(extent, c);
        if legal_at(extent, marks, &x) && !eliminate(&graph_at(extent, marks, &x)) {
            holds = false;
        }
        c += 1;
    }
    Ok(holds)
}

/// Whether some `d` is adjacent to `a`, `b` and `c`.
fn joined<const K: usize>(adj: &[[bool; K]; K], a: usize, b: usize, c: usize) -> bool {
    let mut found = false;
    let mut d = 0;
    while d < K && !found {
        if a < K && b < K && c < K && adj[a][d] && adj[b][d] && adj[c][d] {
            found = true;
        }
        d += 1;
    }
    found
}

/// Whether some common neighbour `c` of `a` and `b` has a common neighbour
/// `d` of `a`, `b` and `c`.
fn common_edge<const K: usize>(adj: &[[bool; K]; K], a: usize, b: usize) -> bool {
    let mut found = false;
    let mut c = 0;
    while c < K && !found {
        if a < K && b < K && adj[a][c] && adj[b][c] && joined(adj, a, b, c) {
            found = true;
        }
        c += 1;
    }
    found
}

/// Whether no non-neighbour `b` of `a` closes a diamond with `a`.
fn diamond_free_from<const K: usize>(adj: &[[bool; K]; K], a: usize) -> bool {
    let mut holds = a < K;
    let mut b = 0;
    while b < K && holds {
        if b != a && !adj[a][b] && common_edge(adj, a, b) {
            holds = false;
        }
        b += 1;
    }
    holds
}

/// `DiamondFreeAt` on a graph: for all `a != b` and edges `ac, ad, bc, bd,
/// cd`, also `ab`. On a pair graph the edges force `a, b, c, d` distinct.
fn diamond_free_graph<const K: usize>(adj: &[[bool; K]; K]) -> bool {
    let mut holds = true;
    let mut a = 0;
    while a < K && holds {
        if !diamond_free_from(adj, a) {
            holds = false;
        }
        a += 1;
    }
    holds
}

/// Whether every legal vertex of the box has a diamond-free pair graph
/// (`DiamondFree`): two first steps with two adjacent common neighbours are
/// adjacent.
pub fn diamond_free<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
) -> Result<bool, KernelError> {
    let n = admit(extent, marks)?;
    let mut holds = true;
    let mut c = 0;
    while c < n && holds {
        let x = digits(extent, c);
        if legal_at(extent, marks, &x) && !diamond_free_graph(&graph_at(extent, marks, &x)) {
            holds = false;
        }
        c += 1;
    }
    Ok(holds)
}

/// If the top-filling axiom and chordality both hold, fill `out` with the
/// count recursion and return true; otherwise return false with `out`
/// untouched. On true, `out[index(t)]` is meant to be the number of run
/// classes to `t` (the theorem to come).
pub fn certified_table<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    out: &mut [i64],
) -> Result<bool, KernelError> {
    let n = admit(extent, marks)?;
    if out.len() != n {
        return Err(KernelError::Length);
    }
    if !top_filling(extent, marks)? {
        return Ok(false);
    }
    if !chordal(extent, marks)? {
        return Ok(false);
    }
    euler_table(extent, marks, out)?;
    Ok(true)
}

// Reachability and deadlock: a child module, so that it reaches the private
// helpers above, declared last, so that no line above moves. Charon orders
// items by file path, component-wise, before its dependency sort: the file
// `table_reach.rs` sorts after `table.rs` (`src/reach.rs` and the default
// `src/table/reach.rs` sort before), so the generated Lean only grows at the end.
pub mod reach;

// The forward cube axiom and the count table it certifies: declared after
// `reach`, in a file that sorts after `table_reach.rs`, for the same reason.
pub mod tally;
