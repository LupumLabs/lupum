//! Brute-force references, written from the Lean definitions and independent
//! of the kernel: indexing, legality, runs and their flip classes, the count
//! recursion, the top-filling axiom, pair graphs, chordality and diamonds;
//! reachability by breadth-first search, stuck vertices, and run replay.

#![allow(dead_code)]

use std::collections::{HashMap, HashSet, VecDeque};

/// The number of vertices of the box.
pub fn size<const K: usize>(extent: &[usize; K]) -> usize {
    extent.iter().map(|e| e + 1).product()
}

/// The mixed radix index of `v`, axis 0 least significant, if inside the box.
pub fn idx<const K: usize>(extent: &[usize; K], v: &[usize; K]) -> Option<usize> {
    let mut c = 0;
    let mut stride = 1;
    for i in 0..K {
        if v[i] > extent[i] {
            return None;
        }
        c += v[i] * stride;
        stride *= extent[i] + 1;
    }
    Some(c)
}

/// The vertex of cell `c`.
pub fn vertex<const K: usize>(extent: &[usize; K], mut c: usize) -> [usize; K] {
    let mut v = [0; K];
    for i in 0..K {
        v[i] = c % (extent[i] + 1);
        c /= extent[i] + 1;
    }
    v
}

/// Inside the box and marked.
pub fn is_legal<const K: usize>(extent: &[usize; K], marks: &[bool], v: &[usize; K]) -> bool {
    idx(extent, v).is_some_and(|c| marks[c])
}

/// The axes of a mask below `K`.
pub fn axes<const K: usize>(mask: u32) -> Vec<usize> {
    (0..K).filter(|&i| (mask >> i) & 1 == 1).collect()
}

/// `x + 1(mask)` (no overflow at test sizes).
pub fn up<const K: usize>(x: &[usize; K], mask: u32) -> [usize; K] {
    let mut u = *x;
    for i in axes::<K>(mask) {
        u[i] += 1;
    }
    u
}

/// `t - 1(mask)`, if every coordinate in the mask is positive.
pub fn down<const K: usize>(t: &[usize; K], mask: u32) -> Option<[usize; K]> {
    let mut d = *t;
    for i in axes::<K>(mask) {
        if d[i] == 0 {
            return None;
        }
        d[i] -= 1;
    }
    Some(d)
}

/// `Cube S t A`: positive on `A`, and `t - 1(B)` legal for every `B` in `A`.
pub fn cube<const K: usize>(extent: &[usize; K], marks: &[bool], t: &[usize; K], a: u32) -> bool {
    (0..(1u32 << K))
        .filter(|b| b & !a == 0)
        .all(|b| down(t, b).is_some_and(|d| is_legal(extent, marks, &d)))
}

/// The count recursion (`IsEulerTable`), cell by cell in mixed radix order.
pub fn euler<const K: usize>(extent: &[usize; K], marks: &[bool]) -> Vec<i128> {
    let n = size(extent);
    let mut f = vec![0i128; n];
    for c in 0..n {
        let t = vertex(extent, c);
        if t.iter().all(|&x| x == 0) {
            f[c] = i128::from(is_legal(extent, marks, &t));
            continue;
        }
        let mut s = 0;
        for a in 1..(1u32 << K) {
            if cube(extent, marks, &t, a) {
                let d = down(&t, a).expect("a cube has a bottom");
                let value = f[idx(extent, &d).expect("a legal bottom is inside")];
                if axes::<K>(a).len() % 2 == 1 {
                    s += value;
                } else {
                    s -= value;
                }
            }
        }
        f[c] = s;
    }
    f
}

/// Runs to `t` (words whose prefix vectors are legal) and their flip classes.
pub struct Classes {
    /// The number of runs.
    pub runs: usize,
    /// The number of classes.
    pub classes: usize,
}

fn walk<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    t: &[usize; K],
    pos: &mut [usize; K],
    word: &mut Vec<u8>,
    words: &mut Vec<Vec<u8>>,
) {
    if pos == t {
        words.push(word.clone());
        return;
    }
    for i in 0..K {
        if pos[i] < t[i] {
            pos[i] += 1;
            if is_legal(extent, marks, pos) {
                word.push(i as u8);
                walk(extent, marks, t, pos, word, words);
                word.pop();
            }
            pos[i] -= 1;
        }
    }
}

fn find(parent: &mut [usize], mut n: usize) -> usize {
    while parent[n] != n {
        parent[n] = parent[parent[n]];
        n = parent[n];
    }
    n
}

/// Enumerate every run to `t`; join two runs that differ by exchanging
/// adjacent letters of different axes; count the classes by union-find.
pub fn classes<const K: usize>(extent: &[usize; K], marks: &[bool], t: &[usize; K]) -> Classes {
    let mut words = Vec::new();
    if is_legal(extent, marks, &[0; K]) {
        let mut pos = [0; K];
        let mut word = Vec::new();
        walk(extent, marks, t, &mut pos, &mut word, &mut words);
    }
    let ids: HashMap<&[u8], usize> = words
        .iter()
        .enumerate()
        .map(|(n, w)| (w.as_slice(), n))
        .collect();
    let mut parent: Vec<usize> = (0..words.len()).collect();
    for (n, w) in words.iter().enumerate() {
        let mut s = w.clone();
        for j in 1..w.len() {
            if w[j - 1] != w[j] {
                s.swap(j - 1, j);
                if let Some(&m) = ids.get(s.as_slice()) {
                    let (p, q) = (find(&mut parent, n), find(&mut parent, m));
                    parent[p] = q;
                }
                s.swap(j - 1, j);
            }
        }
    }
    let classes = (0..words.len())
        .filter(|&n| find(&mut parent, n) == n)
        .count();
    Classes {
        runs: words.len(),
        classes,
    }
}

/// `CubeAxiom` on the box: three legal squares at `x` close to a legal cube.
pub fn cube_axiom<const K: usize>(extent: &[usize; K], marks: &[bool]) -> bool {
    let l = |v: &[usize; K]| is_legal(extent, marks, v);
    (0..size(extent)).all(|c| {
        let x = vertex(extent, c);
        (0..K).all(|i| {
            (i + 1..K).all(|j| {
                (j + 1..K).all(|k| {
                    let (bi, bj, bk) = (1u32 << i, 1u32 << j, 1u32 << k);
                    !(l(&up(&x, bi | bj)) && l(&up(&x, bi | bk)) && l(&up(&x, bj | bk)))
                        || l(&up(&x, bi | bj | bk))
                })
            })
        })
    })
}

/// `PairAdj` of the system shifted to `x`.
pub fn pair_adj<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    x: &[usize; K],
) -> Vec<Vec<bool>> {
    let l = |v: &[usize; K]| is_legal(extent, marks, v);
    (0..K)
        .map(|i| {
            (0..K)
                .map(|j| {
                    i != j
                        && l(&up(x, 1 << i))
                        && l(&up(x, 1 << j))
                        && l(&up(x, (1 << i) | (1 << j)))
                })
                .collect()
        })
        .collect()
}

fn connected(adj: &[Vec<bool>], vs: &[usize]) -> bool {
    let mut seen = vec![vs[0]];
    let mut frontier = vec![vs[0]];
    while let Some(v) = frontier.pop() {
        for &w in vs {
            if adj[v][w] && !seen.contains(&w) {
                seen.push(w);
                frontier.push(w);
            }
        }
    }
    seen.len() == vs.len()
}

/// Chordal: no induced cycle of length at least four, i.e. no vertex set of
/// size at least four whose induced graph is connected and 2-regular.
pub fn chordal_graph(adj: &[Vec<bool>]) -> bool {
    let k = adj.len();
    (0..(1u32 << k)).all(|s| {
        let vs: Vec<usize> = (0..k).filter(|&i| (s >> i) & 1 == 1).collect();
        if vs.len() < 4 {
            return true;
        }
        let regular = vs
            .iter()
            .all(|&v| vs.iter().filter(|&&w| w != v && adj[v][w]).count() == 2);
        !(regular && connected(adj, &vs))
    })
}

/// `Chordal` on the box: every legal vertex has a chordal pair graph.
pub fn chordal<const K: usize>(extent: &[usize; K], marks: &[bool]) -> bool {
    (0..size(extent)).all(|c| {
        let x = vertex(extent, c);
        !is_legal(extent, marks, &x) || chordal_graph(&pair_adj(extent, marks, &x))
    })
}

/// `DiamondFreeAt` on a graph, quantifying over all distinct `a, b, c, d`.
pub fn diamond_free_graph(adj: &[Vec<bool>]) -> bool {
    let k = adj.len();
    for a in 0..k {
        for b in 0..k {
            for c in 0..k {
                for d in 0..k {
                    let distinct = a != b && a != c && a != d && b != c && b != d && c != d;
                    if distinct
                        && adj[a][c]
                        && adj[a][d]
                        && adj[b][c]
                        && adj[b][d]
                        && adj[c][d]
                        && !adj[a][b]
                    {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// `DiamondFree` on the box.
pub fn diamond_free<const K: usize>(extent: &[usize; K], marks: &[bool]) -> bool {
    (0..size(extent)).all(|c| {
        let x = vertex(extent, c);
        !is_legal(extent, marks, &x) || diamond_free_graph(&pair_adj(extent, marks, &x))
    })
}

/// The table of the box with the listed vertices illegal.
pub fn box_without<const K: usize>(extent: &[usize; K], illegal: &[[usize; K]]) -> Vec<bool> {
    (0..size(extent))
        .map(|c| !illegal.contains(&vertex(extent, c)))
        .collect()
}

/// The vertices that runs from the origin reach: breadth-first search along
/// unit steps to legal vertices, from the origin if it is legal.
pub fn reachable<const K: usize>(extent: &[usize; K], marks: &[bool]) -> HashSet<[usize; K]> {
    let mut seen = HashSet::new();
    let start = [0; K];
    if !is_legal(extent, marks, &start) {
        return seen;
    }
    seen.insert(start);
    let mut queue = VecDeque::from([start]);
    while let Some(v) = queue.pop_front() {
        for i in 0..K {
            let mut w = v;
            w[i] += 1;
            if is_legal(extent, marks, &w) && seen.insert(w) {
                queue.push_back(w);
            }
        }
    }
    seen
}

/// No unit step from `v` lands on a legal vertex.
pub fn stuck<const K: usize>(extent: &[usize; K], marks: &[bool], v: &[usize; K]) -> bool {
    (0..K).all(|i| !is_legal(extent, marks, &up(v, 1 << i)))
}

/// The end of `run` replayed from the origin, if every letter is an axis and
/// every vertex on the way, the origin included, is legal.
pub fn replay<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    run: &[u8],
) -> Option<[usize; K]> {
    let mut v = [0; K];
    if !is_legal(extent, marks, &v) {
        return None;
    }
    for &letter in run {
        let i = usize::from(letter);
        if i >= K {
            return None;
        }
        v[i] += 1;
        if !is_legal(extent, marks, &v) {
            return None;
        }
    }
    Some(v)
}

/// The run of the backward walk that `witness` specifies: from `v` until the
/// origin, require `v` legal and step back along the least axis whose
/// predecessor `guide` marks; then require the origin legal.
pub fn walk_back<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    guide: &[bool],
    v: &[usize; K],
) -> Option<Vec<u8>> {
    let mut v = *v;
    let mut word = Vec::new();
    while v.iter().any(|&x| x > 0) {
        if !is_legal(extent, marks, &v) {
            return None;
        }
        let i =
            (0..K).find(|&i| down(&v, 1 << i).is_some_and(|d| guide[idx(extent, &d).unwrap()]))?;
        v[i] -= 1;
        word.push(u8::try_from(i).unwrap());
    }
    if !is_legal(extent, marks, &v) {
        return None;
    }
    word.reverse();
    Some(word)
}
