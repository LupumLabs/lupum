//! The forward cube axiom and the count table it certifies, against brute
//! force: reached vertices by breadth-first search, the axiom tested literally
//! from its definition (every ordered triple of distinct axes, every subset of
//! them as a set), and run classes counted by merging runs that differ by an
//! exchange of adjacent letters. Every table of two small boxes, a few
//! thousand pseudo-random tables and lock programs of up to four axes, named
//! systems, and every refusal with the buffers it may write.

mod common;

use std::collections::BTreeSet;

use cubical::KernelError;

/// SplitMix64: a small deterministic generator.
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn bools(&mut self, n: usize) -> Vec<bool> {
        (0..n).map(|_| self.below(2) == 1).collect()
    }
}

/// A count no table entry takes: a cell still holding it was not written.
const UNWRITTEN: i64 = -7;

/// `x + 1(A)` for a set `A` of axes (no overflow at test sizes).
fn up_set<const K: usize>(x: &[usize; K], set: &BTreeSet<usize>) -> [usize; K] {
    let mut u = *x;
    for &i in set {
        u[i] += 1;
    }
    u
}

/// `ForwardCube` at `x`, literally: for all distinct `a, b, c`, if `x + 1(A)`
/// is legal for every `A ⊆ {a, b, c}` with `A ≠ {a, c}`, then `x + 1({a, c})`
/// is legal.
fn forward_cube_at<const K: usize>(extent: &[usize; K], marks: &[bool], x: &[usize; K]) -> bool {
    let legal = |v: &[usize; K]| common::is_legal(extent, marks, v);
    for a in 0..K {
        for b in 0..K {
            for c in 0..K {
                if a == b || b == c || a == c {
                    continue;
                }
                let corners = [a, b, c];
                let ac = BTreeSet::from([a, c]);
                let others_legal = (0..8u32).all(|s| {
                    let set: BTreeSet<usize> = (0..3)
                        .filter(|&j| (s >> j) & 1 == 1)
                        .map(|j| corners[j])
                        .collect();
                    set == ac || legal(&up_set(x, &set))
                });
                if others_legal && !legal(&up_set(x, &ac)) {
                    return false;
                }
            }
        }
    }
    true
}

/// `ForwardCube` on the box: at every reached vertex, or, if `everywhere`, at
/// every vertex of the box.
fn forward_cube<const K: usize>(extent: &[usize; K], marks: &[bool], everywhere: bool) -> bool {
    let reached = common::reachable(extent, marks);
    (0..common::size(extent)).all(|c| {
        let x = common::vertex(extent, c);
        (!everywhere && !reached.contains(&x)) || forward_cube_at(extent, marks, &x)
    })
}

/// What the tables exercised.
#[derive(Default)]
struct Tally {
    tables: usize,
    forward: usize,
    certified: usize,
    forward_only: usize,
    certified_only: usize,
    only_unreached_fail: usize,
    cells_counted: usize,
}

/// Check `forward` and `forward_table` on one table against the references;
/// return the verdict.
fn agree<const K: usize>(
    extent: [usize; K],
    marks: &[bool],
    rng: &mut Mix,
    tally: &mut Tally,
) -> bool {
    let n = common::size(&extent);
    let reached = common::reachable(&extent, marks);
    let reach: Vec<bool> = (0..n)
        .map(|c| reached.contains(&common::vertex(&extent, c)))
        .collect();
    let expected = forward_cube(&extent, marks, false);

    // `forward` overwrites a random scratch with the reach table.
    let mut scratch = rng.bools(n);
    assert_eq!(
        cubical::forward(&extent, marks, &mut scratch),
        Ok(expected),
        "forward on {extent:?} {marks:?}"
    );
    assert_eq!(scratch, reach);

    let mut scratch = rng.bools(n);
    let mut out = vec![UNWRITTEN; n];
    assert_eq!(
        cubical::forward_table(&extent, marks, &mut scratch, &mut out),
        Ok(expected)
    );
    assert_eq!(scratch, reach);
    if expected {
        let reference = common::euler(&extent, marks);
        for c in 0..n {
            let t = common::vertex(&extent, c);
            assert_eq!(i128::from(out[c]), reference[c], "recursion at {t:?}");
            let count = common::classes(&extent, marks, &t).classes;
            assert_eq!(out[c], i64::try_from(count).unwrap(), "classes at {t:?}");
        }
        tally.cells_counted += n;
    } else {
        assert!(out.iter().all(|&v| v == UNWRITTEN), "untouched on false");
    }

    let mut certified = vec![UNWRITTEN; n];
    let chordal = cubical::certified_table(&extent, marks, &mut certified) == Ok(true);
    if expected && chordal {
        assert_eq!(certified, out);
    }
    tally.tables += 1;
    tally.forward += usize::from(expected);
    tally.certified += usize::from(chordal);
    tally.forward_only += usize::from(expected && !chordal);
    tally.certified_only += usize::from(chordal && !expected);
    tally.only_unreached_fail += usize::from(expected && !forward_cube(&extent, marks, true));
    expected
}

fn report(name: &str, tally: &Tally) {
    eprintln!(
        "{name}: {} tables, {} forward, {} certified, {} forward only, {} certified only, \
         {} forward with a failure at an unreached vertex, {} cells checked against classes",
        tally.tables,
        tally.forward,
        tally.certified,
        tally.forward_only,
        tally.certified_only,
        tally.only_unreached_fail,
        tally.cells_counted
    );
}

/// Every table of the box.
fn every_table<const K: usize>(extent: [usize; K]) -> Tally {
    let n = common::size(&extent);
    let mut rng = Mix(n as u64);
    let mut tally = Tally::default();
    for bits in 0..(1u32 << n) {
        let marks: Vec<bool> = (0..n).map(|c| (bits >> c) & 1 == 1).collect();
        agree(extent, &marks, &mut rng, &mut tally);
    }
    tally
}

#[test]
fn every_table_of_one_one_one() {
    let tally = every_table([1, 1, 1]);
    report("box [1,1,1]", &tally);
    assert!(tally.forward > 0 && tally.forward < tally.tables);
    assert!(tally.certified_only > 0);
}

#[test]
fn every_table_of_two_one_one() {
    let tally = every_table([2, 1, 1]);
    report("box [2,1,1]", &tally);
    assert!(tally.forward > 0 && tally.forward < tally.tables);
    assert!(tally.certified_only > 0 && tally.only_unreached_fail > 0);
}

#[test]
fn every_table_of_small_boxes_holds() {
    // Fewer than three axes: no cube, so the axiom holds on every table.
    for tally in [
        every_table::<0>([]),
        every_table([3]),
        every_table([1, 1]),
        every_table([2, 2]),
    ] {
        assert_eq!(tally.forward, tally.tables);
    }
}

/// Pseudo-random tables with `K` axes, extents up to `max`, at most `cells`
/// vertices, and a mark probability of one half to one.
fn random<const K: usize>(rng: &mut Mix, tables: usize, max: usize, cells: usize) -> Tally {
    let mut tally = Tally::default();
    while tally.tables < tables {
        let extent: [usize; K] = std::array::from_fn(|_| rng.below(max + 1));
        let n = common::size(&extent);
        if n > cells {
            continue;
        }
        let percent = [50, 75, 90, 100][rng.below(4)];
        let marks: Vec<bool> = (0..n).map(|_| rng.below(100) < percent).collect();
        agree(extent, &marks, rng, &mut tally);
    }
    tally
}

#[test]
fn random_tables() {
    let mut rng = Mix(0xF0_4A4D);
    for (k, tally) in [
        (1, random::<1>(&mut rng, 300, 8, 9)),
        (2, random::<2>(&mut rng, 700, 5, 36)),
        (3, random::<3>(&mut rng, 1000, 3, 64)),
        (4, random::<4>(&mut rng, 1000, 2, 81)),
    ] {
        report(&format!("random K={k}"), &tally);
        if k < 3 {
            assert_eq!(tally.forward, tally.tables);
        } else {
            assert!(tally.forward * 10 >= tally.tables, "true covered");
            assert!(
                (tally.tables - tally.forward) * 20 >= tally.tables,
                "false covered"
            );
            assert!(tally.certified_only > 0 && tally.only_unreached_fail > 0);
        }
        if k == 4 {
            assert!(tally.forward_only > 0, "chordality refused, forward not");
        }
    }
}

/// A random lock program: thread `t` runs `extent[t]` operations, each an
/// acquire of a lock it does not hold or a release of one it holds, on
/// `locks` locks. A vertex is legal iff no lock is held by two threads.
fn lock_program<const K: usize>(
    rng: &mut Mix,
    locks: usize,
    max: usize,
) -> ([usize; K], Vec<bool>) {
    // held[t][p]: the locks thread t holds after p operations, as a bit set.
    let mut held: Vec<Vec<u32>> = Vec::new();
    let mut extent = [0; K];
    for e in &mut extent {
        let steps = rng.below(max + 1);
        let mut now = 0u32;
        let mut row = vec![now];
        for _ in 0..steps {
            let lock = rng.below(locks);
            now ^= 1 << lock;
            row.push(now);
        }
        *e = steps;
        held.push(row);
    }
    let marks = (0..common::size(&extent))
        .map(|c| {
            let x = common::vertex(&extent, c);
            (0..K).all(|s| (s + 1..K).all(|t| held[s][x[s]] & held[t][x[t]] == 0))
        })
        .collect();
    (extent, marks)
}

#[test]
fn random_lock_programs() {
    fn run<const K: usize>(rng: &mut Mix, programs: usize, locks: usize, max: usize) -> Tally {
        let mut tally = Tally::default();
        for _ in 0..programs {
            let (extent, marks) = lock_program::<K>(rng, locks, max);
            // Lock conflicts are pairwise, so the axiom holds at every vertex.
            assert!(forward_cube(&extent, &marks, true));
            assert!(agree(extent, &marks, rng, &mut tally));
        }
        tally
    }
    let mut rng = Mix(0x10C5);
    let three = run::<3>(&mut rng, 300, 2, 3);
    let four = run::<4>(&mut rng, 300, 2, 2);
    report("lock programs K=3", &three);
    report("lock programs K=4", &four);
    // Pairwise conflicts also give the top-filling axiom, and with three
    // threads every pair graph is chordal: both certificates hold.
    assert_eq!(three.certified, three.tables);
    assert!(four.forward_only > 0, "chordality refused, forward not");
}

/// Threads `0` and `1` each `acquire A; release A`, threads `2` and `3` each
/// `acquire B; release B`: position 1 holds the lock. A vertex is legal iff
/// no lock is held twice.
fn two_locks() -> ([usize; 4], Vec<bool>) {
    let extent = [2; 4];
    let marks = (0..common::size(&extent))
        .map(|c| {
            let x = common::vertex(&extent, c);
            !(x[0] == 1 && x[1] == 1) && !(x[2] == 1 && x[3] == 1)
        })
        .collect();
    (extent, marks)
}

#[test]
fn four_threads_on_two_locks() {
    let (extent, marks) = two_locks();
    let n = common::size(&extent);
    // The pair graph at the origin is the chordless four-cycle 0 2 1 3.
    let graph = cubical::pair_graph(&extent, &marks, &[0; 4]).expect("admitted");
    assert!(graph[0][2] && graph[2][1] && graph[1][3] && graph[3][0]);
    assert!(!graph[0][1] && !graph[2][3]);
    assert_eq!(cubical::chordal(&extent, &marks), Ok(false));
    let mut certified = vec![UNWRITTEN; n];
    assert_eq!(
        cubical::certified_table(&extent, &marks, &mut certified),
        Ok(false)
    );
    assert_eq!(certified, vec![UNWRITTEN; n]);

    let mut scratch = vec![false; n];
    assert_eq!(cubical::forward(&extent, &marks, &mut scratch), Ok(true));
    let mut out = vec![UNWRITTEN; n];
    assert_eq!(
        cubical::forward_table(&extent, &marks, &mut scratch, &mut out),
        Ok(true)
    );
    for (c, &value) in out.iter().enumerate() {
        let t = common::vertex(&extent, c);
        let count = common::classes(&extent, &marks, &t).classes;
        assert_eq!(value, i64::try_from(count).unwrap(), "classes at {t:?}");
    }
    // At the top each lock orders its two critical sections, independently:
    // 2 * 2 = 4 classes, of 2 * 2 * C(8, 4) = 280 runs.
    let top = cubical::index(&extent, &extent).expect("inside");
    assert_eq!(out[top], 4);
    let classes = common::classes(&extent, &marks, &extent);
    assert_eq!((classes.classes, classes.runs), (4, 280));
    assert!(agree(extent, &marks, &mut Mix(4), &mut Tally::default()));
}

#[test]
fn five_threads_on_two_locks() {
    // Threads 0, 1, 2 on lock A, threads 3, 4 on lock B: 3! * 2! classes.
    let extent = [2; 5];
    let n = common::size(&extent);
    let marks: Vec<bool> = (0..n)
        .map(|c| {
            let x = common::vertex(&extent, c);
            let a = (0..3).filter(|&t| x[t] == 1).count();
            let b = (3..5).filter(|&t| x[t] == 1).count();
            a <= 1 && b <= 1
        })
        .collect();
    assert_eq!(cubical::chordal(&extent, &marks), Ok(false));
    let mut scratch = vec![false; n];
    let mut out = vec![UNWRITTEN; n];
    assert_eq!(
        cubical::forward_table(&extent, &marks, &mut scratch, &mut out),
        Ok(true)
    );
    let top = cubical::index(&extent, &extent).expect("inside");
    assert_eq!(out[top], 12);
    assert_eq!(common::classes(&extent, &marks, &extent).classes, 12);
}

/// In the box 2,2,1 the cube at `x = 110` on axes 0, 1, 2 misses only
/// `x + e_0 + e_2 = 211`; `010` and `100` are illegal, so `110` is legal but
/// unreached, and no reached vertex has such a cube.
#[test]
fn failure_only_at_an_unreached_vertex() {
    let extent = [2, 2, 1];
    let marks = common::box_without(&extent, &[[0, 1, 0], [1, 0, 0], [2, 1, 1]]);
    let x = [1, 1, 0];
    assert!(!forward_cube_at(&extent, &marks, &x));
    assert!(!forward_cube(&extent, &marks, true));
    assert!(!common::reachable(&extent, &marks).contains(&x));
    let mut scratch = vec![true; 18];
    assert_eq!(cubical::forward(&extent, &marks, &mut scratch), Ok(true));
    assert!(!scratch[cubical::index(&extent, &x).expect("inside")]);
    assert!(agree(extent, &marks, &mut Mix(5), &mut Tally::default()));
}

/// `101` alone illegal: the cube at the origin on axes 0, 1, 2 misses only
/// `e_0 + e_2`. Chordality certifies this table; the forward axiom does not.
#[test]
fn one_one_one_without_one_zero_one() {
    let extent = [1, 1, 1];
    let marks = common::box_without(&extent, &[[1, 0, 1]]);
    let mut scratch = [false; 8];
    assert_eq!(cubical::forward(&extent, &marks, &mut scratch), Ok(false));
    let reach = [true, true, true, true, true, false, true, true];
    assert_eq!(scratch, reach);
    let mut scratch = [false; 8];
    let mut out = [UNWRITTEN; 8];
    assert_eq!(
        cubical::forward_table(&extent, &marks, &mut scratch, &mut out),
        Ok(false)
    );
    assert_eq!((scratch, out), (reach, [UNWRITTEN; 8]));
    let mut certified = [UNWRITTEN; 8];
    assert_eq!(
        cubical::certified_table(&extent, &marks, &mut certified),
        Ok(true)
    );
    assert_eq!(certified[7], 1);
    assert_eq!(common::classes(&extent, &marks, &[1, 1, 1]).classes, 1);
}

/// `fourCycle` (`1100` and `0011` illegal): the axiom fails at the origin,
/// and there the table (0 at the top) misses the one class.
#[test]
fn four_cycle_is_not_forward() {
    let extent = [1; 4];
    let marks = common::box_without(&extent, &[[1, 1, 0, 0], [0, 0, 1, 1]]);
    let mut scratch = [false; 16];
    assert_eq!(cubical::forward(&extent, &marks, &mut scratch), Ok(false));
    let mut out = [UNWRITTEN; 16];
    assert_eq!(
        cubical::forward_table(&extent, &marks, &mut scratch, &mut out),
        Ok(false)
    );
    assert_eq!(out, [UNWRITTEN; 16]);
}

#[test]
fn no_axes_and_sixteen_axes() {
    for origin in [true, false] {
        let mut scratch = [!origin];
        assert_eq!(
            cubical::forward::<0>(&[], &[origin], &mut scratch),
            Ok(true)
        );
        assert_eq!(scratch, [origin]);
        let mut out = [UNWRITTEN];
        assert_eq!(
            cubical::forward_table::<0>(&[], &[origin], &mut scratch, &mut out),
            Ok(true)
        );
        assert_eq!(out, [i64::from(origin)]);
    }
    // Sixteen axes of no step: one vertex.
    let mut scratch = [false];
    let mut out = [UNWRITTEN];
    assert_eq!(
        cubical::forward_table(&[0; cubical::MAX_AXES], &[true], &mut scratch, &mut out),
        Ok(true)
    );
    assert_eq!((scratch, out), ([true], [1]));
    // Five axes, every vertex legal: one class everywhere.
    let mut scratch = [false; 32];
    let mut out = [UNWRITTEN; 32];
    assert_eq!(
        cubical::forward_table(&[1; 5], &[true; 32], &mut scratch, &mut out),
        Ok(true)
    );
    assert_eq!((scratch, out), ([true; 32], [1; 32]));
}

/// `forward_table` with a scratch of `scratch` cells, all true, and an `out`
/// of `out` cells, all unwritten: the answer and both buffers after.
fn fill<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    scratch: usize,
    out: usize,
) -> (Result<bool, KernelError>, Vec<bool>, Vec<i64>) {
    let mut s = vec![true; scratch];
    let mut f = vec![UNWRITTEN; out];
    let verdict = cubical::forward_table(extent, marks, &mut s, &mut f);
    (verdict, s, f)
}

/// [`fill`], and `certified_table` on the same arguments: the same answer
/// and the same writes to `out`.
fn alike<const K: usize>(
    extent: &[usize; K],
    marks: &[bool],
    scratch: usize,
    out: usize,
) -> (Result<bool, KernelError>, Vec<bool>, Vec<i64>) {
    let (verdict, s, f) = fill(extent, marks, scratch, out);
    let mut g = vec![UNWRITTEN; out];
    assert_eq!(cubical::certified_table(extent, marks, &mut g), verdict);
    assert_eq!(f, g);
    (verdict, s, f)
}

#[test]
fn refusals_leave_buffers_untouched() {
    let extent = [1, 1, 1];
    let marks = [true; 8];
    let short = [true; 7];
    let untouched = |n: usize, m: usize| (vec![true; n], vec![UNWRITTEN; m]);

    // Length of marks, or of out (checked before scratch is written): as
    // certified_table.
    for (marks, scratch, out) in [
        (&short[..], 8, 8),
        (&short[..], 7, 7),
        (&marks[..], 8, 7),
        (&marks[..], 8, 9),
        (&marks[..], 7, 7),
        (&marks[..], 9, 0),
    ] {
        let (verdict, s, f) = alike(&extent, marks, scratch, out);
        assert_eq!(verdict, Err(KernelError::Length));
        assert_eq!((s, f), untouched(scratch, out));
    }
    // Length of scratch, which certified_table does not take.
    for scratch in [0, 7, 9] {
        let (verdict, s, f) = fill(&extent, &marks, scratch, 8);
        assert_eq!(verdict, Err(KernelError::Length));
        assert_eq!((s, f), untouched(scratch, 8));
    }
    for (marks, scratch) in [(&short[..], 8), (&marks[..], 7), (&marks[..], 9)] {
        let mut s = vec![true; scratch];
        assert_eq!(
            cubical::forward(&extent, marks, &mut s),
            Err(KernelError::Length)
        );
        assert_eq!(s, vec![true; scratch]);
    }

    // Axes: seventeen axes.
    let wide = [1usize; 17];
    let (verdict, s, f) = alike(&wide, &[], 2, 2);
    assert_eq!(verdict, Err(KernelError::Axes));
    assert_eq!((s, f), untouched(2, 2));
    let mut s = [true; 2];
    assert_eq!(cubical::forward(&wide, &[], &mut s), Err(KernelError::Axes));
    assert_eq!(s, [true; 2]);

    // Size: an extent plus one, or the number of vertices, does not fit usize.
    for huge in [[usize::MAX, 0], [usize::MAX / 2, 2], [0, usize::MAX]] {
        let (verdict, s, f) = alike(&huge, &[], 2, 2);
        assert_eq!(verdict, Err(KernelError::Size));
        assert_eq!((s, f), untouched(2, 2));
        let mut s = [true; 2];
        assert_eq!(cubical::forward(&huge, &[], &mut s), Err(KernelError::Size));
        assert_eq!(s, [true; 2]);
    }

    // False under both (`fourCycle`): scratch holds the reach table, every
    // vertex but the illegal 1100 and 0011, and out is untouched.
    let cycle = [1; 4];
    let fails = common::box_without(&cycle, &[[1, 1, 0, 0], [0, 0, 1, 1]]);
    let (verdict, s, f) = alike(&cycle, &fails, 16, 16);
    assert_eq!(verdict, Ok(false));
    let reach: Vec<bool> = (0..16).map(|c| c != 3 && c != 12).collect();
    assert_eq!((s, f), (reach, vec![UNWRITTEN; 16]));
}

/// `C(n, k)` in `u128`.
fn binomial(n: u128, k: u128) -> u128 {
    (0..k).fold(1, |r, i| r * (n - i) / (i + 1))
}

/// Two threads on one lock, `sections` critical sections each: position `p`
/// holds the lock iff `p` is odd. Two axes, so the axiom holds; at
/// `(2i, 2j)` the classes are the `C(i + j, i)` orders of the sections.
fn one_lock(sections: usize) -> ([usize; 2], Vec<bool>) {
    let extent = [2 * sections; 2];
    let marks = (0..common::size(&extent))
        .map(|c| {
            let x = common::vertex(&extent, c);
            x[0] % 2 == 0 || x[1] % 2 == 0
        })
        .collect();
    (extent, marks)
}

#[test]
fn binomial_counts_and_overflow() {
    // Three sections each: C(6, 3) = 20 classes at the top.
    let (extent, marks) = one_lock(3);
    let mut scratch = vec![false; 49];
    let mut out = vec![UNWRITTEN; 49];
    assert_eq!(
        cubical::forward_table(&extent, &marks, &mut scratch, &mut out),
        Ok(true)
    );
    assert_eq!(out[48], 20);
    assert_eq!(common::classes(&extent, &marks, &extent).classes, 20);

    // Thirty-four each: C(68, 34) > i64::MAX at the top, refused as Overflow.
    // The cells below the first count that does not fit are written, the
    // rest untouched, and scratch holds the reach table: as certified_table.
    let (extent, marks) = one_lock(34);
    let n = common::size(&extent);
    let reference = common::euler(&extent, &marks);
    for i in 0..=34 {
        for j in 0..=34 {
            let c = common::idx(&extent, &[2 * i, 2 * j]).expect("inside");
            let count = binomial((i + j) as u128, i as u128);
            assert_eq!(reference[c], i128::try_from(count).unwrap());
        }
    }
    assert_eq!(reference[n - 1], 28_453_041_475_240_576_740);
    let first = reference
        .iter()
        .position(|&v| v > i128::from(i64::MAX))
        .expect("a count beyond i64");
    let (verdict, s, f) = alike(&extent, &marks, n, n);
    assert_eq!(verdict, Err(KernelError::Overflow));
    let reached = common::reachable(&extent, &marks);
    let reach: Vec<bool> = (0..n)
        .map(|c| reached.contains(&common::vertex(&extent, c)))
        .collect();
    assert_eq!(s, reach);
    for c in 0..n {
        if c < first {
            assert_eq!(i128::from(f[c]), reference[c]);
        } else {
            assert_eq!(f[c], UNWRITTEN);
        }
    }
    eprintln!("overflow at cell {first} of {n}");
}
