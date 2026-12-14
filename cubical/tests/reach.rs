//! Reachability, dead vertices, deadlocks and witness runs against a
//! breadth-first search over vertex vectors: every table of a few small boxes,
//! a few thousand pseudo-random tables of up to four axes, named systems, and
//! every refusal.

mod common;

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
}

/// What one table exercised.
#[derive(Default)]
struct Tally {
    tables: usize,
    deadlocked: usize,
    top_reached: usize,
    nothing_reached: usize,
    false_guides_refused: usize,
}

/// Check every function on one table against the references.
fn agree<const K: usize>(extent: [usize; K], marks: &[bool], rng: &mut Mix, tally: &mut Tally) {
    let n = common::size(&extent);
    let reached = common::reachable(&extent, marks);

    // The reach table, written over its own complement to see every cell set.
    let mut out = vec![false; n];
    assert_eq!(cubical::reach_table(&extent, marks, &mut out), Ok(()));
    let mut flipped: Vec<bool> = out.iter().map(|&b| !b).collect();
    assert_eq!(cubical::reach_table(&extent, marks, &mut flipped), Ok(()));
    assert_eq!(flipped, out);
    for (c, &cell) in out.iter().enumerate() {
        let v = common::vertex(&extent, c);
        assert_eq!(cell, reached.contains(&v), "reach at {v:?}");
        assert_eq!(
            cubical::dead(&extent, marks, &v),
            Ok(common::stuck(&extent, marks, &v)),
            "dead at {v:?}"
        );
    }

    // The least reached stuck vertex other than the top.
    let expected = (0..n).find(|&c| {
        let v = common::vertex(&extent, c);
        reached.contains(&v) && common::stuck(&extent, marks, &v) && v != extent
    });
    let mut scratch: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
    assert_eq!(
        cubical::deadlock(&extent, marks, &mut scratch),
        Ok(expected)
    );
    assert_eq!(scratch, out);

    // Witnesses under the reach table, an all-true guide and a random one.
    let all = vec![true; n];
    let noise: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
    for c in 0..n {
        let v = common::vertex(&extent, c);
        let height: usize = v.iter().sum();
        for (g, guide) in [&out, &all, &noise].into_iter().enumerate() {
            // One spare cell past the run, which must stay untouched.
            let mut run = vec![u8::MAX; height + 1];
            let got = cubical::witness(&extent, marks, guide, c, &mut run);
            match common::walk_back(&extent, marks, guide, &v) {
                Some(word) => {
                    assert_eq!(got, Ok(Some(height)), "witness at {v:?}, guide {g}");
                    assert_eq!(&run[..height], &word[..]);
                }
                None => assert_eq!(got, Ok(None), "witness at {v:?}, guide {g}"),
            }
            if let Ok(Some(len)) = got {
                // Whatever the guide, a run is genuine: replay it on the marks.
                assert_eq!(len, height);
                assert_eq!(common::replay(&extent, marks, &run[..len]), Some(v));
            } else if g > 0 && reached.contains(&v) {
                tally.false_guides_refused += 1;
            }
            assert_eq!(run[height], u8::MAX, "no write past the run");
            if g == 0 {
                assert_eq!(got.map(|r| r.is_some()), Ok(reached.contains(&v)));
            }
        }
        if height > 0 {
            let mut short = vec![7u8; height - 1];
            assert_eq!(
                cubical::witness(&extent, marks, &out, c, &mut short),
                Err(KernelError::Length)
            );
            assert!(short.iter().all(|&a| a == 7), "untouched");
        }
    }

    tally.tables += 1;
    tally.deadlocked += usize::from(expected.is_some());
    tally.top_reached += usize::from(reached.contains(&extent));
    tally.nothing_reached += usize::from(reached.is_empty());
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
fn every_table_of_small_boxes() {
    for (name, tally) in [
        ("[]", every_table::<0>([])),
        ("[3]", every_table([3])),
        ("[1,1]", every_table([1, 1])),
        ("[2,1]", every_table([2, 1])),
        ("[1,1,1]", every_table([1, 1, 1])),
        ("[2,2]", every_table([2, 2])),
    ] {
        eprintln!(
            "box {name}: {} tables, {} deadlocked, {} reach the top, {} reach nothing, \
             {} reached witnesses refused under a false guide",
            tally.tables,
            tally.deadlocked,
            tally.top_reached,
            tally.nothing_reached,
            tally.false_guides_refused
        );
        assert!(
            tally.nothing_reached * 2 == tally.tables,
            "origin unmarked in half"
        );
    }
    let square = every_table([1, 1]);
    // Origin, both first steps, top: a deadlock needs a reached vertex below
    // the top with every successor unmarked.
    assert!(square.deadlocked > 0 && square.top_reached > 0);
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
    let mut rng = Mix(0x5EED);
    for (k, tally) in [
        (1, random::<1>(&mut rng, 500, 8, 9)),
        (2, random::<2>(&mut rng, 1000, 5, 36)),
        (3, random::<3>(&mut rng, 1000, 3, 64)),
        (4, random::<4>(&mut rng, 1000, 2, 81)),
    ] {
        eprintln!(
            "random K={k}: {} tables, {} deadlocked, {} reach the top, {} reach nothing, \
             {} reached witnesses refused under a false guide",
            tally.tables,
            tally.deadlocked,
            tally.top_reached,
            tally.nothing_reached,
            tally.false_guides_refused
        );
        assert!(tally.deadlocked * 10 >= tally.tables, "deadlocks covered");
        assert!(tally.top_reached * 10 >= tally.tables, "tops covered");
        if k > 1 {
            assert!(tally.false_guides_refused > 0, "false guides covered");
        }
    }
}

/// Three philosophers, axis `p` for philosopher `p`, four steps each: wait
/// fork `p`, wait fork `p + 1 mod 3`, signal fork `p`, signal fork `p + 1 mod
/// 3`. After `x` steps philosopher `p` holds fork `p` iff `x` is 1 or 2, and
/// fork `p + 1 mod 3` iff `x` is 2 or 3. A vertex is legal iff no fork is held
/// twice.
fn philosophers() -> ([usize; 3], Vec<bool>) {
    let extent = [4; 3];
    let marks = (0..common::size(&extent))
        .map(|c| {
            let x = common::vertex(&extent, c);
            (0..3).all(|fork| {
                let holders = (0..3)
                    .filter(|&p| {
                        (p == fork && (1..=2).contains(&x[p]))
                            || ((p + 1) % 3 == fork && (2..=3).contains(&x[p]))
                    })
                    .count();
                holders <= 1
            })
        })
        .collect();
    (extent, marks)
}

#[test]
fn dining_philosophers() {
    let (extent, marks) = philosophers();
    let n = common::size(&extent);
    let mut out = vec![false; n];
    assert_eq!(cubical::reach_table(&extent, &marks, &mut out), Ok(()));
    let locks: Vec<[usize; 3]> = (0..n)
        .filter(|&c| out[c])
        .map(|c| common::vertex(&extent, c))
        .filter(|v| cubical::dead(&extent, &marks, v) == Ok(true) && *v != extent)
        .collect();
    assert_eq!(locks, vec![[1, 1, 1]], "exactly one deadlock");
    let at = cubical::index(&extent, &[1, 1, 1]).expect("inside");
    let mut scratch = vec![false; n];
    assert_eq!(
        cubical::deadlock(&extent, &marks, &mut scratch),
        Ok(Some(at))
    );
    assert_eq!(scratch, out);
    let mut run = [9u8; 3];
    assert_eq!(
        cubical::witness(&extent, &marks, &out, at, &mut run),
        Ok(Some(3))
    );
    assert_eq!(run, [2, 1, 0]);
    assert_eq!(common::replay(&extent, &marks, &run), Some([1, 1, 1]));
    // The top is reached too: the philosophers can also all finish.
    let top = cubical::index(&extent, &extent).expect("inside");
    assert!(out[top]);
    let mut agreed = Tally::default();
    agree(extent, &marks, &mut Mix(3), &mut agreed);
}

#[test]
fn unmarked_origin_reaches_nothing() {
    let extent = [2, 2];
    let marks = common::box_without(&extent, &[[0, 0]]);
    let mut out = vec![true; 9];
    assert_eq!(cubical::reach_table(&extent, &marks, &mut out), Ok(()));
    assert_eq!(out, vec![false; 9]);
    let mut scratch = vec![true; 9];
    assert_eq!(cubical::deadlock(&extent, &marks, &mut scratch), Ok(None));
    let all = [true; 9];
    for c in 0..9 {
        let mut run = [0u8; 4];
        assert_eq!(
            cubical::witness(&extent, &marks, &all, c, &mut run),
            Ok(None)
        );
        assert_eq!(
            cubical::witness(&extent, &marks, &out, c, &mut run),
            Ok(None)
        );
    }
}

#[test]
fn an_untrusted_guide_gives_no_false_run() {
    // 01 is unmarked, so the top is reached only through 10.
    let extent = [1, 1];
    let marks = common::box_without(&extent, &[[0, 1]]);
    let mut out = [false; 4];
    assert_eq!(cubical::reach_table(&extent, &marks, &mut out), Ok(()));
    assert_eq!(out, [true, true, false, true]);
    // The all-true guide sends the walk from 11 to 01 first: refused.
    let mut run = [9u8; 2];
    assert_eq!(
        cubical::witness(&extent, &marks, &[true; 4], 3, &mut run),
        Ok(None)
    );
    // The reach table steps back along axis 1, then axis 0.
    assert_eq!(
        cubical::witness(&extent, &marks, &out, 3, &mut run),
        Ok(Some(2))
    );
    assert_eq!(run, [0, 1]);
    // 01 itself: unmarked, so no guide gives a run.
    assert_eq!(
        cubical::witness(&extent, &marks, &[true; 4], 2, &mut run),
        Ok(None)
    );
}

#[test]
fn no_axes_and_sixteen_axes() {
    // No axes: one vertex, the origin, which is the top.
    let mut out = [false];
    assert_eq!(cubical::reach_table::<0>(&[], &[true], &mut out), Ok(()));
    assert_eq!(out, [true]);
    assert_eq!(cubical::dead::<0>(&[], &[true], &[]), Ok(true));
    assert_eq!(cubical::deadlock::<0>(&[], &[true], &mut out), Ok(None));
    assert_eq!(
        cubical::witness::<0>(&[], &[true], &out, 0, &mut []),
        Ok(Some(0))
    );
    assert_eq!(
        cubical::witness::<0>(&[], &[false], &[true], 0, &mut []),
        Ok(None)
    );

    // Sixteen axes of one step, every vertex legal: the walk back from the top
    // takes the least axis first, so the run lists the axes in reverse.
    let extent = [1usize; cubical::MAX_AXES];
    let n = 1 << cubical::MAX_AXES;
    let marks = vec![true; n];
    let mut out = vec![false; n];
    assert_eq!(cubical::reach_table(&extent, &marks, &mut out), Ok(()));
    assert!(out.iter().all(|&b| b));
    assert_eq!(cubical::deadlock(&extent, &marks, &mut out), Ok(None));
    let mut run = [0u8; 16];
    assert_eq!(
        cubical::witness(&extent, &marks, &out, n - 1, &mut run),
        Ok(Some(16))
    );
    let reversed: Vec<u8> = (0..16).rev().collect();
    assert_eq!(run.to_vec(), reversed);
    assert_eq!(common::replay(&extent, &marks, &run), Some(extent));
    // The top alone unmarked: every vertex below it but one step short is dead.
    let mut marks = marks;
    marks[n - 1] = false;
    let mut scratch = vec![false; n];
    let first = (0..n)
        .find(|&c| c.count_ones() == 15)
        .expect("a vertex below the top");
    assert_eq!(
        cubical::deadlock(&extent, &marks, &mut scratch),
        Ok(Some(first))
    );
}

#[test]
fn refusals_leave_buffers_untouched() {
    let extent = [1, 1];
    let marks = [true; 4];
    let short = [true; 3];

    // Length: marks, out, scratch, guide, run.
    let mut out = [true; 4];
    assert_eq!(
        cubical::reach_table(&extent, &short, &mut out),
        Err(KernelError::Length)
    );
    let mut long = [true; 5];
    assert_eq!(
        cubical::reach_table(&extent, &marks, &mut long),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::deadlock(&extent, &short, &mut out),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::deadlock(&extent, &marks, &mut long),
        Err(KernelError::Length)
    );
    assert_eq!((out, long), ([true; 4], [true; 5]));
    assert_eq!(
        cubical::dead(&extent, &short, &[0, 0]),
        Err(KernelError::Length)
    );
    let mut run = [9u8; 2];
    assert_eq!(
        cubical::witness(&extent, &short, &marks, 3, &mut run),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::witness(&extent, &marks, &short, 3, &mut run),
        Err(KernelError::Length)
    );
    let mut one = [9u8; 1];
    assert_eq!(
        cubical::witness(&extent, &marks, &marks, 3, &mut one),
        Err(KernelError::Length)
    );
    // A wrong guide length is refused before an out-of-range cell.
    assert_eq!(
        cubical::witness(&extent, &marks, &short, 4, &mut run),
        Err(KernelError::Length)
    );
    assert_eq!((run, one), ([9; 2], [9; 1]));

    // Vertex: a vertex outside the box, a cell index beyond it.
    assert_eq!(
        cubical::dead(&extent, &marks, &[2, 0]),
        Err(KernelError::Vertex)
    );
    assert_eq!(
        cubical::dead(&extent, &marks, &[0, usize::MAX]),
        Err(KernelError::Vertex)
    );
    for c in [4, usize::MAX] {
        assert_eq!(
            cubical::witness(&extent, &marks, &marks, c, &mut run),
            Err(KernelError::Vertex)
        );
    }
    assert_eq!(run, [9; 2]);

    // Axes: seventeen axes.
    let wide = [1usize; 17];
    let mut out = [true; 2];
    assert_eq!(
        cubical::reach_table(&wide, &[], &mut out),
        Err(KernelError::Axes)
    );
    assert_eq!(
        cubical::deadlock(&wide, &[], &mut out),
        Err(KernelError::Axes)
    );
    assert_eq!(cubical::dead(&wide, &[], &[0; 17]), Err(KernelError::Axes));
    assert_eq!(
        cubical::witness(&wide, &[], &[], 0, &mut run),
        Err(KernelError::Axes)
    );

    // Size: a box whose number of vertices does not fit usize. In the second,
    // each extent plus one fits; the product of the radices does not, on any
    // pointer width.
    for huge in [[usize::MAX, 0], [usize::MAX - 1, 1]] {
        assert_eq!(
            cubical::reach_table(&huge, &[], &mut out),
            Err(KernelError::Size)
        );
        assert_eq!(
            cubical::deadlock(&huge, &[], &mut out),
            Err(KernelError::Size)
        );
        assert_eq!(cubical::dead(&huge, &[], &[0, 0]), Err(KernelError::Size));
        assert_eq!(
            cubical::witness(&huge, &[], &[], 0, &mut run),
            Err(KernelError::Size)
        );
    }
    assert_eq!((out, run), ([true; 2], [9; 2]));
}
