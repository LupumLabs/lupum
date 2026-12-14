//! The kernel against the brute-force references: every primitive and checker
//! on every vertex and mask, the count recursion on every table, and the run
//! class count wherever the top-filling axiom and chordality hold.

mod common;

use proptest::prelude::*;

/// Check one table; return whether `certified_table` certified it.
fn agree<const K: usize>(extent: [usize; K], marks: &[bool]) -> bool {
    let n = common::size(&extent);
    assert_eq!(cubical::cells(&extent), Ok(n));
    for c in 0..n {
        let t = common::vertex(&extent, c);
        assert_eq!(cubical::decode(&extent, c), Ok(t));
        assert_eq!(cubical::index(&extent, &t), Ok(c));
        assert_eq!(
            cubical::legal(&extent, marks, &t),
            Ok(common::is_legal(&extent, marks, &t))
        );
        for a in 0..(1u32 << K) {
            let bottom = common::down(&t, a).is_some_and(|d| common::is_legal(&extent, marks, &d));
            let top = common::is_legal(&extent, marks, &common::up(&t, a));
            assert_eq!(cubical::below(&extent, marks, &t, a), Ok(bottom));
            assert_eq!(cubical::above(&extent, marks, &t, a), Ok(top));
            assert_eq!(
                cubical::cube_below(&extent, marks, &t, a),
                Ok(common::cube(&extent, marks, &t, a))
            );
        }
        let graph = cubical::pair_graph(&extent, marks, &t).expect("admitted");
        let rows: Vec<Vec<bool>> = graph.iter().map(|r| r.to_vec()).collect();
        assert_eq!(rows, common::pair_adj(&extent, marks, &t));
    }
    let filling = cubical::top_filling(&extent, marks).expect("admitted");
    let chords = cubical::chordal(&extent, marks).expect("admitted");
    assert_eq!(filling, common::cube_axiom(&extent, marks));
    assert_eq!(chords, common::chordal(&extent, marks));
    assert_eq!(
        cubical::diamond_free(&extent, marks),
        Ok(common::diamond_free(&extent, marks))
    );

    // The count recursion holds on every table, certified or not.
    let reference = common::euler(&extent, marks);
    let mut out = vec![0i64; n];
    assert_eq!(cubical::euler_table(&extent, marks, &mut out), Ok(()));
    for c in 0..n {
        assert_eq!(i128::from(out[c]), reference[c], "cell {c}");
        let t = common::vertex(&extent, c);
        assert_eq!(cubical::euler_at(&extent, marks, &out, &t), Ok(out[c]));
    }

    let mut certified = vec![-7i64; n];
    let verdict = cubical::certified_table(&extent, marks, &mut certified);
    assert_eq!(verdict, Ok(filling && chords));
    if filling && chords {
        assert_eq!(certified, out);
        for (c, &value) in certified.iter().enumerate() {
            let t = common::vertex(&extent, c);
            let count = common::classes(&extent, marks, &t).classes;
            assert_eq!(value, count as i64, "classes at {t:?}");
        }
    } else {
        assert!(certified.iter().all(|&v| v == -7), "untouched");
    }
    filling && chords
}

/// Extents from 1 to `max` with at most `steps` steps in all, and a table
/// whose vertices are legal with one of a few probabilities.
fn tables<const K: usize>(
    max: usize,
    steps: usize,
) -> impl Strategy<Value = ([usize; K], Vec<bool>)> {
    proptest::array::uniform::<_, K>(1..=max)
        .prop_filter("oracle size", move |e| e.iter().sum::<usize>() <= steps)
        .prop_flat_map(|extent| {
            let n = common::size(&extent);
            (
                Just(extent),
                prop::sample::select(vec![0.75, 0.9, 0.97, 1.0]),
            )
                .prop_flat_map(move |(extent, p)| {
                    (
                        Just(extent),
                        prop::collection::vec(prop::bool::weighted(p), n),
                    )
                })
        })
}

fn config() -> ProptestConfig {
    ProptestConfig {
        cases: 256,
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

proptest! {
    #![proptest_config(config())]

    #[test]
    fn two_axes((extent, marks) in tables::<2>(3, 6)) {
        // At most three axes every pair graph is chordal, and with two the
        // top-filling axiom is vacuous: every table is certified.
        prop_assert!(agree(extent, &marks));
    }

    #[test]
    fn three_axes((extent, marks) in tables::<3>(3, 8)) {
        agree(extent, &marks);
    }

    #[test]
    fn four_axes((extent, marks) in tables::<4>(3, 7)) {
        agree(extent, &marks);
    }
}

/// How many of the random tables reach the class oracle: the same strategies
/// under a deterministic runner, counting the certified tables.
#[test]
fn random_coverage() {
    fn count<const K: usize>(max: usize, steps: usize) -> usize {
        use proptest::strategy::ValueTree;
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let strategy = tables::<K>(max, steps);
        let mut certified = 0;
        for _ in 0..256 {
            let (extent, marks) = strategy.new_tree(&mut runner).expect("strategy").current();
            if agree(extent, &marks) {
                certified += 1;
            }
        }
        certified
    }
    let (two, three, four) = (count::<2>(3, 6), count::<3>(3, 8), count::<4>(3, 7));
    eprintln!("certified of 256 random tables: K=2 {two}, K=3 {three}, K=4 {four}");
    assert_eq!(two, 256);
    assert!(three >= 32 && four >= 32);
}

/// Every table of a box with `cells` vertices; returns the number certified.
fn every_table<const K: usize>(extent: [usize; K]) -> (usize, usize) {
    let n = common::size(&extent);
    let mut certified = 0;
    for bits in 0..(1u32 << n) {
        let marks: Vec<bool> = (0..n).map(|c| (bits >> c) & 1 == 1).collect();
        if agree(extent, &marks) {
            certified += 1;
        }
    }
    (1 << n, certified)
}

#[test]
fn every_table_of_one_one_one() {
    let (tables, certified) = every_table([1, 1, 1]);
    eprintln!("box 1,1,1: {tables} tables, {certified} certified");
    assert!(certified > 0 && certified < tables);
}

#[test]
fn every_table_of_two_one_one() {
    let (tables, certified) = every_table([2, 1, 1]);
    eprintln!("box 2,1,1: {tables} tables, {certified} certified");
    assert!(certified > 0 && certified < tables);
}

/// `fourCycle`: the pair graph at the origin is the chordless cycle 0 2 1 3.
#[test]
fn four_cycle() {
    let extent = [1; 4];
    let marks = common::box_without(&extent, &[[1, 1, 0, 0], [0, 0, 1, 1]]);
    assert_eq!(cubical::chordal(&extent, &marks), Ok(false));
    assert_eq!(cubical::top_filling(&extent, &marks), Ok(true));
    let graph = cubical::pair_graph(&extent, &marks, &[0; 4]).expect("admitted");
    assert!(graph[0][2] && graph[2][1] && graph[1][3] && graph[3][0]);
    assert!(!graph[0][1] && !graph[2][3]);
    assert!(!cubical::eliminate(&graph));
    let top = [1; 4];
    assert_eq!(common::classes(&extent, &marks, &top).classes, 1);
    let mut out = vec![0i64; 16];
    assert_eq!(cubical::euler_table(&extent, &marks, &mut out), Ok(()));
    assert_eq!(out[cubical::index(&extent, &top).expect("inside")], 0);
    let mut certified = vec![3i64; 16];
    assert_eq!(
        cubical::certified_table(&extent, &marks, &mut certified),
        Ok(false)
    );
    assert_eq!(certified, vec![3i64; 16]);
}

/// `1100` illegal only: chordal (a diamond), not diamond-free, and certified.
#[test]
fn diamond() {
    let extent = [1; 4];
    let marks = common::box_without(&extent, &[[1, 1, 0, 0]]);
    assert_eq!(cubical::chordal(&extent, &marks), Ok(true));
    assert_eq!(cubical::diamond_free(&extent, &marks), Ok(false));
    assert!(agree(extent, &marks));
}

/// `111` illegal in the box 2,2,2: the top-filling axiom fails at the origin,
/// and the table misses the one class at 222.
#[test]
fn hollow_cube() {
    let extent = [2; 3];
    let marks = common::box_without(&extent, &[[1, 1, 1]]);
    assert_eq!(cubical::top_filling(&extent, &marks), Ok(false));
    assert_eq!(cubical::chordal(&extent, &marks), Ok(true));
    let top = [2; 3];
    assert_eq!(common::classes(&extent, &marks, &top).classes, 1);
    let mut out = vec![0i64; 27];
    assert_eq!(cubical::euler_table(&extent, &marks, &mut out), Ok(()));
    assert_eq!(out[cubical::index(&extent, &top).expect("inside")], 0);
    assert!(!agree(extent, &marks));
}

/// The full box: one class at every vertex, so the table is 1 everywhere; the
/// number of runs, not of classes, is the multinomial coefficient.
#[test]
fn full_box() {
    let extent = [2, 1, 3];
    let n = common::size(&extent);
    let marks = vec![true; n];
    assert!(agree(extent, &marks));
    let mut out = vec![0i64; n];
    assert_eq!(
        cubical::certified_table(&extent, &marks, &mut out),
        Ok(true)
    );
    let factorial = |m: usize| (1..=m).product::<usize>();
    for (c, &value) in out.iter().enumerate() {
        let t = common::vertex(&extent, c);
        assert_eq!(value, 1);
        let multinomial =
            factorial(t.iter().sum()) / t.iter().map(|&x| factorial(x)).product::<usize>();
        assert_eq!(common::classes(&extent, &marks, &t).runs, multinomial);
    }
}
