//! Greedy simplicial elimination against a brute-force chordality test on
//! every graph with at most six vertices.

mod common;

/// Every graph on `K` vertices: (graphs, chordal graphs).
fn every_graph<const K: usize>() -> (usize, usize) {
    let mut pairs = Vec::new();
    for i in 0..K {
        for j in i + 1..K {
            pairs.push((i, j));
        }
    }
    let mut chordal = 0;
    for edges in 0..(1u32 << pairs.len()) {
        let mut adj = [[false; K]; K];
        for (e, &(i, j)) in pairs.iter().enumerate() {
            if (edges >> e) & 1 == 1 {
                adj[i][j] = true;
                adj[j][i] = true;
            }
        }
        let rows: Vec<Vec<bool>> = adj.iter().map(|r| r.to_vec()).collect();
        let expected = common::chordal_graph(&rows);
        assert_eq!(cubical::eliminate(&adj), expected, "{rows:?}");
        let mut looped = adj;
        for (v, row) in looped.iter_mut().enumerate() {
            row[v] = true;
        }
        assert_eq!(cubical::eliminate(&looped), expected, "diagonal ignored");
        if expected {
            chordal += 1;
        }
    }
    (1 << pairs.len(), chordal)
}

#[test]
fn eliminate_matches_brute_force() {
    // Labelled chordal graphs on n vertices: OEIS A058862.
    assert_eq!(every_graph::<0>(), (1, 1));
    assert_eq!(every_graph::<1>(), (1, 1));
    assert_eq!(every_graph::<2>(), (2, 2));
    assert_eq!(every_graph::<3>(), (8, 8));
    assert_eq!(every_graph::<4>(), (64, 61));
    assert_eq!(every_graph::<5>(), (1024, 822));
    assert_eq!(every_graph::<6>(), (32768, 18154));
}
