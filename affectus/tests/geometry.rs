//! Cartesian substitution and simplicial nerve laws.

use std::collections::BTreeSet;

use affectus::{
    Coordinate, Coordinate::*, CubeError, CubeMap, CubeSimplex, CubeSimplexError, SimplexMap,
};

fn maps<const S: usize, const T: usize>() -> Vec<CubeMap<S, T>> {
    (0..(S + 2).pow(T as u32))
        .map(|mut code| {
            CubeMap::new(core::array::from_fn(|_| {
                let digit = code % (S + 2);
                code /= S + 2;
                match digit {
                    0 => Endpoint(false),
                    1 => Endpoint(true),
                    _ => Axis(digit - 2),
                }
            }))
            .unwrap()
        })
        .collect()
}

fn vertices<const D: usize>() -> impl Iterator<Item = [bool; D]> {
    (0..1 << D).map(|code| core::array::from_fn(|axis| code & (1 << axis) != 0))
}

fn category_laws<const A: usize, const B: usize, const C: usize, const D: usize>() {
    for f in maps::<A, B>() {
        assert_eq!(CubeMap::identity().then(f), f);
        assert_eq!(f.then(CubeMap::identity()), f);
        for g in maps::<B, C>() {
            for vertex in vertices::<A>() {
                assert_eq!(f.then(g).apply(vertex), g.apply(f.apply(vertex)));
            }
            for h in maps::<C, D>() {
                assert_eq!(f.then(g).then(h), f.then(g.then(h)));
            }
        }
    }
}

#[test]
fn exhaustive_small_cube_category() {
    category_laws::<0, 1, 2, 3>();
    category_laws::<3, 2, 1, 0>();
    category_laws::<2, 2, 2, 2>();
}

#[test]
fn cartesian_structure_and_refusals() {
    assert_eq!(CubeMap::<0, 1>::new([Axis(0)]), Err(CubeError));
    assert_eq!(CubeMap::<2, 1>::new([Axis(2)]), Err(CubeError));
    assert_eq!(CubeMap::<2, 1>::new([Axis(usize::MAX)]), Err(CubeError));
    assert_eq!(CubeMap::<0, 0>::identity().apply([]), []);
    let terminal = CubeMap::<2, 0>::new([]).unwrap();
    assert_eq!(terminal.apply([false, true]), []);
    let vertex = CubeMap::<0, 2>::new([Endpoint(true), Endpoint(false)]).unwrap();
    assert_eq!(vertex.apply([]), [true, false]);
    let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
    for projection in [Axis(0), Axis(1)] {
        assert_eq!(
            diagonal.then(CubeMap::<2, 1>::new([projection]).unwrap()),
            CubeMap::identity()
        );
    }
    let swap = CubeMap::<2, 2>::new([Axis(1), Axis(0)]).unwrap();
    assert_eq!(swap.then(swap), CubeMap::identity());
    assert_eq!(swap.apply([true, false]), [false, true]);
    assert_eq!(
        swap.coordinates(),
        &[Coordinate::Axis(1), Coordinate::Axis(0)]
    );
}

#[test]
fn simplicial_nerve_and_cube_action_commute() {
    assert_eq!(CubeSimplex::<0, 2>::new([]), Err(CubeSimplexError::Empty));
    assert_eq!(
        CubeSimplex::new([[true, false], [false, true]]),
        Err(CubeSimplexError::NotMonotone)
    );
    let point = CubeSimplex::<1, 0>::new([[]]).unwrap();
    assert_eq!(
        point
            .reindex(SimplexMap::<3, 1>::new([0, 0, 0]).unwrap())
            .vertices(),
        &[[], [], []]
    );

    // Every three-vertex chain in the square, including all degeneracies.
    for a in vertices::<2>() {
        for b in vertices::<2>() {
            for c in vertices::<2>() {
                let Ok(simplex) = CubeSimplex::new([a, b, c]) else {
                    continue;
                };
                assert_eq!(simplex.reindex(SimplexMap::identity().unwrap()), simplex);
                assert_eq!(simplex.map_cube(CubeMap::identity()), simplex);
                for i in 0..3 {
                    for j in i..3 {
                        let face = SimplexMap::<2, 3>::new([i, j]).unwrap();
                        let degeneracy = SimplexMap::<3, 2>::codegeneracy(0).unwrap();
                        assert_eq!(
                            simplex.reindex(face).reindex(degeneracy),
                            simplex.reindex(degeneracy.then(face))
                        );
                        for map in maps::<2, 2>() {
                            let transformed = simplex.map_cube(map);
                            assert!(CubeSimplex::new(*transformed.vertices()).is_ok());
                            assert_eq!(
                                transformed.reindex(face),
                                simplex.reindex(face).map_cube(map)
                            );
                        }
                    }
                }
                for f in maps::<2, 1>() {
                    for g in maps::<1, 2>() {
                        assert_eq!(simplex.map_cube(f).map_cube(g), simplex.map_cube(f.then(g)));
                    }
                }
            }
        }
    }
}

/// The vertex of a `D`-cube whose coordinate on `axis` is bit `axis` of `code`.
fn vertex<const D: usize>(code: usize) -> [bool; D] {
    core::array::from_fn(|axis| code & (1 << axis) != 0)
}

fn code<const D: usize>(vertex: [bool; D]) -> usize {
    vertex
        .iter()
        .enumerate()
        .map(|(axis, &set)| usize::from(set) << axis)
        .sum()
}

/// The face inclusion `I² → I³` fixing `axis` at `side`; other axes keep their order.
fn face(axis: usize, side: bool) -> CubeMap<2, 3> {
    let mut free = 0..;
    CubeMap::new(core::array::from_fn(|target| {
        if target == axis {
            Endpoint(side)
        } else {
            Axis(free.next().unwrap())
        }
    }))
    .unwrap()
}

/// Labels of a face of a labeled 3-cube, read through the face inclusion.
fn square(cube: &[bool; 8], face: CubeMap<2, 3>) -> [bool; 4] {
    core::array::from_fn(|point| cube[code(face.apply(vertex(point)))])
}

/// Labels of an edge of a labeled square, read through the edge map.
fn segment(square: &[bool; 4], edge: CubeMap<1, 2>) -> [bool; 2] {
    core::array::from_fn(|point| square[code(edge.apply(vertex(point)))])
}

#[test]
fn objectwise_finite_subsets_lose_an_open_box_filler() {
    // C(Bool): a cube is a Boolean labeling of its vertices, restricted by
    // precomposition. Five faces of the 3-cube omit z = 1. A side face's two
    // z = 1 points carry equal labels, except on y = 0, where they differ.
    let top_points = |inclusion: CubeMap<2, 3>| -> [usize; 2] {
        let points: Vec<usize> = (0..4)
            .filter(|&point| inclusion.apply(vertex(point))[2])
            .collect();
        points.try_into().unwrap()
    };
    let labelings = || (0..16).map(vertex::<4>);
    let mut box_faces: Vec<(CubeMap<2, 3>, BTreeSet<[bool; 4]>)> =
        vec![(face(2, false), labelings().collect())];
    for (inclusion, equal) in [
        (face(0, false), true),
        (face(1, true), true),
        (face(0, true), true),
        (face(1, false), false),
    ] {
        let [a, b] = top_points(inclusion);
        let allowed = labelings().filter(|labels| (labels[a] == labels[b]) == equal);
        box_faces.push((inclusion, allowed.collect()));
    }

    // The faces cover every vertex, so C(Bool) fills the box by reading labels.
    let covered: BTreeSet<[bool; 3]> = box_faces
        .iter()
        .flat_map(|(inclusion, _)| (0..4).map(move |point| inclusion.apply(vertex(point))))
        .collect();
    assert_eq!(covered.len(), 8);

    // Restrictions in P_f C(Bool) are images. Faces meeting in an edge of I³
    // agree there, so the box is compatible.
    let image = |set: &BTreeSet<[bool; 4]>, edge: CubeMap<1, 2>| {
        set.iter()
            .map(|labels| segment(labels, edge))
            .collect::<BTreeSet<_>>()
    };
    let mut shared_edges = 0;
    for (i, (f, set_f)) in box_faces.iter().enumerate() {
        for (g, set_g) in &box_faces[i + 1..] {
            for e in maps::<1, 2>() {
                for e2 in maps::<1, 2>() {
                    if e.then(*f) != e2.then(*g) {
                        continue;
                    }
                    assert_eq!(image(set_f, e), image(set_g, e2));
                    shared_edges += usize::from(e.coordinates().contains(&Axis(0)));
                }
            }
        }
    }
    assert_eq!(shared_edges, 8);

    // No labeling restricts into all five face sets: three equalities and one
    // inequality around the top square cannot hold together. A filler is a
    // finite set of such labelings, so it is empty, while its image on z = 0
    // would have to be all sixteen labelings.
    let fillers = (0..256)
        .map(vertex::<8>)
        .filter(|cube| {
            box_faces
                .iter()
                .all(|(inclusion, set)| set.contains(&square(cube, *inclusion)))
        })
        .count();
    assert_eq!(fillers, 0);
    assert_eq!(box_faces[0].1.len(), 16);
}
