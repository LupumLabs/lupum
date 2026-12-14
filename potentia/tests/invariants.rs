//! Bounded laws, owner identity, and refusal regressions for Potentia.
use affectus::{CubeSimplex, SimplexMap};
use potentia::{Endpoint, Incidence, MapError, Nerve, NerveError, Path, PathError, Quiv, QuivMap};

#[test]
fn parallel_arrows_loops_and_direct_arrows_remain_distinct() {
    let q = Quiv::new(
        ["A", "B", "C"],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 2),
            Incidence::new(0, 2),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let first = q.arrow(0).unwrap();
    let parallel = q.arrow(1).unwrap();
    assert_eq!(first.source(), parallel.source());
    assert_eq!(first.target(), parallel.target());
    assert_ne!(first, parallel);
    assert_eq!(first.source().label(), &"A");
    let f = first.path::<4>().unwrap();
    let g = q.arrow(2).unwrap().path::<4>().unwrap();
    let composite = f.then(&g).unwrap();
    let direct = q.arrow(3).unwrap().path::<4>().unwrap();
    assert_eq!(composite.source(), direct.source());
    assert_eq!(composite.target(), direct.target());
    assert_ne!(composite, direct);
    assert_ne!(composite, q.path::<4>(0, &[1, 2]).unwrap());
    let loop_path = q.arrow(4).unwrap().path::<4>().unwrap();
    assert_eq!(loop_path.source(), loop_path.target());
    assert_ne!(loop_path, loop_path.source().identity::<4>());
    assert_eq!(loop_path.then(&loop_path).unwrap().arrow_indices(), &[4, 4]);
}

#[test]
fn labels_need_no_clone_copy_or_equality() {
    struct Label(u8);
    let q = Quiv::new([Label(7), Label(7)], [Incidence::new(0, 1)]).unwrap();
    assert_ne!(q.vertex(0), q.vertex(1));
    assert_eq!(q.vertex(0).unwrap().label().0, 7);
    let f = q.arrow(0).unwrap().path::<2>().unwrap();
    let id = f.target().identity();
    assert_eq!(f.then(&id), Ok(f));
    assert_eq!(QuivMap::identity(&q).map_path(&f), Ok(f));
    assert_eq!(Nerve::new(f, [0, 1]).unwrap().morphism(0), Some(f));
}

#[test]
fn invalid_incidence_and_empty_carriers() {
    for endpoint in [Endpoint::Source, Endpoint::Target] {
        let incidence = if endpoint == Endpoint::Source {
            Incidence::new(2, 0)
        } else {
            Incidence::new(0, 2)
        };
        let error = Quiv::new([(), ()], [incidence]).unwrap_err();
        assert_eq!(
            (error.arrow, error.endpoint, error.vertex, error.vertices),
            (0, endpoint, 2, 2)
        );
    }
    let empty = Quiv::<(), 0, 0>::new([], []).unwrap();
    assert!(empty.vertex(0).is_none());
    assert!(empty.arrow(0).is_none());
    assert_eq!(
        empty.path::<0>(0, &[]),
        Err(PathError::VertexOutOfBounds {
            vertex: 0,
            vertices: 0
        })
    );
    assert_eq!(
        Quiv::<(), 0, 1>::new([], [Incidence::new(0, 0)])
            .unwrap_err()
            .endpoint,
        Endpoint::Source
    );
    let id = QuivMap::identity(&empty);
    assert_eq!(id.then(&id).unwrap().vertex_images(), &[]);
}

#[test]
fn incidence_refusal_preserves_arrow_and_endpoint_order() {
    let both_invalid = Quiv::new([(), ()], [Incidence::new(2, 3)]).unwrap_err();
    assert_eq!(
        (
            both_invalid.arrow,
            both_invalid.endpoint,
            both_invalid.vertex,
            both_invalid.vertices
        ),
        (0, Endpoint::Source, 2, 2)
    );

    let earlier_target =
        Quiv::new([(), ()], [Incidence::new(0, 2), Incidence::new(3, 0)]).unwrap_err();
    assert_eq!(
        (
            earlier_target.arrow,
            earlier_target.endpoint,
            earlier_target.vertex,
            earlier_target.vertices
        ),
        (0, Endpoint::Target, 2, 2)
    );
}

#[test]
fn carrier_identity_is_exact_even_for_unit_labelled_discrete_quivers() {
    let q = Quiv::new([()], []).unwrap();
    let other = Quiv::new([()], []).unwrap();
    assert_ne!(q.vertex(0), other.vertex(0));
    let p = q.path::<0>(0, &[]).unwrap();
    let foreign = other.path::<0>(0, &[]).unwrap();
    assert_ne!(p, foreign);
    assert_eq!(p.then(&foreign), Err(PathError::WrongQuiv));
    let map = QuivMap::identity(&q);
    assert_eq!(map.map_path(&foreign), Err(MapError::WrongQuiv));
    assert_eq!(
        map.map_vertex(other.vertex(0).unwrap()),
        Err(MapError::WrongQuiv)
    );
    assert!(matches!(
        map.then(&QuivMap::identity(&other)),
        Err(MapError::WrongQuiv)
    ));
}

#[test]
fn paths_refuse_bad_words_ranges_endpoints_and_budgets() {
    let q = Quiv::new([(), (), ()], [Incidence::new(0, 1), Incidence::new(1, 2)]).unwrap();
    assert_eq!(
        q.path::<2>(usize::MAX, &[]),
        Err(PathError::VertexOutOfBounds {
            vertex: usize::MAX,
            vertices: 3
        })
    );
    assert_eq!(
        q.path::<2>(0, &[2]),
        Err(PathError::ArrowOutOfBounds {
            position: 0,
            arrow: 2,
            arrows: 2
        })
    );
    assert_eq!(
        q.path::<2>(0, &[1]),
        Err(PathError::Disconnected {
            position: 0,
            expected: 0,
            actual: 1
        })
    );
    assert_eq!(
        q.path::<2>(0, &[0, 0]),
        Err(PathError::Disconnected {
            position: 1,
            expected: 1,
            actual: 0
        })
    );
    assert_eq!(
        q.path::<1>(0, &[0, 1]),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    assert_eq!(
        q.arrow(0).unwrap().path::<0>(),
        Err(PathError::Capacity {
            needed: 1,
            capacity: 0
        })
    );
    let f = q.path::<1>(0, &[0]).unwrap();
    let g = q.path::<1>(1, &[1]).unwrap();
    assert_eq!(
        f.then(&g),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    assert_eq!(
        f.then(&f),
        Err(PathError::NotComposable {
            target: 1,
            source: 0
        })
    );
    let composite = f.then_with_capacity::<2>(&g).unwrap();
    assert_eq!(composite.arrow_indices(), &[0, 1]);
    assert_eq!(
        composite.with_capacity::<1>(),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    assert_eq!(composite, composite.with_capacity::<4>().unwrap());
    assert_eq!(composite.subpath(1, 1).unwrap(), g.source().identity::<2>());
    assert_eq!(composite.subpath(2, 2).unwrap(), g.target().identity::<2>());
    for (start, end) in [(2, 1), (0, 3), (usize::MAX, usize::MAX)] {
        assert_eq!(
            composite.subpath(start, end),
            Err(PathError::InvalidRange {
                start,
                end,
                length: 2
            })
        );
    }
    assert_eq!(f.arrow_indices(), &[0]);
    assert_eq!(g.arrow_indices(), &[1]);
}

fn words<T, const V: usize, const A: usize, const CAP: usize>(
    q: &Quiv<T, V, A>,
    max_len: usize,
) -> Vec<Path<'_, T, V, A, CAP>> {
    let mut paths = Vec::new();
    for length in 0..=max_len {
        for mut code in 0..A.pow(length as u32) {
            let mut word = vec![0; length];
            for arrow in &mut word {
                *arrow = code % A;
                code /= A;
            }
            for source in 0..V {
                if let Ok(path) = q.path::<CAP>(source, &word) {
                    paths.push(path);
                }
            }
        }
    }
    paths
}

#[test]
fn free_path_units_associativity_and_exact_word_composition_on_small_domains() {
    let q = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 0),
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 0),
        ],
    )
    .unwrap();
    let paths = words::<_, 2, 4, 6>(&q, 2);
    for p in &paths {
        assert_eq!(p.source().identity::<6>().then(p), Ok(*p));
        assert_eq!(p.then(&p.target().identity()), Ok(*p));
        for r in &paths {
            if p.target() != r.source() {
                continue;
            }
            let pr = p.then(r).unwrap();
            let expected: Vec<_> = p
                .arrow_indices()
                .iter()
                .chain(r.arrow_indices())
                .copied()
                .collect();
            assert_eq!(pr.arrow_indices(), expected);
            assert_eq!(pr.source(), p.source());
            assert_eq!(pr.target(), r.target());
            for s in &paths {
                if r.target() == s.source() {
                    assert_eq!(pr.then(s).unwrap(), p.then(&r.then(s).unwrap()).unwrap());
                }
            }
        }
    }
}

#[test]
fn one_loop_has_distinct_admitted_powers_and_no_bound_closed_under_composition() {
    let q = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    for length in 0..=8 {
        let power = q.path::<8>(0, &vec![0; length]).unwrap();
        assert_eq!(power.len(), length);
        for shorter in 0..length {
            assert_ne!(power, q.path::<8>(0, &vec![0; shorter]).unwrap());
        }
    }
    let arrow = q.path::<1>(0, &[0]).unwrap();
    assert_eq!(
        arrow.then(&arrow),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    // Each is an admitted 1-simplex, but together they need total budget 2.
    assert_eq!(Nerve::new(arrow, [0, 1]).unwrap().dimension(), 1);
    assert!(q.path::<1>(0, &[0, 0]).is_err());
    let full = arrow.then_with_capacity::<2>(&arrow).unwrap();
    assert_eq!(Nerve::new(full, [0, 1, 2]).unwrap().dimension(), 2);
}

#[test]
fn quiver_maps_check_both_incidence_squares_and_allow_arrow_collapse() {
    let source = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let target = Quiv::new(["X", "Y"], [Incidence::new(0, 1), Incidence::new(1, 1)]).unwrap();
    assert!(matches!(
        QuivMap::new(&source, &target, [0, 2], [0, 0, 1]),
        Err(MapError::VertexImageOutOfBounds {
            vertex: 1,
            image: 2
        })
    ));
    assert!(matches!(
        QuivMap::new(&source, &target, [0, 1], [2, 0, 1]),
        Err(MapError::ArrowImageOutOfBounds { arrow: 0, image: 2 })
    ));
    for (objects, arrows) in [
        ([1, 0], [0, 0, 1]),
        ([0, 1], [1, 0, 1]),
        ([0, 1], [0, 0, 0]),
    ] {
        assert!(matches!(
            QuivMap::new(&source, &target, objects, arrows),
            Err(MapError::Incidence { .. })
        ));
    }
    let map = QuivMap::new(&source, &target, [0, 1], [0, 0, 1]).unwrap();
    let f = source.arrow(0).unwrap();
    let g = source.arrow(1).unwrap();
    assert_ne!(f, g);
    assert_eq!(map.map_arrow(f), map.map_arrow(g));
    assert_eq!(
        map.map_path(&f.path::<3>().unwrap()),
        map.map_path(&g.path::<3>().unwrap())
    );
    assert_eq!(
        map.map_vertex(f.source()).unwrap(),
        target.vertex(0).unwrap()
    );
    let collapsed = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    let collapse = QuivMap::new(&source, &collapsed, [0, 0], [0, 0, 0]).unwrap();
    assert_ne!(f.source(), f.target());
    assert_eq!(
        collapse.map_vertex(f.source()),
        collapse.map_vertex(f.target())
    );
    let mapped_loop = collapse.map_path(&f.path::<3>().unwrap()).unwrap();
    assert_eq!(mapped_loop.source(), mapped_loop.target());
    assert_eq!(mapped_loop.len(), 1);
    assert!(!mapped_loop.is_empty());
    let foreign = Quiv::new([(), ()], *source.incidences()).unwrap();
    assert_eq!(
        map.map_arrow(foreign.arrow(0).unwrap()),
        Err(MapError::WrongQuiv)
    );
}

#[test]
fn path_extension_preserves_units_composition_and_map_composition() {
    let q = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let r = Quiv::new([(), ()], [Incidence::new(0, 1), Incidence::new(1, 1)]).unwrap();
    let s = Quiv::new([(), ()], [Incidence::new(1, 0), Incidence::new(0, 0)]).unwrap();
    let m = QuivMap::new(&q, &r, [0, 1], [0, 0, 1]).unwrap();
    let n = QuivMap::new(&r, &s, [1, 0], [0, 1]).unwrap();
    let mn = m.then(&n).unwrap();
    let left_unit = QuivMap::identity(&q).then(&m).unwrap();
    let right_unit = m.then(&QuivMap::identity(&r)).unwrap();
    let paths = words::<_, 2, 3, 6>(&q, 3);
    for p in &paths {
        let mapped = m.map_path(p).unwrap();
        assert_eq!(mapped.len(), p.len());
        assert_eq!(left_unit.map_path(p), Ok(mapped));
        assert_eq!(right_unit.map_path(p), Ok(mapped));
        assert_eq!(mn.map_path(p), n.map_path(&mapped));
        assert_eq!(
            m.map_path(&p.source().identity::<6>()),
            Ok(mapped.source().identity())
        );
        for r in &paths {
            if p.target() == r.source() {
                assert_eq!(
                    m.map_path(&p.then(r).unwrap()),
                    Ok(mapped.then(&m.map_path(r).unwrap()).unwrap())
                );
            }
        }
    }
}

#[test]
fn nerve_counts_morphisms_and_reindexing_implements_faces_and_degeneracies() {
    let q = Quiv::new([(), (), ()], [Incidence::new(0, 1), Incidence::new(1, 2)]).unwrap();
    let p = q.path::<2>(0, &[0, 1]).unwrap();
    let spine = Nerve::new(p, [0, 1, 2]).unwrap();
    assert_eq!(spine.dimension(), 2);
    let inner = spine.reindex(SimplexMap::<2, 3>::coface(1).unwrap());
    assert_eq!(inner.dimension(), 1);
    assert_eq!(inner.morphism(0), Some(p));
    assert_eq!(inner.path().len(), 2);
    let first = spine.reindex(SimplexMap::<2, 3>::coface(0).unwrap());
    assert_eq!(first.path().arrow_indices(), &[1]);
    assert_eq!(first.vertex(0), q.vertex(1));
    let last = spine.reindex(SimplexMap::<2, 3>::coface(2).unwrap());
    assert_eq!(last.path().arrow_indices(), &[0]);
    let degenerate = inner.reindex(SimplexMap::<3, 2>::codegeneracy(0).unwrap());
    assert_eq!(degenerate.cuts(), &[0, 0, 2]);
    assert_eq!(degenerate.morphism(0), Some(p.source().identity()));
    assert_eq!(degenerate.morphism(1), Some(p));
    assert!(degenerate.is_degenerate());
    assert!(spine.vertex(3).is_none());
    assert!(spine.morphism(2).is_none());
    assert!(spine.morphism(usize::MAX).is_none());
}

#[test]
fn repeated_objects_do_not_make_a_nonempty_loop_degenerate() {
    let q = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    let p = q.path::<1>(0, &[0]).unwrap();
    let loop_simplex = Nerve::new(p, [0, 1]).unwrap();
    assert_eq!(loop_simplex.vertex(0), loop_simplex.vertex(1));
    assert!(!loop_simplex.is_degenerate());
    let identity = Nerve::new(p.source().identity::<1>(), [0, 0]).unwrap();
    assert!(identity.is_degenerate());
    assert_ne!(loop_simplex, identity);
    let inserted = loop_simplex.reindex(SimplexMap::<3, 2>::codegeneracy(1).unwrap());
    assert_eq!(inserted.cuts(), &[0, 1, 1]);
    assert_eq!(inserted.morphism(0), Some(p));
    assert!(inserted.morphism(1).unwrap().is_empty());
}

#[test]
fn nerve_refuses_empty_and_invalid_subdivisions_and_accepts_zero_budget_identities() {
    let q = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    let id = q.path::<0>(0, &[]).unwrap();
    assert_eq!(Nerve::new(id, []), Err(NerveError::Empty));
    let identity_spine = Nerve::new(id, [0, 0, 0, 0]).unwrap();
    assert_eq!(identity_spine.dimension(), 3);
    assert!(identity_spine.is_degenerate());
    for index in 0..3 {
        assert_eq!(identity_spine.morphism(index), Some(id));
    }
    let point = Nerve::new(id, [0]).unwrap();
    assert_eq!(point.dimension(), 0);
    assert!(!point.is_degenerate());
    assert_eq!(point.morphism(0), None);
    let p = q.path::<3>(0, &[0, 0]).unwrap();
    assert_eq!(
        Nerve::new(p, [0, 3, 2]),
        Err(NerveError::CutOutOfBounds {
            position: 1,
            cut: 3,
            length: 2
        })
    );
    assert_eq!(
        Nerve::new(p, [0, 2, 1, 2]),
        Err(NerveError::NotMonotone { position: 2 })
    );
    for cuts in [[1, 2], [0, 1]] {
        assert_eq!(
            Nerve::new(p, cuts),
            Err(NerveError::IncompleteSpine {
                first: cuts[0],
                last: cuts[1],
                length: 2
            })
        );
    }
    assert!(Nerve::new(p, [0]).is_err());
}

fn maps<const S: usize, const T: usize>() -> Vec<SimplexMap<S, T>> {
    (0..T.pow(S as u32))
        .filter_map(|mut code| {
            let images = core::array::from_fn(|_| {
                let image = code % T;
                code /= T;
                image
            });
            SimplexMap::new(images).ok()
        })
        .collect()
}

#[test]
fn total_nerve_action_identity_composition_and_budget_on_all_small_monotone_maps() {
    let q = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 0),
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 0),
        ],
    )
    .unwrap();
    let maps_a = maps::<3, 4>();
    let maps_b = maps::<2, 3>();
    for p in words::<_, 2, 4, 3>(&q, 3) {
        for i in 0..=p.len() {
            for j in i..=p.len() {
                let spine = Nerve::new(p, [0, i, j, p.len()]).unwrap();
                assert_eq!(spine.reindex(SimplexMap::identity().unwrap()), spine);
                for &a in &maps_a {
                    let reindexed = spine.reindex(a);
                    assert!(reindexed.path().len() <= spine.path().len());
                    for &b in &maps_b {
                        assert_eq!(reindexed.reindex(b), spine.reindex(b.then(a)));
                    }
                }
            }
        }
    }
    let id = q.path::<0>(1, &[]).unwrap();
    let spine = Nerve::new(id, [0; 4]).unwrap();
    for &a in &maps_a {
        for &b in &maps_b {
            assert_eq!(spine.reindex(a).reindex(b), spine.reindex(b.then(a)));
        }
    }
}

#[test]
fn nerve_mapping_commutes_with_simplex_action() {
    let q = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let r = Quiv::new([(), ()], [Incidence::new(0, 1), Incidence::new(1, 1)]).unwrap();
    let m = QuivMap::new(&q, &r, [0, 1], [0, 0, 1]).unwrap();
    for p in words::<_, 2, 3, 3>(&q, 3) {
        for i in 0..=p.len() {
            let spine = Nerve::new(p, [0, i, p.len()]).unwrap();
            for a in maps::<4, 3>() {
                assert_eq!(
                    m.map_nerve(&spine.reindex(a)),
                    Ok(m.map_nerve(&spine).unwrap().reindex(a))
                );
            }
        }
    }
    let foreign = Quiv::new([(), ()], *q.incidences()).unwrap();
    let nerve = Nerve::new(foreign.path::<3>(0, &[0]).unwrap(), [0, 1]).unwrap();
    assert_eq!(m.map_nerve(&nerve), Err(MapError::WrongQuiv));
}

#[test]
fn square_free_paths_remain_distinct_when_the_poset_nerve_forgets_the_route() {
    let q = Quiv::new(
        [[false, false], [true, false], [false, true], [true, true]],
        [
            Incidence::new(0, 1),
            Incidence::new(1, 3),
            Incidence::new(0, 2),
            Incidence::new(2, 3),
        ],
    )
    .unwrap();
    let upper = Nerve::new(q.path::<2>(0, &[0, 1]).unwrap(), [0, 1, 2]).unwrap();
    let lower = Nerve::new(q.path::<2>(0, &[2, 3]).unwrap(), [0, 1, 2]).unwrap();
    assert_eq!(upper.vertex(0), lower.vertex(0));
    assert_eq!(upper.vertex(2), lower.vertex(2));
    assert_ne!(upper.path(), lower.path());
    let upper_poset =
        CubeSimplex::<3, 2>::new(core::array::from_fn(|i| *upper.vertex(i).unwrap().label()))
            .unwrap();
    let lower_poset =
        CubeSimplex::<3, 2>::new(core::array::from_fn(|i| *lower.vertex(i).unwrap().label()))
            .unwrap();
    let inner = SimplexMap::<2, 3>::coface(1).unwrap();
    assert_ne!(upper.reindex(inner), lower.reindex(inner));
    // The poset has one arrow per comparable endpoint pair. Its interpretation
    // identifies composites, but no such relation was imposed on the quiver.
    assert_eq!(upper_poset.reindex(inner), lower_poset.reindex(inner));
}

#[test]
fn typed_path_traversal_retains_order_slots_and_exact_carrier() {
    let q = Quiv::new(
        [(), ()],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let path = q.path::<4>(0, &[1, 2, 2]).unwrap();
    let mut arrows = path.arrows();
    assert_eq!(arrows.len(), 3);
    assert_eq!(arrows.next(), q.arrow(1));
    assert_eq!(arrows.len(), 2);
    assert_eq!(arrows.next_back(), q.arrow(2));
    assert_eq!(arrows.len(), 1);
    let last = arrows.next().unwrap();
    assert!(core::ptr::eq(last.quiv(), &q));
    assert_eq!(last.source(), q.vertex(1).unwrap());
    assert_eq!(last.target(), q.vertex(1).unwrap());
    assert_eq!(arrows.len(), 0);
    assert!(arrows.next().is_none());
    assert!(arrows.next_back().is_none());
    assert_eq!(q.vertex(1).unwrap().identity::<0>().arrows().len(), 0);
}
