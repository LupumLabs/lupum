//! Path-valued substitution laws, incidence boundaries, and total-word budgets.
use affectus::SimplexMap;
use potentia::{
    ImageError, Incidence, MapError, Nerve, PathError, PathMap, PathMapError, Quiv, QuivMap,
    WordSubstitution,
};

fn words(alphabet: usize, maximum: usize) -> Vec<Vec<usize>> {
    let mut all = vec![vec![]];
    let mut frontier = vec![vec![]];
    for _ in 0..maximum {
        let mut next = vec![];
        for prefix in &frontier {
            for arrow in 0..alphabet {
                let mut word = prefix.clone();
                word.push(arrow);
                next.push(word);
            }
        }
        all.extend(next.iter().cloned());
        frontier = next;
    }
    all
}

#[test]
fn substitution_uses_only_declared_prefixes_and_preserves_occurrences() {
    let substitution = WordSubstitution::new([[1, 0, 999], [999; 3]], [2, 0]).unwrap();
    let word = substitution.expand::<6>(&[0, 1, 0, 0]).unwrap();
    assert_eq!(word.arrow_indices(), &[1, 0, 1, 0, 1, 0]);
    assert_eq!(word.len(), 6);
    assert!(!word.is_empty());
    assert_eq!(word, substitution.expand::<20>(&[0, 0, 0]).unwrap());
    assert_eq!(substitution.image(0), Some(&[1, 0][..]));
    assert_eq!(substitution.image(1), Some(&[][..]));
    assert_eq!(substitution.image(2), None);
    assert!(substitution.expand::<0>(&[1, 1, 1]).unwrap().is_empty());
    assert_eq!(
        substitution.expand::<5>(&[0, 0, 0]),
        Err(PathError::Capacity {
            needed: 6,
            capacity: 5
        })
    );
    // A bad later occurrence precedes output-capacity refusal.
    assert_eq!(
        substitution.expand::<0>(&[0, 0, 2]),
        Err(PathError::ArrowOutOfBounds {
            position: 2,
            arrow: 2,
            arrows: 2
        })
    );
    assert_eq!(
        WordSubstitution::new([[0; 1]; 2], [2, 3]).unwrap_err(),
        ImageError {
            arrow: 0,
            source: PathError::Capacity {
                needed: 2,
                capacity: 1
            },
        }
    );
    assert_eq!(
        WordSubstitution::<2, 1>::from_words([&[], &[0, 0]]).unwrap_err(),
        ImageError {
            arrow: 1,
            source: PathError::Capacity {
                needed: 2,
                capacity: 1
            },
        }
    );
    let empty = WordSubstitution::<0, 0>::new([], []).unwrap();
    assert!(empty.expand::<0>(&[]).unwrap().is_empty());
    assert_eq!(
        empty.expand::<0>(&[0]),
        Err(PathError::ArrowOutOfBounds {
            position: 0,
            arrow: 0,
            arrows: 0
        })
    );
}

#[test]
fn expanded_words_agree_with_flat_map_and_append_for_all_small_images() {
    let images = words(2, 2);
    let inputs = words(2, 3);
    for first in &images {
        for second in &images {
            let substitution = WordSubstitution::<2, 2>::from_words([first, second]).unwrap();
            for input in &inputs {
                let expected: Vec<_> = input
                    .iter()
                    .flat_map(|&i| [&first[..], &second[..]][i])
                    .copied()
                    .collect();
                assert_eq!(substitution.expanded_len(input), Ok(expected.len()));
                assert_eq!(
                    substitution.expand::<6>(input).unwrap().arrow_indices(),
                    expected
                );
                match substitution.expand::<2>(input) {
                    Ok(actual) => assert_eq!(actual.arrow_indices(), expected),
                    Err(error) => assert_eq!(
                        error,
                        PathError::Capacity {
                            needed: expected.len(),
                            capacity: 2
                        }
                    ),
                }
                for split in 0..=input.len() {
                    let left = substitution.expand::<6>(&input[..split]).unwrap();
                    let right = substitution.expand::<6>(&input[split..]).unwrap();
                    assert_eq!(
                        [left.arrow_indices(), right.arrow_indices()].concat(),
                        expected
                    );
                }
            }
        }
    }
}

#[test]
fn identities_and_composites_are_valid_generator_images() {
    let source = Quiv::new(
        ["a", "b", "c"],
        [
            Incidence::new(0, 1),
            Incidence::new(1, 2),
            Incidence::new(0, 2),
        ],
    )
    .unwrap();
    let target = Quiv::new(
        ["x", "y", "z"],
        [
            Incidence::new(0, 1),
            Incidence::new(1, 2),
            Incidence::new(0, 2),
        ],
    )
    .unwrap();
    let map = PathMap::<_, _, 3, 3, 3, 3, 2>::from_words(
        &source,
        &target,
        [0, 0, 2],
        [&[], &[0, 1], &[2]],
    )
    .unwrap();
    assert!(core::ptr::eq(map.source(), &source));
    assert!(core::ptr::eq(map.target(), &target));
    assert_eq!(map.vertex_images(), &[0, 0, 2]);
    assert_eq!(map.substitution().image(1), Some(&[0, 1][..]));
    assert_eq!(
        map.image(0).unwrap(),
        target.vertex(0).unwrap().identity::<0>()
    );
    assert_eq!(map.image(1).unwrap().arrow_indices(), &[0, 1]);
    assert!(map.image(3).is_none());
    let route = map.map_word::<2, 2>(0, &[0, 1]).unwrap();
    let direct = map.map_word::<1, 2>(0, &[2]).unwrap();
    assert_eq!(route.source(), direct.source());
    assert_eq!(route.target(), direct.target());
    assert_ne!(route, direct);
    assert_eq!(map.map_word::<0, 0>(1, &[]).unwrap().source().index(), 0);
    assert_eq!(map.map_word::<1, 0>(0, &[0]).unwrap().arrow_indices(), &[]);
    assert_eq!(
        map.map_word::<2, 1>(0, &[0, 1]),
        Err(PathMapError::Expansion(PathError::Capacity {
            needed: 2,
            capacity: 1
        }))
    );
}

#[test]
fn image_admission_checks_both_endpoints_and_complete_incidence() {
    let source = Quiv::new([(), ()], [Incidence::new(0, 1)]).unwrap();
    let target = Quiv::new([(), (), ()], [Incidence::new(0, 1), Incidence::new(1, 2)]).unwrap();
    type Map<'a> = PathMap<'a, (), (), 2, 1, 3, 2, 2>;
    assert!(matches!(
        Map::from_words(&source, &target, [0, 3], [&[99]]),
        Err(PathMapError::Map(MapError::VertexImageOutOfBounds {
            vertex: 1,
            image: 3
        }))
    ));
    assert!(matches!(
        Map::from_words(&source, &target, [0, 2], [&[2]]),
        Err(PathMapError::ImagePath {
            arrow: 0,
            source: PathError::ArrowOutOfBounds {
                position: 0,
                arrow: 2,
                arrows: 2
            }
        })
    ));
    assert!(matches!(
        Map::from_words(&source, &target, [0, 2], [&[1]]),
        Err(PathMapError::ImagePath {
            arrow: 0,
            source: PathError::Disconnected {
                position: 0,
                expected: 0,
                actual: 1
            }
        })
    ));
    assert!(matches!(
        Map::from_words(&source, &target, [0, 2], [&[0]]),
        Err(PathMapError::ImageTarget {
            arrow: 0,
            expected: 2,
            actual: 1
        })
    ));
    assert!(matches!(
        Map::from_words(&source, &target, [0, 1], [&[]]),
        Err(PathMapError::ImageTarget {
            arrow: 0,
            expected: 1,
            actual: 0
        })
    ));
    let map = Map::from_words(&source, &target, [0, 2], [&[0, 1]]).unwrap();
    assert_eq!(
        map.map_word::<0, 0>(0, &[0]),
        Err(PathMapError::SourcePath(PathError::Capacity {
            needed: 1,
            capacity: 0
        }))
    );
    assert_eq!(
        map.map_word::<1, 0>(1, &[0]),
        Err(PathMapError::SourcePath(PathError::Disconnected {
            position: 0,
            expected: 1,
            actual: 0
        }))
    );
    let foreign = Quiv::new([(), ()], [Incidence::new(0, 1)]).unwrap();
    assert_eq!(
        map.map_path::<1, 0>(&foreign.path::<1>(0, &[0]).unwrap()),
        Err(PathMapError::Map(MapError::WrongQuiv))
    );
    let foreign_target = Quiv::new([(), (), ()], *target.incidences()).unwrap();
    assert!(matches!(
        map.then::<_, 3, 2, 1, 2>(&PathMap::identity(&foreign_target)),
        Err(PathMapError::Map(MapError::WrongQuiv))
    ));
    // Foreign refusal precedes the otherwise insufficient image capacity.
    assert!(matches!(
        map.then::<_, 3, 2, 1, 0>(&PathMap::identity(&foreign_target)),
        Err(PathMapError::Map(MapError::WrongQuiv))
    ));
}

#[test]
fn map_units_composition_and_associativity_allow_erasure_and_expansion() {
    let quiver = Quiv::new([()], [Incidence::new(0, 0); 2]).unwrap();
    type Map<'a, const I: usize> = PathMap<'a, (), (), 1, 2, 1, 2, I>;
    let candidates: [&[usize]; 4] = [&[], &[0], &[1], &[1, 0]];
    let inputs = words(2, 3);
    for first in candidates {
        for second in candidates {
            let map = Map::<2>::from_words(&quiver, &quiver, [0], [first, second]).unwrap();
            let left: Map<2> = PathMap::identity(&quiver).then(&map).unwrap();
            let right: Map<2> = map.then(&PathMap::identity(&quiver)).unwrap();
            for input in &inputs {
                let image = map.map_word::<3, 6>(0, input).unwrap();
                assert_eq!(left.map_word::<3, 6>(0, input), Ok(image));
                assert_eq!(right.map_word::<3, 6>(0, input), Ok(image));
                for split in 0..=input.len() {
                    let before = map.map_word::<3, 6>(0, &input[..split]).unwrap();
                    let after = map.map_word::<3, 6>(0, &input[split..]).unwrap();
                    assert_eq!(before.then(&after), Ok(image));
                }
            }
            for third in candidates {
                let next = Map::<2>::from_words(&quiver, &quiver, [0], [third, first]).unwrap();
                let last = Map::<2>::from_words(&quiver, &quiver, [0], [second, third]).unwrap();
                let composed: Map<4> = map.then(&next).unwrap();
                let lhs: Map<8> = composed.then(&last).unwrap();
                let tail: Map<4> = next.then(&last).unwrap();
                let rhs: Map<8> = map.then(&tail).unwrap();
                for input in &inputs {
                    let image = map.map_word::<3, 6>(0, input).unwrap();
                    assert_eq!(
                        composed.map_word::<3, 12>(0, input),
                        next.map_path::<6, 12>(&image)
                    );
                    assert_eq!(
                        lhs.map_word::<3, 24>(0, input),
                        rhs.map_word::<3, 24>(0, input)
                    );
                }
            }
        }
    }
    let doubled = Map::<2>::from_words(&quiver, &quiver, [0], [&[0, 0], &[1, 1]]).unwrap();
    assert!(matches!(
        doubled.then::<_, 1, 2, 2, 3>(&doubled),
        Err(PathMapError::ImagePath {
            arrow: 0,
            source: PathError::Capacity {
                needed: 4,
                capacity: 3
            }
        })
    ));
}

#[test]
fn nerve_substitution_reindexes_expanded_cuts_and_preserves_naturality() {
    let quiver = Quiv::new([()], [Incidence::new(0, 0); 2]).unwrap();
    let map =
        PathMap::<_, _, 1, 2, 1, 2, 2>::from_words(&quiver, &quiver, [0], [&[], &[1, 0]]).unwrap();
    for word in words(2, 3) {
        let path = quiver.path::<3>(0, &word).unwrap();
        for first in 0..=word.len() {
            for second in first..=word.len() {
                let nerve = Nerve::new(path, [0, first, second, word.len()]).unwrap();
                let image = map.map_nerve::<4, 3, 6>(&nerve).unwrap();
                for x in 0..4 {
                    for y in x..4 {
                        for z in y..4 {
                            let index = SimplexMap::<3, 4>::new([x, y, z]).unwrap();
                            assert_eq!(
                                map.map_nerve::<3, 3, 6>(&nerve.reindex(index)).unwrap(),
                                image.reindex(index)
                            );
                        }
                    }
                }
            }
        }
    }
    let nerve = Nerve::new(quiver.path::<3>(0, &[0, 1, 0]).unwrap(), [0, 1, 2, 3]).unwrap();
    let image = map.map_nerve::<4, 3, 2>(&nerve).unwrap();
    assert_eq!(image.cuts(), &[0, 0, 2, 2]);
    assert!(image.is_degenerate());
    assert!(!nerve.is_degenerate());
    assert_eq!(
        map.map_nerve::<4, 3, 1>(&nerve),
        Err(PathMapError::Expansion(PathError::Capacity {
            needed: 2,
            capacity: 1
        }))
    );
}

fn nonuniform_nerve_carriers() -> (Quiv<(), 4, 3>, Quiv<(), 4, 3>) {
    let carrier = || {
        Quiv::new(
            [(); 4],
            [
                Incidence::new(0, 1),
                Incidence::new(1, 2),
                Incidence::new(2, 3),
            ],
        )
        .unwrap()
    };
    (carrier(), carrier())
}

fn nonuniform_nerve_map<'q>(
    source: &'q Quiv<(), 4, 3>,
    target: &'q Quiv<(), 4, 3>,
) -> PathMap<'q, (), (), 4, 3, 4, 3, 2> {
    PathMap::from_words(source, target, [0, 2, 2, 3], [&[0, 1], &[], &[2]]).unwrap()
}

#[test]
fn foreign_owner_before_capacity() {
    let carriers: Box<[Quiv<(), 1, 1>; 2]> = Box::new(core::array::from_fn(|_| {
        Quiv::new([()], [Incidence::new(0, 0)]).unwrap()
    }));
    let map =
        PathMap::<_, _, 1, 1, 1, 1, 2>::from_words(&carriers[0], &carriers[0], [0], [&[0, 0]])
            .unwrap();
    let foreign = Nerve::new(carriers[1].path::<1>(0, &[0]).unwrap(), [0, 1]).unwrap();
    assert_eq!(
        map.map_nerve::<2, 1, 0>(&foreign),
        Err(PathMapError::Map(MapError::WrongQuiv))
    );
    let local = Nerve::new(carriers[0].path::<1>(0, &[0]).unwrap(), [0, 1]).unwrap();
    assert_eq!(
        map.map_nerve::<2, 1, 0>(&local),
        Err(PathMapError::Expansion(PathError::Capacity {
            needed: 2,
            capacity: 0
        }))
    );
}

#[test]
fn zero_capacity_all_zero_cuts() {
    let source = Quiv::<(), 2, 0>::new([(); 2], []).unwrap();
    let target = Quiv::<(), 2, 0>::new([(); 2], []).unwrap();
    let map = PathMap::<_, _, 2, 0, 2, 0, 0>::from_words(&source, &target, [1, 0], []).unwrap();
    let nerve = Nerve::new(source.path::<0>(1, &[]).unwrap(), [0; 4]).unwrap();
    let output = map.map_nerve::<4, 0, 0>(&nerve).unwrap();
    assert_eq!(output.cuts(), &[0; 4]);
    assert_eq!(output.path(), &target.path::<0>(0, &[]).unwrap());
    assert!(core::ptr::eq(output.path().quiv(), &target));
}

#[test]
fn erasure_introduces_repeated_cuts() {
    let source = Quiv::new([(); 2], [Incidence::new(0, 1)]).unwrap();
    let target = Quiv::<(), 1, 0>::new([()], []).unwrap();
    let map = PathMap::<_, _, 2, 1, 1, 0, 0>::from_words(&source, &target, [0, 0], [&[]]).unwrap();
    let nerve = Nerve::new(source.path::<1>(0, &[0]).unwrap(), [0, 1]).unwrap();
    assert!(!nerve.is_degenerate());
    let output = map.map_nerve::<2, 1, 0>(&nerve).unwrap();
    assert_eq!(output.cuts(), &[0, 0]);
    assert_eq!(output.path(), &target.path::<0>(0, &[]).unwrap());
    assert!(output.is_degenerate());
}

#[test]
fn nonuniform_expansion_prefix_offsets() {
    let (source, target) = nonuniform_nerve_carriers();
    let map = nonuniform_nerve_map(&source, &target);
    let nerve = Nerve::new(source.path::<3>(0, &[0, 1, 2]).unwrap(), [0, 1, 2, 3]).unwrap();
    let output = map.map_nerve::<4, 3, 3>(&nerve).unwrap();
    assert_eq!(output.cuts(), &[0, 2, 2, 3]);
    assert_eq!(output.path().arrow_indices(), &[0, 1, 2]);
    assert_eq!(output.path().source().index(), 0);
    assert_eq!(output.path().target().index(), 3);
    assert!(core::ptr::eq(output.path().quiv(), &target));
}

#[test]
fn outer_face_subtracts_expanded_begin() {
    let (source, target) = nonuniform_nerve_carriers();
    let map = nonuniform_nerve_map(&source, &target);
    let nerve = Nerve::new(source.path::<3>(0, &[0, 1, 2]).unwrap(), [0, 1, 2, 3]).unwrap();
    let face = SimplexMap::<3, 4>::new([1, 2, 3]).unwrap();
    let mapped = map.map_nerve::<4, 3, 3>(&nerve).unwrap();
    let selected = map.map_nerve::<3, 3, 3>(&nerve.reindex(face)).unwrap();
    assert_eq!(selected, mapped.reindex(face));
    assert_eq!(selected.cuts(), &[0, 0, 1]);
    assert_eq!(selected.path().arrow_indices(), &[2]);
    assert_eq!(selected.path().source().index(), 2);
    assert_eq!(selected.path().target().index(), 3);
}

#[test]
fn image_padding_ignored() {
    let source = Quiv::new([()], [Incidence::new(0, 0); 2]).unwrap();
    let target = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    let substitution =
        WordSubstitution::new([[0, usize::MAX, usize::MAX], [usize::MAX; 3]], [1, 0]).unwrap();
    let map = PathMap::<_, _, 1, 2, 1, 1, 3>::new(&source, &target, [0], substitution).unwrap();
    let nerve = Nerve::new(source.path::<3>(0, &[0, 1, 0]).unwrap(), [0, 1, 2, 3]).unwrap();
    let output = map.map_nerve::<4, 3, 2>(&nerve).unwrap();
    assert_eq!(output.path().arrow_indices(), &[0, 0]);
    assert_eq!(output.cuts(), &[0, 1, 1, 2]);
}

#[test]
fn aggregate_refuses_selected_interval_fits() {
    let (source, target) = nonuniform_nerve_carriers();
    let map = nonuniform_nerve_map(&source, &target);
    let nerve = Nerve::new(source.path::<3>(0, &[0, 1, 2]).unwrap(), [0, 1, 2, 3]).unwrap();
    assert_eq!(
        map.map_nerve::<4, 3, 1>(&nerve),
        Err(PathMapError::Expansion(PathError::Capacity {
            needed: 3,
            capacity: 1
        }))
    );
    let selected = nerve.reindex(SimplexMap::<2, 4>::new([2, 3]).unwrap());
    let output = map.map_nerve::<2, 3, 1>(&selected).unwrap();
    assert_eq!(output.path().arrow_indices(), &[2]);
    assert_eq!(output.cuts(), &[0, 1]);
    assert_eq!(output.path().source().index(), 2);
    assert_eq!(output.path().target().index(), 3);
}

#[test]
fn empty_discrete_and_nonclone_labelled_maps_remain_valid() {
    struct Label;
    let empty = Quiv::<Label, 0, 0>::new([], []).unwrap();
    let identity = PathMap::identity(&empty);
    assert!(identity.image(0).is_none());
    let source = Quiv::new([Label, Label], []).unwrap();
    let target = Quiv::new([Label], []).unwrap();
    let map = PathMap::<_, _, 2, 0, 1, 0, 0>::from_words(&source, &target, [0, 0], []).unwrap();
    assert_eq!(
        map.map_word::<0, 0>(1, &[]).unwrap(),
        target.path::<0>(0, &[]).unwrap()
    );
    let nerve = Nerve::new(source.path::<0>(1, &[]).unwrap(), [0; 4]).unwrap();
    assert_eq!(map.map_nerve::<4, 0, 0>(&nerve).unwrap().cuts(), &[0; 4]);
}

#[test]
fn generator_maps_embed_as_singleton_path_maps() {
    let source = Quiv::new([(), ()], [Incidence::new(0, 1), Incidence::new(1, 1)]).unwrap();
    let target = Quiv::new([()], [Incidence::new(0, 0)]).unwrap();
    let map = QuivMap::new(&source, &target, [0, 0], [0, 0]).unwrap();
    let paths = map.to_path_map();
    let path = source.path::<3>(0, &[0, 1, 1]).unwrap();
    assert_eq!(
        map.map_path(&path).unwrap(),
        paths.map_path::<3, 3>(&path).unwrap()
    );
    let nerve = Nerve::new(path, [0, 1, 3]).unwrap();
    assert_eq!(
        map.map_nerve(&nerve).unwrap(),
        paths.map_nerve::<3, 3, 3>(&nerve).unwrap()
    );
}

#[test]
fn owned_composition_agrees_with_successive_expansion() {
    let candidates: [&[usize]; 4] = [&[], &[0], &[1], &[1, 0]];
    let inputs = words(2, 3);
    for first in candidates {
        for second in candidates {
            let before = WordSubstitution::<2, 2>::from_words([first, second]).unwrap();
            for third in candidates {
                for fourth in candidates {
                    let after = WordSubstitution::<2, 2>::from_words([third, fourth]).unwrap();
                    let composed: WordSubstitution<2, 4> = before.then(&after).unwrap();
                    for input in &inputs {
                        let middle = before.expand::<6>(input).unwrap();
                        assert_eq!(
                            composed.expand::<12>(input),
                            after.expand::<12>(middle.arrow_indices())
                        );
                    }
                }
            }
        }
    }
    let padded = WordSubstitution::new([[0, 999], [999, 999]], [1, 0]).unwrap();
    let erase = WordSubstitution::<1, 0>::from_words([&[]]).unwrap();
    let composed: WordSubstitution<2, 0> = padded.then(&erase).unwrap();
    assert!(composed.expand::<0>(&[0, 1, 0]).unwrap().is_empty());
    let empty = WordSubstitution::<0, 0>::new([], []).unwrap();
    let _: WordSubstitution<0, 0> = empty.then(&empty).unwrap();
}

#[test]
fn owned_composition_reports_the_first_complete_image_refusal() {
    let next = WordSubstitution::<1, 2>::from_words([&[8, 9]]).unwrap();
    let invalid = WordSubstitution::<2, 2>::from_words([&[], &[0, 1]]).unwrap();
    assert_eq!(
        invalid.then::<1, 2, 0>(&next).unwrap_err(),
        ImageError {
            arrow: 1,
            source: PathError::ArrowOutOfBounds {
                position: 1,
                arrow: 1,
                arrows: 1
            },
        }
    );
    let oversized = WordSubstitution::<2, 2>::from_words([&[0, 0], &[1]]).unwrap();
    assert_eq!(
        oversized.then::<1, 2, 3>(&next).unwrap_err(),
        ImageError {
            arrow: 0,
            source: PathError::Capacity {
                needed: 4,
                capacity: 3
            },
        }
    );
}

#[test]
fn composition_retains_nontrivial_vertex_and_path_images() {
    let source = Quiv::new([(); 3], [Incidence::new(0, 1), Incidence::new(1, 2)]).unwrap();
    let middle = Quiv::new([(); 3], [Incidence::new(2, 1), Incidence::new(1, 0)]).unwrap();
    let target = Quiv::new(
        [(); 4],
        [
            Incidence::new(1, 3),
            Incidence::new(3, 0),
            Incidence::new(0, 2),
        ],
    )
    .unwrap();
    let first =
        PathMap::<_, _, 3, 2, 3, 2, 1>::from_words(&source, &middle, [2, 1, 0], [&[0], &[1]])
            .unwrap();
    let next =
        PathMap::<_, _, 3, 2, 4, 3, 2>::from_words(&middle, &target, [2, 0, 1], [&[0, 1], &[2]])
            .unwrap();
    let composed: PathMap<'_, _, _, 3, 2, 4, 3, 2> = first.then(&next).unwrap();
    assert_eq!(composed.vertex_images(), &[1, 0, 2]);
    assert_eq!(composed.image(0).unwrap().arrow_indices(), &[0, 1]);
    assert_eq!(composed.image(1).unwrap().arrow_indices(), &[2]);
    let direct = composed.map_word::<2, 3>(0, &[0, 1]).unwrap();
    let intermediate = first.map_word::<2, 2>(0, &[0, 1]).unwrap();
    assert_eq!(next.map_path::<2, 3>(&intermediate), Ok(direct));
    assert_eq!(direct.source().index(), 1);
    assert_eq!(direct.target().index(), 2);
}

#[test]
fn composition_preserves_exact_owners_with_equal_payloads_in_one_allocation() {
    let carriers: Box<[Quiv<(), 1, 1>; 3]> = Box::new(core::array::from_fn(|_| {
        Quiv::new([()], [Incidence::new(0, 0)]).unwrap()
    }));
    for carrier in &carriers[1..] {
        assert_eq!(carrier.labels(), carriers[0].labels());
        assert_eq!(carrier.incidences(), carriers[0].incidences());
        assert!(!core::ptr::eq(carrier, &carriers[0]));
    }

    type Map<'q> = PathMap<'q, (), (), 1, 1, 1, 1, 1>;
    let first = Map::from_words(&carriers[0], &carriers[1], [0], [&[0]]).unwrap();
    let next = Map::from_words(&carriers[1], &carriers[2], [0], [&[0]]).unwrap();
    let composed: Map<'_> = first.then(&next).unwrap();
    assert!(core::ptr::eq(composed.source(), &carriers[0]));
    assert!(core::ptr::eq(composed.target(), &carriers[2]));
    assert_eq!(composed.vertex_images(), &[0]);
    assert_eq!(composed.substitution().image(0), Some(&[0][..]));
    let image = composed.image(0).unwrap();
    assert!(core::ptr::eq(image.quiv(), &carriers[2]));
    let word = composed.map_word::<2, 2>(0, &[0, 0]).unwrap();
    assert!(core::ptr::eq(word.quiv(), &carriers[2]));
    assert_eq!(word.arrow_indices(), &[0, 0]);

    let foreign = Map::from_words(&carriers[0], &carriers[2], [0], [&[0]]).unwrap();
    assert!(matches!(
        first.then::<_, 1, 1, 1, 0>(&foreign),
        Err(PathMapError::Map(MapError::WrongQuiv))
    ));
}
