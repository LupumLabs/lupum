use super::*;

#[allow(dead_code)]
#[path = "collection.rs"]
mod collection;
#[allow(dead_code)]
#[path = "continuation.rs"]
mod continuation;

fn source() -> Source<Vec<u8>> {
    Source {
        scope: 47,
        initial: vec![7, 8],
        a: vec![
            Row {
                release: 11,
                prefix: vec![1, 2, 3],
            },
            Row {
                release: 13,
                prefix: vec![1, 2, 3],
            },
        ],
        b: vec![Row {
            release: 17,
            prefix: vec![4, 5],
        }],
        c: vec![Row {
            release: 19,
            prefix: vec![6],
        }],
    }
}

fn input(scope: usize, direction: Direction, branch: Branch, index: usize) -> Address {
    let other = match direction {
        Direction::Forward => Direction::Backward,
        Direction::Backward => Direction::Forward,
    };
    Address {
        scope,
        cut: 1,
        tags: encode(other, branch, index),
    }
}

#[test]
fn both_directions_retain_the_actual_whole_record_and_restore_the_flat_path() {
    let source = source();
    for branch in [Branch::A, Branch::B, Branch::C] {
        for direction in [Direction::Forward, Direction::Backward] {
            let address = input(source.scope, direction, branch, 0);
            let original_tags = address.tags.clone();
            let result = execute(&source, direction, address, 32).unwrap();
            let actual = row(&source, branch, 0).unwrap();
            assert!(std::ptr::eq(result.prefix, &actual.prefix));
            assert_eq!(result.release, actual.release);
            assert_eq!(result.work.consumed, original_tags.len());
            assert_eq!(result.work.emitted, result.address.tags.len());
            assert_eq!(result.work.row_reads, 1);
            assert_eq!(
                result.remaining + result.work.consumed + result.work.emitted + 1,
                32
            );
            let inverse = match direction {
                Direction::Forward => Direction::Backward,
                Direction::Backward => Direction::Forward,
            };
            let restored = execute(&source, inverse, result.address, 32).unwrap();
            assert_eq!(restored.address.tags, original_tags);
            assert!(std::ptr::eq(restored.prefix, &actual.prefix));
        }
    }
}

#[test]
fn equal_packet_values_do_not_collapse_capture_indices_or_native_owners() {
    let source = source();
    let first = execute(
        &source,
        Direction::Forward,
        input(47, Direction::Forward, Branch::A, 0),
        8,
    )
    .unwrap();
    let second = execute(
        &source,
        Direction::Forward,
        input(47, Direction::Forward, Branch::A, 1),
        8,
    )
    .unwrap();
    assert_eq!(first.prefix, second.prefix);
    assert!(!std::ptr::eq(first.prefix, second.prefix));
    assert_ne!(first.address, second.address);
}

#[test]
fn cut_zero_is_valid_with_no_head_rows_and_never_reads_a_row() {
    let source: Source<Vec<u8>> = Source {
        scope: 2,
        initial: vec![31],
        a: vec![],
        b: vec![],
        c: vec![],
    };
    for direction in [Direction::Forward, Direction::Backward] {
        let selected = execute(
            &source,
            direction,
            Address {
                scope: 2,
                cut: 0,
                tags: vec![Tag::Stop],
            },
            2,
        )
        .unwrap();
        assert!(std::ptr::eq(selected.prefix, &source.initial));
        assert_eq!(
            selected.work,
            Work {
                consumed: 1,
                emitted: 1,
                row_reads: 0
            }
        );
        assert_eq!(selected.remaining, 0);
    }
}

#[test]
fn scope_profile_malformed_index_and_resource_outcomes_are_distinct() {
    let source = source();
    assert!(matches!(
        execute(
            &source,
            Direction::Forward,
            input(48, Direction::Forward, Branch::A, 0),
            32
        ),
        Err(Error::Scope)
    ));
    assert!(matches!(
        execute(
            &source,
            Direction::Forward,
            Address {
                scope: 47,
                cut: 2,
                tags: vec![Tag::Stop]
            },
            32
        ),
        Err(Error::UnsupportedCut)
    ));
    for tags in [
        vec![],
        vec![Tag::Stop],
        vec![Tag::Left, Tag::Capture(0)],
        vec![Tag::Left, Tag::Left, Tag::Capture(0), Tag::Stop, Tag::Stop],
    ] {
        assert!(matches!(
            execute(
                &source,
                Direction::Forward,
                Address {
                    scope: 47,
                    cut: 1,
                    tags
                },
                32
            ),
            Err(Error::Path)
        ));
    }
    assert!(matches!(
        execute(
            &source,
            Direction::Forward,
            input(47, Direction::Forward, Branch::A, usize::MAX),
            8
        ),
        Err(Error::Capture)
    ));
    assert!(matches!(
        execute(
            &source,
            Direction::Forward,
            input(47, Direction::Forward, Branch::B, 0),
            8
        ),
        Err(Error::Resource { needed: 9 })
    ));
    assert!(matches!(
        execute(
            &source,
            Direction::Forward,
            Address {
                scope: 47,
                cut: 0,
                tags: vec![Tag::Stop]
            },
            1
        ),
        Err(Error::Resource { needed: 2 })
    ));
}

#[test]
fn unrelated_large_rows_are_not_visited_or_charged() {
    let mut source = source();
    source.c = (0..100_000)
        .map(|_| Row {
            release: 0,
            prefix: vec![],
        })
        .collect();
    let selected = execute(
        &source,
        Direction::Forward,
        input(47, Direction::Forward, Branch::A, 1),
        8,
    )
    .unwrap();
    assert!(std::ptr::eq(selected.prefix, &source.a[1].prefix));
    assert_eq!(selected.work.row_reads, 1);
    assert_eq!(selected.remaining, 0);
}

#[test]
fn actual_native_completion_keeps_its_collection_selection_and_owned_backing() {
    let mut allowance = 32;
    let initial = continuation::run(collection::Input::Zero, 1, 0, &mut allowance).unwrap();
    let completed = continuation::run(collection::Input::One, 5, 1, &mut allowance).unwrap();
    let source = Source {
        scope: 73,
        initial,
        a: vec![Row {
            release: 3,
            prefix: completed,
        }],
        b: vec![],
        c: vec![],
    };
    let backing = source.a[0].prefix.collection().values().as_ptr();
    let selected = execute(
        &source,
        Direction::Forward,
        input(73, Direction::Forward, Branch::A, 0),
        8,
    )
    .unwrap();
    assert!(std::ptr::eq(selected.prefix, &source.a[0].prefix));
    assert_eq!(selected.prefix.collection().values().as_ptr(), backing);
    assert_eq!(selected.prefix.selected(), collection::Payload::One(true));
    assert_eq!(
        selected.prefix.advanced(),
        continuation::Advanced::One(collection::Trit::Two)
    );
}

#[test]
fn equal_namespace_labels_alone_do_not_prove_source_identity() {
    let first = source();
    let second = source();
    assert_eq!(first.scope, second.scope);
    let left = execute(
        &first,
        Direction::Forward,
        input(47, Direction::Forward, Branch::A, 0),
        8,
    )
    .unwrap();
    let right = execute(
        &second,
        Direction::Forward,
        input(47, Direction::Forward, Branch::A, 0),
        8,
    )
    .unwrap();
    assert!(!std::ptr::eq(left.prefix, right.prefix));
}

#[test]
fn every_short_raw_word_is_accepted_exactly_at_an_original_capture_coordinate() {
    fn visit(words: &mut Vec<Vec<Tag>>, prefix: &mut Vec<Tag>, depth: usize) {
        words.push(prefix.clone());
        if depth == 0 {
            return;
        }
        for tag in [
            Tag::Left,
            Tag::Right,
            Tag::Capture(0),
            Tag::Capture(1),
            Tag::Capture(usize::MAX),
            Tag::Stop,
        ] {
            prefix.push(tag);
            visit(words, prefix, depth - 1);
            prefix.pop();
        }
    }
    let source = source();
    let mut words = Vec::new();
    visit(&mut words, &mut Vec::new(), 5);
    assert_eq!(words.len(), 9_331);
    for direction in [Direction::Forward, Direction::Backward] {
        let valid = match direction {
            Direction::Forward => vec![
                vec![Tag::Left, Tag::Left, Tag::Capture(0), Tag::Stop],
                vec![Tag::Left, Tag::Left, Tag::Capture(1), Tag::Stop],
                vec![Tag::Left, Tag::Right, Tag::Capture(0), Tag::Stop],
                vec![Tag::Right, Tag::Capture(0), Tag::Stop],
            ],
            Direction::Backward => vec![
                vec![Tag::Left, Tag::Capture(0), Tag::Stop],
                vec![Tag::Left, Tag::Capture(1), Tag::Stop],
                vec![Tag::Right, Tag::Left, Tag::Capture(0), Tag::Stop],
                vec![Tag::Right, Tag::Right, Tag::Capture(0), Tag::Stop],
            ],
        };
        for word in &words {
            let accepted = execute(
                &source,
                direction,
                Address {
                    scope: 47,
                    cut: 1,
                    tags: word.clone(),
                },
                9,
            )
            .is_ok();
            assert_eq!(accepted, valid.contains(word), "{direction:?}: {word:?}");
        }
    }
}
