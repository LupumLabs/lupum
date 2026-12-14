extern crate alloc;

use alloc::vec::Vec;

use super::super::super::support::dot;
use super::dots;
use crate::metis::{DotCollision, DotMap, DotSet};

#[test]
fn reads_do_not_require_store_or_clone_capabilities() {
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    struct Key(u8);

    struct Payload;

    fn inspect<K, S>(map: &DotMap<K, S>) {
        assert_eq!(map.len(), 0);
        assert!(map.is_empty());
        assert!(map.iter().next().is_none());
        assert!(map.into_iter().next().is_none());
    }

    let map = DotMap::<Key, Payload>::new();
    inspect(&map);
    assert!(map.get(&Key(1)).is_none());
    inspect(&DotMap::<Key, Payload>::default());
}

#[test]
fn borrowed_reads_preserve_key_order_and_store_identity() {
    fn entries<K, S>(map: &DotMap<K, S>) -> impl Iterator<Item = (&K, &S)> {
        map.into_iter()
    }

    let map = DotMap::from_disjoint([(9u8, dots(&[(2, 1)])), (3u8, dots(&[(1, 1)]))])
        .expect("disjoint stores form a map");
    let held: Vec<_> = entries(&map).collect();
    assert_eq!(
        held.iter().map(|(key, _)| **key).collect::<Vec<_>>(),
        [3, 9]
    );
    for (key, store) in held {
        assert!(core::ptr::eq(store, map.get(key).unwrap()));
    }
    assert_eq!(map.len(), 2);
    assert!(!map.is_empty());
}

#[test]
fn test_insert_refuses_the_same_dot_under_two_keys() {
    // Support exactness: a dot names one write, so it cannot straddle two
    // keys. The second insert shares dot (1, 1) with key 7, so it is refused
    // and the map is left exactly as it was.
    let mut map: DotMap<u8, DotSet> = DotMap::new();
    assert!(map.insert(7, dots(&[(1, 1), (1, 2)])));
    let before = map.clone();
    assert!(!map.insert(9, dots(&[(1, 1)])));
    assert_eq!(map, before);
    assert!(map.get(&9).is_none());
}

#[test]
fn test_insert_replaces_the_same_key_with_overlapping_dots() {
    // Replacing the same key is allowed even when the new store overlaps the
    // old one it displaces: the old store leaves with the key, so support
    // exactness is preserved.
    let mut map: DotMap<u8, DotSet> = DotMap::new();
    assert!(map.insert(7, dots(&[(1, 1)])));
    assert!(map.insert(7, dots(&[(1, 1), (1, 2)])));
    let held = map.get(&7).expect("the key is still held");
    assert!(held.contains(dot(1, 1)) && held.contains(dot(1, 2)));
    assert_eq!(map.len(), 1);
}

#[test]
fn test_insert_accepts_a_disjoint_second_key() {
    // A second key whose dots are disjoint from every other key is accepted.
    let mut map: DotMap<u8, DotSet> = DotMap::new();
    assert!(map.insert(7, dots(&[(1, 1)])));
    assert!(map.insert(9, dots(&[(1, 2), (2, 1)])));
    assert_eq!(map.len(), 2);
    assert!(map.get(&7).is_some_and(|held| held.contains(dot(1, 1))));
    assert!(map.get(&9).is_some_and(|held| held.contains(dot(1, 2))));
}

#[test]
fn test_from_disjoint_matches_repeated_insert() {
    // The one-pass build agrees with the documented quadratic build: the same
    // disjoint entries yield the same map whichever way it is assembled.
    let entries = [
        (7u8, dots(&[(1, 1), (1, 2)])),
        (9u8, dots(&[(2, 1), (3, 5)])),
        (4u8, dots(&[(1, 3)])),
    ];
    let mut by_insert: DotMap<u8, DotSet> = DotMap::new();
    for (key, store) in entries.clone() {
        assert!(by_insert.insert(key, store));
    }
    let by_batch = DotMap::from_disjoint(entries).expect("the entries are disjoint");
    assert_eq!(by_batch, by_insert);
    assert_eq!(by_batch.len(), 3);
}

#[test]
fn test_from_disjoint_drops_bottom_stores_like_singleton() {
    // A bottom store contributes no key (canonical form), exactly as repeated
    // insertion and singleton drop it.
    let built = DotMap::from_disjoint([
        (7u8, dots(&[(1, 1)])),
        (9u8, DotSet::new()), // bottom: dropped
    ])
    .expect("the non-bottom entry is disjoint");
    assert_eq!(built.len(), 1);
    assert!(built.get(&9).is_none());
}

#[test]
fn test_from_disjoint_refuses_with_the_colliding_dot_witness() {
    // Two different keys claiming dot (1, 1) is refused, and the witness names
    // exactly that dot; nothing is built.
    let built = DotMap::from_disjoint([
        (7u8, dots(&[(1, 1), (1, 2)])),
        (9u8, dots(&[(1, 1)])), // collides on (1, 1)
    ]);
    assert_eq!(built.err(), Some(DotCollision { dot: dot(1, 1) }));
}

#[test]
fn test_from_disjoint_last_write_wins_for_a_repeated_key() {
    // A repeated key replaces its earlier store (as insert does), and the
    // replacement may overlap the store it displaces without a false collision,
    // because the old dots leave with the key.
    let built = DotMap::from_disjoint([
        (7u8, dots(&[(1, 1)])),
        (7u8, dots(&[(1, 1), (1, 2)])), // same key: replaces, overlap is fine
    ])
    .expect("a repeated key replaces rather than collides");
    assert_eq!(built.len(), 1);
    let held = built.get(&7).expect("the key survives");
    assert!(held.contains(dot(1, 1)) && held.contains(dot(1, 2)));
}
