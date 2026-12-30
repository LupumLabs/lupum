//! Public edit, snapshot, and convergence contracts.

use minerva::metis::Dot;
use proptest::prelude::*;
use rhapsode::text::{DocumentId, Snapshot, TextError, TextLimits};
use rhapsode::{FrameError, Text, Writer};

const DOCUMENT: DocumentId = DocumentId(29);
const LIMITS: TextLimits = TextLimits::MAX.with_max_retained(2048);

fn replica(station: u32) -> Text {
    Text::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS)
}

fn capacity(limit: usize, required: usize) -> TextError {
    TextError::LimitExceeded { limit, required }
}

#[test]
fn replaces_unicode_scalars_and_rejects_invalid_ranges() {
    let mut text = replica(0);
    assert!(text.is_empty());
    text.insert(0, "A💡e\u{301}").unwrap();
    text.replace(1..3, "茶").unwrap();
    assert_eq!(text.text(), "A茶\u{301}");
    assert_eq!(text.len(), 3);

    let before = text.snapshot().clone();
    let reversed = std::ops::Range { start: 2, end: 1 };
    assert_eq!(
        text.delete(reversed),
        Err(TextError::InvalidRange {
            start: 2,
            end: 1,
            len: 3,
        })
    );
    assert!(matches!(
        text.insert(usize::MAX, ""),
        Err(TextError::InvalidRange { .. })
    ));
    text.insert(3, "").unwrap();
    assert_eq!(text.snapshot(), &before);
}

#[test]
fn a_concurrent_insert_survives_deletion_and_old_snapshot_replay() {
    let mut a = replica(1);
    let mut b = replica(2);
    a.insert(0, "abc").unwrap();
    let old = a.snapshot().into();
    b.receive(&old).unwrap();
    b.insert(2, "X").unwrap();
    a.delete(1..2).unwrap();

    b.receive(&a.snapshot().into()).unwrap();
    a.receive(&b.snapshot().into()).unwrap();
    a.receive(&old).unwrap();
    b.receive(&old).unwrap();

    assert_eq!(a.text(), "aXc");
    assert_eq!(a.snapshot(), b.snapshot());
    assert_eq!(a.snapshot().sequence().skeleton_len(), 4);
    assert_eq!(a.snapshot().characters().len(), 3);
}

#[test]
fn concurrent_pastes_at_a_shared_caret_keep_their_runs() {
    let mut a = replica(1);
    let mut b = replica(2);
    a.insert(0, "left right").unwrap();
    b.receive(&a.snapshot().into()).unwrap();

    a.insert(5, "ABC").unwrap();
    b.insert(5, "xyz").unwrap();
    let a_edit = a.snapshot().into();
    a.receive(&b.snapshot().into()).unwrap();
    b.receive(&a_edit).unwrap();

    assert_eq!(a.snapshot(), b.snapshot());
    assert!(matches!(
        a.text().as_str(),
        "left ABCxyzright" | "left xyzABCright"
    ));
}

#[test]
fn an_insertion_beside_deleted_text_stays_next_to_its_left_neighbour() {
    let (mut a, mut b) = (replica(1), replica(2));
    a.insert(0, "abcd").unwrap();
    b.receive(&a.snapshot().into()).unwrap();
    a.delete(1..3).unwrap();
    a.insert(1, "X").unwrap();
    // Between the deleted elements, so it reads after an X placed beside "a".
    b.insert(2, "Y").unwrap();
    a.receive(&b.snapshot().into()).unwrap();
    b.receive(&a.snapshot().into()).unwrap();
    assert_eq!(a.text(), "aXYd");
    assert_eq!(a.snapshot(), b.snapshot());
}

#[test]
fn an_insertion_lands_at_its_caret_after_a_peer_wrote_there() {
    // The peer's element comes first in one of the two station orders.
    for (here, there) in [(1, 2), (2, 1)] {
        for whole in [false, true] {
            let (mut a, mut b) = (replica(here), replica(there));
            a.insert(0, "ad").unwrap();
            b.receive(&a.snapshot().into()).unwrap();
            a.insert(1, "X").unwrap();
            let change = b.insert(1, "Y").unwrap();
            if whole {
                a.receive(&b.snapshot().into()).unwrap();
            } else {
                a.receive(&change).unwrap();
            }
            a.insert(1, "N").unwrap();
            assert!(a.text().starts_with("aN"), "{}", a.text());
        }
    }
}

#[test]
fn repeated_replacement_at_the_same_caret_keeps_the_suffix() {
    const REPLACEMENTS: usize = 16_384;
    let mut a = Text::new(
        DOCUMENT,
        Writer::assume_exclusive(1),
        TextLimits::MAX.with_max_retained(REPLACEMENTS + 3),
    );
    a.insert(0, "abc").unwrap();
    for index in 0..REPLACEMENTS {
        let replacement = if index % 2 == 0 { "x" } else { "y" };
        a.replace(1..2, replacement).unwrap();
        assert_eq!(a.len(), 3);
    }
    assert_eq!(a.snapshot().sequence().skeleton_len(), REPLACEMENTS + 3);
    for _ in 0..256 {
        assert_eq!(a.text(), "ayc");
    }
    a.delete(0..3).unwrap();
    assert_eq!(a.snapshot().sequence().skeleton_len(), REPLACEMENTS + 3);
    for _ in 0..256 {
        assert!(a.text().is_empty());
    }
}

#[test]
fn late_join_places_prepend_runs_whose_root_sorts_after_them() {
    const RUNS: usize = 8_192;
    let limits = TextLimits::MAX.with_max_retained(2 * RUNS + 4);
    let mut root = Text::new(DOCUMENT, Writer::assume_exclusive(2), limits);
    let mut editor = Text::new(DOCUMENT, Writer::assume_exclusive(1), limits);
    root.insert(0, "root").unwrap();
    editor.receive(&root.snapshot().into()).unwrap();
    for _ in 0..RUNS {
        editor.insert(0, "xy").unwrap();
    }

    let mut late = Text::new(DOCUMENT, Writer::assume_exclusive(3), limits);
    late.receive(&editor.snapshot().into()).unwrap();
    assert_eq!(late.snapshot(), editor.snapshot());
    assert_eq!(late.text(), "xy".repeat(RUNS) + "root");
}

#[test]
fn large_station_zero_paste_survives_rank_rollover_and_restore() {
    let limits = TextLimits::MAX.with_max_retained(70_000);
    let mut text = Text::new(DOCUMENT, Writer::assume_exclusive(0), limits);
    let empty = text.snapshot().into();
    let insertion = "x".repeat(65_536);
    text.insert(0, "<>").unwrap();
    let prefix = text.snapshot().into();
    text.insert(1, &insertion).unwrap();
    for _ in 0..32 {
        text.receive(&empty).unwrap();
        text.receive(&prefix).unwrap();
    }

    let saved = text.into_snapshot();
    let decoded = Snapshot::from_bytes(&saved.to_bytes().unwrap(), limits).unwrap();
    assert_eq!(decoded, saved);
    let mut restored = Text::restore(decoded, Writer::assume_exclusive(0), limits).unwrap();
    restored.insert(restored.len() - 1, "!").unwrap();
    assert_eq!(restored.text(), format!("<{insertion}!>"));
}

#[test]
fn opposite_delivery_orders_refuse_the_same_over_budget_union() {
    let limit = TextLimits::MAX.with_max_retained(1);
    let mut a = Text::new(DOCUMENT, Writer::assume_exclusive(1), limit);
    let mut b = Text::new(DOCUMENT, Writer::assume_exclusive(2), limit);
    a.insert(0, "a").unwrap();
    b.insert(0, "b").unwrap();

    let mut left = Text::new(DOCUMENT, Writer::assume_exclusive(3), limit);
    let mut right = Text::new(DOCUMENT, Writer::assume_exclusive(4), limit);
    left.receive(&a.snapshot().into()).unwrap();
    right.receive(&b.snapshot().into()).unwrap();
    assert_eq!(left.receive(&b.snapshot().into()), Err(capacity(1, 2)));
    assert_eq!(right.receive(&a.snapshot().into()), Err(capacity(1, 2)));
    assert_eq!(left.snapshot(), a.snapshot());
    assert_eq!(right.snapshot(), b.snapshot());

    let limit = TextLimits::MAX.with_max_retained(2);
    let mut left = Text::restore(left.into_snapshot(), Writer::assume_exclusive(3), limit).unwrap();
    let mut right =
        Text::restore(right.into_snapshot(), Writer::assume_exclusive(4), limit).unwrap();
    left.receive(&b.snapshot().into()).unwrap();
    right.receive(&a.snapshot().into()).unwrap();
    assert_eq!(left.snapshot(), right.snapshot());
}

#[test]
fn limits_never_exceed_the_ceiling_and_a_text_keeps_those_it_was_given() {
    let limits = TextLimits::default();
    assert_eq!(
        (limits.max_retained(), limits.max_bytes()),
        (100_000, 4_200_035)
    );
    assert_eq!(limits.with_max_retained(usize::MAX), TextLimits::MAX);

    let limits = limits.with_max_retained(2);
    let mut text = Text::new(DocumentId(7), Writer::assume_exclusive(3), limits);
    text.insert(0, "ab").unwrap();
    text.delete(0..2).unwrap();
    assert_eq!(text.insert(0, "c"), Err(capacity(2, 3)));

    let writer = Writer::assume_exclusive(4);
    let limits = limits.with_max_retained(3);
    let mut resumed = Text::restore(text.into_snapshot(), writer, limits).unwrap();
    let told = (resumed.document(), resumed.station(), resumed.limits());
    assert_eq!(told, (DocumentId(7), 4, limits));
    resumed.insert(0, "c").unwrap();
}

#[test]
fn restores_encoded_state_without_reusing_deleted_dots() {
    let mut a = replica(1);
    a.insert(0, "abc").unwrap();
    let old = a.snapshot().into();
    a.delete(0..3).unwrap();
    let saved = a.into_snapshot();
    assert!(saved.characters().is_empty());

    let snapshot = Snapshot::from_bytes(&saved.to_bytes().unwrap(), LIMITS).unwrap();
    let mut a = Text::restore(snapshot, Writer::assume_exclusive(1), LIMITS).unwrap();
    let mut peer = replica(2);
    peer.receive(&old).unwrap();
    a.insert(0, "d").unwrap();
    peer.receive(&a.snapshot().into()).unwrap();
    assert_eq!(peer.text(), "d");
    assert_eq!(peer.snapshot(), a.snapshot());
}

#[test]
fn refusal_keeps_text_and_allocator_unchanged() {
    let limits = TextLimits::MAX.with_max_retained(3);
    let mut a = Text::new(DOCUMENT, Writer::assume_exclusive(1), limits);
    a.insert(0, "ab").unwrap();
    let before = a.snapshot().clone();
    assert_eq!(a.replace(0..2, "CD"), Err(capacity(3, 4)));

    let mut peer = replica(2);
    peer.insert(0, "xy").unwrap();
    assert_eq!(a.receive(&peer.snapshot().into()), Err(capacity(3, 4)));
    let other = Text::new(DocumentId(30), Writer::assume_exclusive(2), limits);
    assert_eq!(
        a.receive(&other.snapshot().into()),
        Err(TextError::DocumentMismatch {
            expected: DOCUMENT,
            received: DocumentId(30)
        })
    );
    let dot = Dot::from_parts(1, 1).unwrap();
    let mut twin = replica(1);
    twin.insert(0, "zb").unwrap();
    let conflict = Err(TextError::Conflict { dot });
    assert_eq!(a.receive(&twin.snapshot().into()), conflict);
    assert_eq!(a.snapshot(), &before);

    a.replace(0..2, "C").unwrap();
    assert_eq!(a.text(), "C");
    assert_eq!(
        a.snapshot()
            .characters()
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        [Dot::from_parts(1, 3).unwrap()]
    );
    let mut stale = Text::restore(before.clone(), Writer::assume_exclusive(1), limits).unwrap();
    assert_eq!(
        stale.receive(&a.snapshot().into()),
        Err(TextError::WriterBehind {
            station: 1,
            held: 2,
            incoming: 3,
        })
    );
    assert_eq!(stale.snapshot(), &before);

    let short = Text::restore(
        before,
        Writer::assume_exclusive(3),
        TextLimits::MAX.with_max_retained(1),
    );
    assert_eq!(short.err(), Some(capacity(1, 2)));
}

#[test]
fn a_shared_element_cannot_move() {
    // Two histories misuse station 1. They agree on each character and rank,
    // but the second element follows the first in one and precedes it in the other.
    let histories = [1, 0].map(|offset| {
        let mut text = replica(1);
        text.insert(0, "x").unwrap();
        text.insert(offset, "x").unwrap();
        text.into_snapshot()
    });
    let dot = Dot::from_parts(1, 2).unwrap();
    let [held, moved] = histories;
    let mut text = Text::restore(held.clone(), Writer::assume_exclusive(2), LIMITS).unwrap();
    let conflict = Err(TextError::Conflict { dot });
    assert_eq!(text.receive(&(&moved).into()), conflict);
    assert_eq!(text.snapshot(), &held);
}

#[test]
fn compressed_tombstones_count_toward_the_decode_budget() {
    let mut source = replica(1);
    source.insert(0, &"x".repeat(128)).unwrap();
    source.delete(0..128).unwrap();
    let snapshot = source.into_snapshot();
    let bytes = snapshot.to_bytes().unwrap();
    assert_eq!(
        Snapshot::from_bytes(&bytes, TextLimits::MAX.with_max_retained(16)),
        Err(FrameError::Invalid(capacity(16, 128)))
    );
    let received = Snapshot::from_bytes(&bytes, TextLimits::MAX.with_max_retained(128)).unwrap();
    assert_eq!(received, snapshot);
}

fn edit() -> impl Strategy<Value = (usize, usize, Vec<char>)> {
    (
        any::<usize>(),
        any::<usize>(),
        proptest::collection::vec(any::<char>(), 0..6),
    )
}

fn apply(text: &mut Text, model: &mut Vec<char>, edit: (usize, usize, Vec<char>)) {
    let (start, width, replacement) = edit;
    let start = start % (model.len() + 1);
    let end = start + width % (model.len() - start + 1);
    let replacement_text = replacement.iter().collect::<String>();
    text.replace(start..end, &replacement_text).unwrap();
    model.splice(start..end, replacement);
    assert_eq!(text.text(), model.iter().collect::<String>());
}

proptest! {
    #[test]
    fn unicode_splices_match_a_vector_and_divergent_histories_converge(
        common in proptest::collection::vec(edit(), 0..16),
        left in proptest::collection::vec(edit(), 0..16),
        right in proptest::collection::vec(edit(), 0..16),
    ) {
        let mut a = replica(1);
        let mut b = replica(2);
        let mut model = Vec::new();
        for edit in common {
            apply(&mut a, &mut model, edit);
        }
        let common = a.snapshot().into();
        b.receive(&common).unwrap();
        let mut right_model = model.clone();
        for edit in left {
            apply(&mut a, &mut model, edit);
        }
        for edit in right {
            apply(&mut b, &mut right_model, edit);
        }

        let left = a.snapshot().into();
        let right = b.snapshot().into();
        a.receive(&right).unwrap();
        b.receive(&left).unwrap();
        let mut late = replica(3);
        for change in [&right, &left, &right, &common] {
            late.receive(change).unwrap();
        }
        prop_assert_eq!(a.snapshot(), b.snapshot());
        prop_assert_eq!(a.snapshot(), late.snapshot());
        prop_assert_eq!(a.text(), late.text());
    }
}
