//! Tests for `Text::slice`, `DurableText::slice`, and `receive_delta`.

use std::collections::BTreeMap;
use std::fmt;

use proptest::prelude::*;
use rhapsode::durable::{CommitStatus, DurableError, Manifest, Store};
use rhapsode::text::{Change, DocumentId, TextDelta, TextError, TextLimits};
use rhapsode::{DurableText, Text, Writer};

const DOC: DocumentId = DocumentId(701);

/// Applies sequential scalar `TextDelta` ops to a reference scalar buffer,
/// asserting every ordering and non-empty invariant along the way.
fn apply_deltas(before: &str, deltas: &[TextDelta]) -> String {
    let mut chars: Vec<char> = before.chars().collect();
    let mut saw_insert = false;
    let mut last_delete_start: Option<usize> = None;
    let mut last_insert_end: Option<usize> = None;

    for delta in deltas {
        match delta {
            TextDelta::Delete { range } => {
                assert!(!saw_insert, "deletes must precede inserts");
                assert!(range.start < range.end, "delete range must be non-empty");
                assert!(range.end <= chars.len(), "delete range must be in bounds");
                if let Some(prev_start) = last_delete_start {
                    assert!(
                        range.end < prev_start,
                        "delete ranges must be strictly descending and non-adjacent"
                    );
                }
                chars.drain(range.clone());
                last_delete_start = Some(range.start);
            }
            TextDelta::Insert { offset, text } => {
                saw_insert = true;
                let added: Vec<char> = text.chars().collect();
                assert!(!added.is_empty(), "insert delta must be non-empty");
                assert!(*offset <= chars.len(), "insert offset must be in bounds");
                if let Some(prev_end) = last_insert_end {
                    assert!(
                        *offset > prev_end,
                        "insert deltas must be strictly ascending and non-adjacent"
                    );
                }
                let end = *offset + added.len();
                chars.splice(*offset..*offset, added);
                last_insert_end = Some(end);
            }
        }
    }

    chars.into_iter().collect()
}

#[derive(Debug)]
struct StoreFailure(&'static str);

impl fmt::Display for StoreFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for StoreFailure {}

#[derive(Default)]
struct MemoryStore {
    head: Option<Vec<u8>>,
    next_stale: bool,
    next_error: Option<&'static str>,
}

impl Store for MemoryStore {
    type Error = StoreFailure;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.head.clone())
    }

    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        if let Some(msg) = self.next_error.take() {
            return Err(StoreFailure(msg));
        }
        if std::mem::take(&mut self.next_stale) {
            return Ok(CommitStatus::Changed);
        }
        if self.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        self.head = Some(next.to_vec());
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, expected: &[u8], tail: &[u8]) -> Result<bool, Self::Error> {
        if let Some(msg) = self.next_error.take() {
            return Err(StoreFailure(msg));
        }
        if std::mem::take(&mut self.next_stale) {
            return Ok(false);
        }
        if self.head.as_deref() != Some(expected) {
            return Ok(false);
        }
        if let Some(head) = &mut self.head {
            head.extend_from_slice(tail);
            return Ok(true);
        }
        Ok(false)
    }
}

#[test]
fn slice_handles_empty_astral_tombstones_and_invalid_ranges() {
    let mut text = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    assert_eq!(text.slice(0..0).unwrap(), "");
    assert_eq!(
        text.slice(0..1),
        Err(TextError::InvalidRange {
            start: 0,
            end: 1,
            len: 0
        })
    );

    text.insert(0, "a🚀b🦀c").unwrap();
    text.delete(2..3).unwrap(); // delete 'b' -> "a🚀🦀c"
    text.insert(2, "é漢").unwrap(); // "a🚀é漢🦀c"

    assert_eq!(text.text(), "a🚀é漢🦀c");
    assert_eq!(text.slice(0..0).unwrap(), "");
    assert_eq!(text.slice(0..6).unwrap(), "a🚀é漢🦀c");
    assert_eq!(text.slice(1..5).unwrap(), "🚀é漢🦀");
    assert_eq!(text.slice(2..4).unwrap(), "é漢");
    assert_eq!(text.slice(6..6).unwrap(), "");
    #[allow(clippy::reversed_empty_ranges)]
    let inverted = 4..2;
    assert_eq!(
        text.slice(inverted),
        Err(TextError::InvalidRange {
            start: 4,
            end: 2,
            len: 6
        })
    );
    assert_eq!(
        text.slice(5..7),
        Err(TextError::InvalidRange {
            start: 5,
            end: 7,
            len: 6
        })
    );
}

#[test]
fn receive_delta_handles_interleaved_runs_in_one_change() {
    let mut a = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(DOC, Writer::assume_exclusive(2), TextLimits::default());
    let mut c = Text::new(DOC, Writer::assume_exclusive(3), TextLimits::default());

    let c_ab = a.insert(0, "ab").unwrap();
    b.receive(&c_ab).unwrap();
    let c_x = b.insert(1, "X").unwrap();
    a.receive(&c_x).unwrap();
    assert_eq!(a.text(), "aXb");

    // One combined change carries both run "ab" and run "X" anchored inside it.
    let combined = a.changes_since(&c.claim()).unwrap();
    let before = c.text();
    let deltas = c.receive_delta(&combined).unwrap();
    assert_eq!(
        deltas,
        vec![TextDelta::Insert {
            offset: 0,
            text: String::from("aXb")
        }]
    );
    assert_eq!(apply_deltas(&before, &deltas), c.text());

    // Duplicate delivery produces no delta.
    assert!(c.receive_delta(&combined).unwrap().is_empty());
}

#[test]
fn receive_delta_splits_insertions_around_preexisting_visible_text() {
    let mut a = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(DOC, Writer::assume_exclusive(2), TextLimits::default());
    let mut c = Text::new(DOC, Writer::assume_exclusive(3), TextLimits::default());

    let seed = a.insert(0, "Y").unwrap();
    b.receive(&seed).unwrap();
    c.receive(&seed).unwrap();

    // A inserts before Y and after Y; B inserts concurrently; C merges one combined change.
    a.insert(0, "a").unwrap();
    a.insert(2, "b").unwrap();
    let combined = a.changes_since(&c.claim()).unwrap();

    let before = c.text();
    let deltas = c.receive_delta(&combined).unwrap();
    assert_eq!(
        deltas,
        vec![
            TextDelta::Insert {
                offset: 0,
                text: String::from("a")
            },
            TextDelta::Insert {
                offset: 2,
                text: String::from("b")
            },
        ]
    );
    assert_eq!(apply_deltas(&before, &deltas), "aYb");
    assert_eq!(c.text(), "aYb");
}

#[test]
fn receive_delta_descending_deletes_and_tombstone_only_change() {
    let mut a = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(DOC, Writer::assume_exclusive(2), TextLimits::default());

    let seed = a.insert(0, "012345").unwrap();
    b.receive(&seed).unwrap();

    // Delete disjoint ranges [1..3] ("12") and [4..6] ("45"), and insert at start and end.
    a.delete(4..6).unwrap();
    a.delete(1..3).unwrap();
    a.insert(0, "🚀").unwrap();
    a.insert(3, "🦀").unwrap();
    let combined = a.changes_since(&b.claim()).unwrap();

    let before = b.text();
    let deltas = b.receive_delta(&combined).unwrap();
    assert_eq!(
        deltas,
        vec![
            TextDelta::Delete { range: 4..6 },
            TextDelta::Delete { range: 1..3 },
            TextDelta::Insert {
                offset: 0,
                text: String::from("🚀")
            },
            TextDelta::Insert {
                offset: 3,
                text: String::from("🦀")
            },
        ]
    );
    assert_eq!(apply_deltas(&before, &deltas), b.text());
    assert_eq!(b.text(), "🚀03🦀");

    // Tombstone-only change: A inserts and deletes "tmp" before B ever sees it.
    a.insert(1, "tmp").unwrap();
    a.delete(1..4).unwrap();
    let tombstone_only = a.changes_since(&b.claim()).unwrap();
    assert!(!tombstone_only.is_empty());
    let deltas = b.receive_delta(&tombstone_only).unwrap();
    assert!(deltas.is_empty());
    assert_eq!(b.text(), "🚀03🦀");
    assert!(a.changes_since(&b.claim()).unwrap().is_empty());
}

#[test]
fn receive_delta_refusal_leaves_text_unchanged() {
    let mut a = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(
        DOC,
        Writer::assume_exclusive(2),
        TextLimits::default().with_max_retained(4),
    );

    let _c1 = a.insert(0, "hello").unwrap();
    let c2 = a.insert(5, "!").unwrap();
    // Premature (missing c1; 1 char fits within max_retained=4)
    assert!(matches!(
        b.receive_delta(&c2),
        Err(TextError::Premature { .. })
    ));
    assert_eq!(b.text(), "");

    // LimitExceeded (6 chars > max_retained=4)
    let full = Change::from(a.snapshot());
    assert!(matches!(
        b.receive_delta(&full),
        Err(TextError::LimitExceeded { limit: 4, .. })
    ));
    assert_eq!(b.text(), "");
}

#[test]
fn durable_text_slice_and_receive_delta_handle_commits_and_faults() {
    let quotas = BTreeMap::from([(1_u32, 500_u32), (2_u32, 500_u32)]);
    let manifest = Manifest::empty(DOC, quotas, TextLimits::default(), 32).unwrap();
    let mut durable = DurableText::create(
        manifest.clone(),
        Writer::assume_exclusive(1),
        MemoryStore::default(),
    )
    .unwrap();
    let mut peer = Text::new(DOC, Writer::assume_exclusive(2), manifest.limits());

    let c1 = peer.insert(0, "alpha🚀beta").unwrap();
    let before = durable.text();
    let deltas = durable.receive_delta(&c1).unwrap();
    assert_eq!(apply_deltas(&before, &deltas), "alpha🚀beta");
    assert_eq!(durable.slice(5..10).unwrap(), "🚀beta");
    assert!(matches!(
        durable.slice(8..12),
        Err(TextError::InvalidRange {
            start: 8,
            end: 12,
            len: 10
        })
    ));

    // Tombstone-only change commits revision but returns empty delta.
    peer.insert(0, "gone").unwrap();
    peer.delete(0..4).unwrap();
    let tomb = peer.changes_since(&durable.claim()).unwrap();
    let rev_before = durable.view_version().revision;
    assert!(durable.receive_delta(&tomb).unwrap().is_empty());
    assert_eq!(durable.view_version().revision, rev_before + 1);

    // Fault during commit (`Stale` and `OutcomeUnknown`) leaves confirmed snapshot untouched.
    let c2 = peer.delete(0..5).unwrap();
    let mut store = durable.into_store();
    store.next_stale = true;
    let mut durable =
        DurableText::open(manifest.clone(), Writer::assume_exclusive(1), store).unwrap();
    assert!(matches!(
        durable.receive_delta(&c2),
        Err(DurableError::Stale)
    ));
    assert_eq!(durable.text(), "alpha🚀beta");

    durable.reload().unwrap();
    let mut store = durable.into_store();
    store.next_error = Some("disk error");
    let mut durable = DurableText::open(manifest, Writer::assume_exclusive(1), store).unwrap();
    assert!(matches!(
        durable.receive_delta(&c2),
        Err(DurableError::OutcomeUnknown(_))
    ));
    assert_eq!(durable.text(), "alpha🚀beta");
    durable.reload().unwrap();
    let before = durable.text();
    let deltas = durable.receive_delta(&c2).unwrap();
    assert_eq!(deltas, vec![TextDelta::Delete { range: 0..5 }]);
    assert_eq!(apply_deltas(&before, &deltas), "🚀beta");
    assert_eq!(durable.text(), "🚀beta");

    // WriterBehind via `receive_delta` disables the durable writer just like `receive`.
    let mut ahead = Text::restore(
        durable.snapshot().clone(),
        Writer::assume_exclusive(1),
        durable.limits(),
    )
    .unwrap();
    let ahead_edit = ahead.insert(0, "x").unwrap();
    assert!(matches!(
        durable.receive_delta(&ahead_edit),
        Err(DurableError::Edit(TextError::WriterBehind {
            station: 1,
            ..
        }))
    ));
    assert!(matches!(
        durable.receive_delta(&c2),
        Err(DurableError::Inactive)
    ));
}

#[test]
fn receive_delta_overlapping_snapshot_tombstones_known_chars() {
    let mut a = Text::new(DOC, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(DOC, Writer::assume_exclusive(2), TextLimits::default());

    let c1 = a.insert(0, "abcdef").unwrap();
    b.receive(&c1).unwrap();

    // A deletes "cd" and appends "gh"; B receives A's whole snapshot (overlapping known run
    // where "cd" arrives as tombstoned inside `inserted` runs via `check_known`).
    a.delete(2..4).unwrap();
    a.insert(4, "gh").unwrap();
    let full = Change::from(a.snapshot());

    let before = b.text();
    let deltas = b.receive_delta(&full).unwrap();
    assert_eq!(
        deltas,
        vec![
            TextDelta::Delete { range: 2..4 },
            TextDelta::Insert {
                offset: 4,
                text: String::from("gh"),
            },
        ]
    );
    assert_eq!(apply_deltas(&before, &deltas), "abefgh");
    assert_eq!(b.text(), "abefgh");
}

#[test]
fn receive_delta_multi_run_interleaved_concurrent_inserts_and_deletes() {
    let limits = TextLimits::default();
    let mut s1 = Text::new(DOC, Writer::assume_exclusive(1), limits);
    let mut s2 = Text::new(DOC, Writer::assume_exclusive(2), limits);
    let mut late = Text::new(DOC, Writer::assume_exclusive(3), limits);

    let seed = s1.insert(0, "0123456789").unwrap();
    s2.receive(&seed).unwrap();
    late.receive(&seed).unwrap();

    // Divergent multi-run edits from s1 and s2: concurrent inserts at shared boundaries
    // plus non-adjacent deletions across the document.
    let a1 = s1.insert(2, "AA").unwrap();
    let a2 = s1.delete(7..9).unwrap();
    let a3 = s1.insert(0, "🚀").unwrap();

    let b1 = s2.insert(2, "BB").unwrap();
    let b2 = s2.delete(4..6).unwrap();
    let b3 = s2.insert(s2.len(), "Ω").unwrap();

    for c in [&b1, &b2, &b3] {
        s1.receive(c).unwrap();
    }
    for c in [&a1, &a2, &a3] {
        s2.receive(c).unwrap();
    }
    assert_eq!(s1.text(), s2.text());

    // Single combined multi-run (`Admitted::Many`) sync reply to `late` and a `DurableText`.
    let combined = s1.changes_since(&late.claim()).unwrap();
    let before = late.text();
    let deltas = late.receive_delta(&combined).unwrap();
    assert_eq!(apply_deltas(&before, &deltas), late.text());
    assert_eq!(late.text(), s1.text());

    let base_manifest = Manifest::empty(
        DOC,
        [(1, 100), (2, 100), (3, 100), (4, 100)].into(),
        limits,
        100,
    )
    .unwrap();
    let mut durable = DurableText::create(
        base_manifest,
        Writer::assume_exclusive(4),
        MemoryStore::default(),
    )
    .unwrap();
    durable.receive(&seed).unwrap();
    let d_before = durable.text();
    let d_deltas = durable.receive_delta(&combined).unwrap();
    assert_eq!(apply_deltas(&d_before, &d_deltas), durable.text());
    assert_eq!(durable.text(), s1.text());
}

#[test]
fn receive_delta_single_run_paste_avoids_intermediate_dot_and_position_vecs() {
    let limits = TextLimits::default();
    let mut sender = Text::new(DOC, Writer::assume_exclusive(1), limits);
    let mut recv_plain = Text::new(DOC, Writer::assume_exclusive(2), limits);
    let mut recv_delta = Text::new(DOC, Writer::assume_exclusive(3), limits);

    let base = sender.insert(0, &"x".repeat(200)).unwrap();
    recv_plain.receive(&base).unwrap();
    recv_delta.receive(&base).unwrap();

    let paste_text = "abcd".repeat(1_000); // 4,000 scalars in a single contiguous run
    let paste = sender.insert(50, &paste_text).unwrap();

    let plain_allocs = allocation_counter::measure(|| {
        assert!(recv_plain.receive(&paste).unwrap());
    });
    let mut deltas = Vec::new();
    let delta_allocs = allocation_counter::measure(|| {
        deltas = recv_delta.receive_delta(&paste).unwrap();
    });

    assert_eq!(
        deltas,
        vec![TextDelta::Insert {
            offset: 50,
            text: paste_text.clone(),
        }]
    );
    assert_eq!(recv_delta.text(), recv_plain.text());

    // Single-run fast path should only add the output Vec<TextDelta> and the single
    // inserted String, never the old O(K) Vec<(Dot, char)> + Vec<(usize, char)> buffers.
    let extra_allocs = delta_allocs
        .count_total
        .saturating_sub(plain_allocs.count_total);
    let extra_bytes = delta_allocs
        .bytes_total
        .saturating_sub(plain_allocs.bytes_total);
    assert!(
        extra_allocs <= 4,
        "expected <= 4 extra allocs for single-run receive_delta, got {extra_allocs} (plain={}, delta={})",
        plain_allocs.count_total,
        delta_allocs.count_total
    );
    let max_extra_bytes = (paste_text.len() + 256) as u64;
    assert!(
        extra_bytes <= max_extra_bytes,
        "expected <= {max_extra_bytes} extra bytes for single-run receive_delta, got {extra_bytes} (plain={}, delta={})",
        plain_allocs.bytes_total,
        delta_allocs.bytes_total
    );
}

#[derive(Clone, Debug)]
enum Step {
    Edit {
        peer: usize,
        start_pct: u8,
        del_len: u8,
        insert: String,
    },
    Sync {
        from: usize,
        to: usize,
        snapshot: bool,
    },
}

fn arb_insert() -> impl Strategy<Value = String> {
    prop_oneof![
        Just(String::new()),
        "[a-z]{1,4}",
        Just(String::from("🚀")),
        Just(String::from("é🦀")),
    ]
}

fn arb_step() -> impl Strategy<Value = Step> {
    prop_oneof![
        3 => (0usize..3, 0u8..=100, 0u8..=4, arb_insert()).prop_map(
            |(peer, start_pct, del_len, insert)| Step::Edit {
                peer,
                start_pct,
                del_len,
                insert,
            }
        ),
        2 => (0usize..3, 0usize..3, any::<bool>())
            .prop_filter("distinct peers", |(from, to, _)| from != to)
            .prop_map(|(from, to, snapshot)| Step::Sync { from, to, snapshot }),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn receive_delta_and_slice_match_reference_text(steps in prop::collection::vec(arb_step(), 1..40)) {
        let limits = TextLimits::default();
        let mut peers = [
            Text::new(DOC, Writer::assume_exclusive(1), limits),
            Text::new(DOC, Writer::assume_exclusive(2), limits),
            Text::new(DOC, Writer::assume_exclusive(3), limits),
        ];

        for step in steps {
            match step {
                Step::Edit { peer, start_pct, del_len, insert } => {
                    let len = peers[peer].len();
                    let start = (len * usize::from(start_pct)) / 100;
                    let end = (start + usize::from(del_len)).min(len);
                    peers[peer].replace(start..end, &insert).unwrap();
                }
                Step::Sync { from, to, snapshot } => {
                    let change = if snapshot {
                        Change::from(peers[from].snapshot())
                    } else {
                        let claim = peers[to].claim();
                        peers[from].changes_since(&claim).unwrap()
                    };
                    let before = peers[to].text();
                    let deltas = peers[to].receive_delta(&change).unwrap();
                    let patched = apply_deltas(&before, &deltas);
                    let after = peers[to].text();
                    prop_assert_eq!(patched, after.clone());

                    // Check random sub-slices match scalar slicing of `after`.
                    let scalars: Vec<char> = after.chars().collect();
                    let n = scalars.len();
                    for (s, e) in [(0, n), (0, n / 2), (n / 2, n), (n / 3, (2 * n) / 3)] {
                        let expected: String = scalars[s..e].iter().collect();
                        prop_assert_eq!(peers[to].slice(s..e).unwrap(), expected);
                    }
                }
            }
        }
    }
}
