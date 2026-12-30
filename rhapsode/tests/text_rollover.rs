//! Tests for `Snapshot::compact_into` generation rollover, tombstone compaction,
//! cross-peer merge convergence, durable rollover, and cross-generation anchor safety.

use std::collections::BTreeMap;

use rhapsode::durable::{CommitStatus, Manifest, Store};
use rhapsode::text::{Bias, DocumentId, TextError, TextLimits};
use rhapsode::{DurableText, Text, Writer};

const DOC_G1: DocumentId = DocumentId(2001);
const DOC_G2: DocumentId = DocumentId(2002);
const SEED_STATION: u32 = 0;

#[derive(Default)]
struct MemoryStore(Option<Vec<u8>>);

#[derive(Debug)]
struct NoErr;
impl std::fmt::Display for NoErr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("none")
    }
}
impl std::error::Error for NoErr {}

impl Store for MemoryStore {
    type Error = NoErr;
    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.0.clone())
    }
    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        if self.0.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        self.0 = Some(next.to_vec());
        Ok(CommitStatus::Committed)
    }
    fn append(&mut self, expected: &[u8], tail: &[u8]) -> Result<bool, Self::Error> {
        if self.0.as_deref() != Some(expected) {
            return Ok(false);
        }
        if let Some(head) = &mut self.0 {
            head.extend_from_slice(tail);
            return Ok(true);
        }
        Ok(false)
    }
}

#[test]
fn compact_into_removes_tombstones_and_enforces_bounds() {
    let limits = TextLimits::default();
    let mut text = Text::new(DOC_G1, Writer::assume_exclusive(1), limits);

    for _ in 0..50 {
        text.insert(0, "discard-me ").unwrap();
        text.delete(0..11).unwrap();
    }
    text.insert(0, "kept 🚀 text").unwrap();
    assert!(text.snapshot().sequence().skeleton_len() > 500);

    // Same DocumentId is refused fail-closed.
    assert_eq!(
        text.compact_snapshot(DOC_G1, SEED_STATION, limits),
        Err(TextError::SameDocument { document: DOC_G1 })
    );

    // Visible text exceeding target limits is refused before building.
    let tight = TextLimits::default().with_max_retained(4);
    assert_eq!(
        text.compact_snapshot(DOC_G2, SEED_STATION, tight),
        Err(TextError::LimitExceeded {
            limit: 4,
            required: 11,
        })
    );

    // Exact boundary: target limit equals visible scalar count (< source skeleton_len).
    let exact = TextLimits::default().with_max_retained(11);
    let compacted = text.compact_snapshot(DOC_G2, 7, exact).unwrap();
    assert_eq!(compacted.document(), DOC_G2);
    assert_eq!(compacted.sequence().skeleton_len(), 11);
    assert_eq!(compacted.sequence().order_len(), 11);
    // Requested nonzero seed station owns every compacted dot.
    let stations: Vec<(u32, u64)> = compacted
        .sequence()
        .woven()
        .stations()
        .map(|row| (row.station(), row.high_water()))
        .collect();
    assert_eq!(stations, vec![(7, 11)]);
    let restored = Text::restore(compacted, Writer::assume_exclusive(2), limits).unwrap();
    assert_eq!(restored.text(), "kept 🚀 text");

    // All-tombstone source compacts under a zero retained limit into an empty snapshot.
    text.delete(0..11).unwrap();
    assert_eq!(text.len(), 0);
    assert!(text.snapshot().sequence().skeleton_len() > 500);
    let zero_limit = TextLimits::default().with_max_retained(0);
    let empty_g2 = text
        .compact_snapshot(DOC_G2, SEED_STATION, zero_limit)
        .unwrap();
    assert_eq!(empty_g2.document(), DOC_G2);
    assert_eq!(empty_g2.sequence().skeleton_len(), 0);
}

#[test]
fn cross_peer_rollover_with_delayed_pre_freeze_delivery_converges_without_duplication() {
    let limits = TextLimits::default();
    let mut a_g1 = Text::new(DOC_G1, Writer::assume_exclusive(1), limits);
    let mut b_g1 = Text::new(DOC_G1, Writer::assume_exclusive(2), limits);

    let c_a1 = a_g1.insert(0, "alpha ").unwrap();
    b_g1.receive(&c_a1).unwrap();
    let c_b1 = b_g1.insert(6, "beta").unwrap();
    a_g1.receive(&c_b1).unwrap();

    // A completes a pre-freeze write whose change is delayed in transit.
    let _delayed_change = a_g1.insert(10, " gamma").unwrap();

    // Drain barrier before cutover: B exchanges claims with A so cutover covers A's frontier.
    let drain_for_b = a_g1.changes_since(&b_g1.claim()).unwrap();
    b_g1.receive(&drain_for_b).unwrap();
    let drain_for_a = b_g1.changes_since(&a_g1.claim()).unwrap();
    a_g1.receive(&drain_for_a).unwrap();
    assert_eq!(a_g1.text(), "alpha beta gamma");
    assert_eq!(b_g1.text(), "alpha beta gamma");

    // Both peers derive bit-identical clean base snapshots from the cutover under SEED_STATION.
    let base_from_a = a_g1.compact_snapshot(DOC_G2, SEED_STATION, limits).unwrap();
    let base_from_b = b_g1.compact_snapshot(DOC_G2, SEED_STATION, limits).unwrap();
    assert_eq!(
        base_from_a.to_bytes().unwrap(),
        base_from_b.to_bytes().unwrap()
    );

    // Peers open DOC_G2 with distinct local writers, edit concurrently, and merge cleanly.
    let mut a_g2 = Text::restore(base_from_a, Writer::assume_exclusive(1), limits).unwrap();
    let mut b_g2 = Text::restore(base_from_b, Writer::assume_exclusive(2), limits).unwrap();

    let g2_a = a_g2.insert(0, "[g2] ").unwrap();
    let g2_b = b_g2.insert(16, "!").unwrap();
    a_g2.receive(&g2_b).unwrap();
    b_g2.receive(&g2_a).unwrap();

    assert_eq!(a_g2.text(), "[g2] alpha beta gamma!");
    assert_eq!(b_g2.text(), "[g2] alpha beta gamma!");

    // Late old-generation frame is cleanly refused by DocumentMismatch.
    assert_eq!(
        b_g2.receive(&c_a1),
        Err(TextError::DocumentMismatch {
            expected: DOC_G2,
            received: DOC_G1,
        })
    );
}

#[test]
fn rollover_rejects_old_generation_anchors_even_when_seed_station_reuses_dot_ids() {
    let limits = TextLimits::default();
    let mut g1 = Text::new(DOC_G1, Writer::assume_exclusive(1), limits);
    g1.insert(0, "old-generation").unwrap();
    let old_anchor = g1.anchor_at(4, Bias::Left).unwrap();

    // Compact using station 1 as seed_station so DOC_G2 mints dot (station=1, counter=1..=14).
    let base_g2 = g1.compact_snapshot(DOC_G2, 1, limits).unwrap();
    let g2 = Text::restore(base_g2, Writer::assume_exclusive(2), limits).unwrap();

    assert_eq!(
        g2.resolve_anchor(old_anchor),
        Err(TextError::DocumentMismatch {
            expected: DOC_G2,
            received: DOC_G1,
        })
    );
}

#[test]
fn durable_text_rollover_seeds_new_manifest_with_zero_quota_seed_station() {
    let limits = TextLimits::default();
    let m1 = Manifest::empty(DOC_G1, BTreeMap::from([(1, 100), (2, 100)]), limits, 16).unwrap();
    let mut d1 =
        DurableText::create(m1, Writer::assume_exclusive(1), MemoryStore::default()).unwrap();
    let op1 = d1.next_operation().unwrap();
    let v0 = d1.view_version();
    d1.insert(op1, v0, 0, "first-gen").unwrap();
    let op2 = d1.next_operation().unwrap();
    let v1 = d1.view_version();
    d1.delete(op2, v1, 0..6).unwrap(); // "gen" with 6 tombstones

    let base_g2 = d1.compact_snapshot(DOC_G2, SEED_STATION, limits).unwrap();
    assert_eq!(base_g2.sequence().skeleton_len(), 3);

    // Enroll SEED_STATION with quota 0 so it owns the compacted base without writing further.
    let m2 = Manifest::new(
        base_g2,
        BTreeMap::from([(SEED_STATION, 0), (1, 100), (2, 100)]),
        limits,
        16,
    )
    .unwrap();
    let mut d2 =
        DurableText::create(m2, Writer::assume_exclusive(1), MemoryStore::default()).unwrap();
    assert_eq!(d2.text(), "gen");
    let op = d2.next_operation().unwrap();
    let v = d2.view_version();
    d2.insert(op, v, 3, "-2").unwrap();
    assert_eq!(d2.text(), "gen-2");
}
