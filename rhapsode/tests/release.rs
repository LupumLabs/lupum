//! State written by published versions stays readable.

use std::{collections::BTreeMap, convert::Infallible, num::NonZeroU32};

use rhapsode::{
    DocumentId, DurableText, Limits, Snapshot, Text, Writer,
    durable::{CommitStatus, Manifest, OperationId, Store, ViewVersion},
};

const DOCUMENT: DocumentId = DocumentId(7);
const BEA: &str = "☕ e\u{301}🐺lf";
const ADA: &str = "☕e\u{301}🐺lfa\0é";

fn released(name: &str) -> Vec<u8> {
    let hex = include_str!("fixtures/release-0.1.0.txt")
        .lines()
        .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
        .expect("named frame");
    (0..hex.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).expect("hex"))
        .collect()
}

fn operation(number: u32) -> OperationId {
    OperationId::new(NonZeroU32::new(number).expect("positive"))
}

struct Slot(Vec<u8>);

impl Store for Slot {
    type Error = Infallible;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Infallible> {
        Ok(Some(self.0.clone()))
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> Result<CommitStatus, Infallible> {
        if expected != Some(self.0.as_slice()) {
            return Ok(CommitStatus::Changed);
        }
        self.0 = next.to_vec();
        Ok(CommitStatus::Committed)
    }
}

#[test]
fn a_released_snapshot_restores_its_writer_and_serves_changes() {
    let limits = Limits::at_most(64);
    let frame = released("snapshot");
    let snapshot = Snapshot::from_bytes(&frame, limits).unwrap();
    assert_eq!(snapshot.to_bytes().unwrap(), frame);

    let mut bea = Text::restore(Writer::assume_exclusive(2), snapshot, limits).unwrap();
    assert_eq!(bea.text(), BEA);
    bea.insert(0, "a ").unwrap();
    let mut fresh = Text::new(DOCUMENT, Writer::assume_exclusive(3), limits);
    let history = bea.changes_since(&fresh.claim()).unwrap();
    fresh.receive_change(&history).unwrap();
    assert_eq!(fresh.snapshot(), bea.snapshot());
}

#[test]
fn a_released_checkpoint_keeps_its_text_receipts_and_order() {
    let limits = Limits::at_most(64);
    let quotas = BTreeMap::from([(1, 16), (2, 16)]);
    let manifest = Manifest::empty(DOCUMENT, quotas, limits, 8).unwrap();
    let writer = Writer::assume_exclusive(1);
    let mut ada = DurableText::open(&manifest, writer, Slot(released("checkpoint"))).unwrap();
    assert_eq!(ada.text(), ADA);

    // Each commit since the first edit advanced the view once.
    let view = ada.view_version();
    let first = ViewVersion {
        revision: view.revision - 3,
        ..view
    };
    let replayed = ada.insert(operation(1), first, 0, "a\0é").unwrap();
    assert_eq!((replayed.debit(), ada.view_version()), (3, view));
    assert_eq!(ada.text(), ADA);
    ada.insert(operation(3), view, 0, "!").unwrap();
    assert_eq!(ada.text(), format!("!{ADA}"));
}
