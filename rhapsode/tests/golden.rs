//! The frame scripts that every binding runs against the same bytes.

use std::collections::BTreeMap;

use rhapsode::{DocumentId, FrameError, Limits, Rhapsode, Writer};

const DOCUMENT: DocumentId = DocumentId(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f);

fn replica(station: u32) -> Rhapsode {
    Rhapsode::new(
        DOCUMENT,
        Writer::assume_exclusive(station),
        Limits::default(),
    )
}

fn golden(fixture: &str) -> BTreeMap<&str, &str> {
    fixture
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split_once(' ').expect("name and hex"))
        .collect()
}

fn hex(frame: &[u8]) -> String {
    frame.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn golden_frames_match_every_binding() {
    let golden = golden(include_str!("fixtures/text-v1.txt"));
    let mut checked = 0;
    let mut check = |name: &str, frame: Result<Vec<u8>, FrameError>| {
        let hex = hex(&frame.unwrap());
        assert_eq!(golden.get(name), Some(&hex.as_str()), "{name}");
        checked += 1;
    };

    let (mut ada, mut bea) = (replica(0x1011_1213), replica(7));
    let insert = ada.insert(0, "a🐺").unwrap();
    check("insert", insert.to_bytes());
    bea.receive_change(&insert).unwrap();
    let replace = ada.replace(1..2, "e\u{301}").unwrap();
    check("replace", replace.to_bytes());
    let concurrent = bea.insert(0, "☕ ").unwrap();
    check("concurrent", concurrent.to_bytes());
    bea.receive_change(&replace).unwrap();
    ada.receive_change(&concurrent).unwrap();
    assert_eq!(
        (ada.text(), bea.text()),
        ("☕ ae\u{301}".into(), ada.text())
    );
    check("claim", bea.claim().to_bytes());
    let current = ada.changes_since(&bea.claim()).unwrap();
    check("current", current.to_bytes());
    let fresh = replica(0).claim();
    check("fresh-claim", fresh.to_bytes());
    let history = ada.changes_since(&fresh).unwrap();
    check("history", history.to_bytes());
    check("snapshot", ada.snapshot().to_bytes());
    assert_eq!(checked, golden.len());
}

#[cfg(feature = "collections")]
#[test]
fn golden_collection_frames_match_every_binding() {
    use rhapsode::collections::{
        Identity, Limits, MultiValueRegister, ObservedSet, RegisterEdit, SetEdit, SyncLimits,
        Writer, wire,
    };

    let golden = golden(include_str!("fixtures/collections-v1.txt"));
    let mut checked = 0;
    let mut check = |name: &str, frame: Result<Vec<u8>, wire::WireError>| {
        let frame = frame.unwrap();
        assert_eq!(golden.get(name), Some(&hex(&frame).as_str()), "{name}");
        checked += 1;
        frame
    };
    let id = Identity::new(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f, 7, 3);
    let limits = Limits::default();
    let sync = SyncLimits::new(65_536, limits);
    let policy = wire::WireLimits::new(4096, 128, limits);

    let register = |station| MultiValueRegister::new(id, Writer::assume_exclusive(station), limits);
    let (mut ada, mut bea) = (register(0x1011_1213), register(7));
    let edit = ada.assign(b"draft".to_vec()).unwrap();
    let assign = check(
        "register-assign",
        wire::encode_register_change(edit.change()),
    );
    let edit = bea.assign(b"\xff\0".to_vec()).unwrap();
    let concurrent = check(
        "register-concurrent",
        wire::encode_register_change(edit.change()),
    );
    ada.receive(&wire::decode_register_change(&concurrent, policy).unwrap())
        .unwrap();
    bea.receive(&wire::decode_register_change(&assign, policy).unwrap())
        .unwrap();
    let claim = check("register-claim", wire::encode_register_claim(&bea.claim()));
    let edit = ada
        .apply_batch([RegisterEdit::Clear, RegisterEdit::Assign(vec![])], 2)
        .unwrap();
    check(
        "register-batch",
        wire::encode_register_change(edit.change()),
    );
    let claim = wire::decode_register_claim(&claim, policy).unwrap();
    let answer = ada.changes_since(&claim, sync).unwrap();
    check(
        "register-delta",
        wire::encode_register_change(answer.change()),
    );
    let snapshot = check(
        "register-snapshot",
        wire::encode_register_snapshot(&ada.snapshot()),
    );
    assert_eq!(
        wire::decode_register_snapshot(&snapshot, policy),
        Ok(ada.snapshot())
    );
    let edit = ada.assign(b"final".to_vec()).unwrap();
    check(
        "register-latest",
        wire::encode_register_change(edit.change()),
    );

    let set = |station| ObservedSet::new(id, Writer::assume_exclusive(station), limits);
    let (mut ada, mut bea) = (set(0x1011_1213), set(7));
    let edit = ada.insert(b"k".to_vec()).unwrap();
    let insert = check("set-insert", wire::encode_set_change(edit.change()));
    bea.receive(&wire::decode_set_change(&insert, policy).unwrap())
        .unwrap();
    let edit = bea.insert(b"k".to_vec()).unwrap();
    let concurrent = check("set-concurrent", wire::encode_set_change(edit.change()));
    let batch = [
        SetEdit::Remove(b"k".to_vec()),
        SetEdit::Insert(b"k\0".to_vec()),
        SetEdit::Insert(vec![]),
    ];
    let edit = ada.apply_batch(batch, 3).unwrap();
    check("set-batch", wire::encode_set_change(edit.change()));
    let claim = check("set-claim", wire::encode_set_claim(&bea.claim()));
    let claim = wire::decode_set_claim(&claim, policy).unwrap();
    let answer = ada.changes_since(&claim, sync).unwrap();
    check("set-delta", wire::encode_set_change(answer.change()));
    ada.receive(&wire::decode_set_change(&concurrent, policy).unwrap())
        .unwrap();
    let snapshot = check("set-snapshot", wire::encode_set_snapshot(&ada.snapshot()));
    assert_eq!(
        wire::decode_set_snapshot(&snapshot, policy),
        Ok(ada.snapshot())
    );
    assert_eq!(checked, golden.len());
}
