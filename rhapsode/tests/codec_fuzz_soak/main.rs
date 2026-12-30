//! Intensive decoder/codec fuzz soak and cross-target determinism verification.
//!
//! Exercises `peek`, `Claim`, `Change`, `Snapshot`, `Frames`, collection frames,
//! and `DurableText` checkpoint + WAL journal readers across thousands of random,
//! truncated, spliced, and valid-CRC32/CRC32C re-sealed inputs, asserting:
//! - zero panics,
//! - exact canonical round-trip on every accepted wire frame, and
//! - strict limit enforcement.
//!
//! Also runs the `no_std` + `alloc` multi-station scenario natively and asserts
//! its exact byte length and SHA-256 against the golden vector differentially
//! verified across `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu`, and
//! freestanding `wasm32-unknown-unknown` (`--no-default-features`).

extern crate alloc;

mod scenario;

use std::cell::RefCell;
use std::rc::Rc;

use rhapsode::collections::{
    CollectionLimits, Frame, FrameLimits, MapChange, MapClaim, MapSnapshot, MultiValueRegister,
    ObservedMap, ObservedSet, RegisterChange, RegisterClaim, RegisterSnapshot, SetChange, SetClaim,
    SetSnapshot,
};
use rhapsode::domain::{Domain, DomainLimits, Frames, Scope};
use rhapsode::durable::{CommitStatus, DurableText, Manifest, OperationId, Store};
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, Text, TextError, TextLimits};
use rhapsode::{FrameError, Writer, peek};

struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() % (upper as u64)) as usize
        }
    }

    fn byte(&mut self) -> u8 {
        (self.next_u64() & 0xff) as u8
    }

    fn fill(&mut self, buf: &mut [u8]) {
        for slot in buf {
            *slot = self.byte();
        }
    }
}

fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(u32::MAX, |crc, &byte| {
        let step = |crc, _| (crc >> 1) ^ (0xedb8_8320 * (crc & 1));
        (0..8).fold(crc ^ u32::from(byte), step)
    })
}

fn crc32c(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(u32::MAX, |crc, &byte| {
        let step = |crc, _| (crc >> 1) ^ (0x82f6_3b78 * (crc & 1));
        (0..8).fold(crc ^ u32::from(byte), step)
    })
}

fn seal(mut payload: Vec<u8>) -> Vec<u8> {
    let sum = crc32(&payload);
    payload.extend_from_slice(&sum.to_be_bytes());
    payload
}

fn reseal(mut frame: Vec<u8>) -> Vec<u8> {
    if frame.len() >= 4 {
        let body_len = frame.len() - 4;
        let sum = crc32(&frame[..body_len]);
        frame[body_len..].copy_from_slice(&sum.to_be_bytes());
    }
    frame
}

fn read_u32(bytes: &[u8], off: &mut usize) -> u32 {
    let val = u32::from_be_bytes(bytes[*off..*off + 4].try_into().unwrap());
    *off += 4;
    val
}

fn read_u64(bytes: &[u8], off: &mut usize) -> u64 {
    let val = u64::from_be_bytes(bytes[*off..*off + 8].try_into().unwrap());
    *off += 8;
    val
}

/// Independent retained-budget oracle for a canonical Text Claim frame.
fn claim_required_retained(buf: &[u8]) -> u128 {
    let body = &buf[23..buf.len() - 4];
    let mut off = 0usize;
    let held_count = read_u32(body, &mut off) as usize;
    let mut total = 0u128;
    let mut max_end = 0u128;
    for _ in 0..held_count {
        let _station = read_u32(body, &mut off);
        let counter = u128::from(read_u64(body, &mut off));
        total += counter;
        max_end = max_end.max(counter);
    }
    let removed_count = read_u32(body, &mut off) as usize;
    let mut removed_total = 0u128;
    for _ in 0..removed_count {
        let _station = read_u32(body, &mut off);
        let first = u128::from(read_u64(body, &mut off));
        let len = u128::from(read_u32(body, &mut off));
        removed_total += len;
        max_end = max_end.max(first + len - 1);
    }
    assert_eq!(off, body.len(), "Claim body not fully consumed by oracle");
    total.max(removed_total).max(max_end)
}

/// Independent retained-budget oracle for a canonical Text Change or Snapshot frame.
fn change_required_retained(buf: &[u8]) -> u128 {
    let body = &buf[23..buf.len() - 4];
    let mut off = 0usize;
    let inserted_count = read_u32(body, &mut off) as usize;
    let mut total = 0u128;
    let mut max_reach = 0u128;
    for _ in 0..inserted_count {
        let _station = read_u32(body, &mut off);
        let first_counter = u128::from(read_u64(body, &mut off));
        let first_tick = u128::from(read_u64(body, &mut off));
        let anchor_tag = body[off];
        off += 1;
        if anchor_tag != 0 {
            let _anchor_station = read_u32(body, &mut off);
            let anchor_counter = u128::from(read_u64(body, &mut off));
            max_reach = max_reach.max(anchor_counter);
        }
        let content_tag = body[off];
        off += 1;
        let len = if content_tag == 0 {
            u128::from(read_u32(body, &mut off))
        } else {
            let byte_len = read_u32(body, &mut off) as usize;
            let text = core::str::from_utf8(&body[off..off + byte_len]).unwrap();
            off += byte_len;
            text.chars().count() as u128
        };
        total += len;
        max_reach = max_reach
            .max(first_counter + len - 1)
            .max(first_tick + len - 1);
    }
    let removed_count = read_u32(body, &mut off) as usize;
    for _ in 0..removed_count {
        let _station = read_u32(body, &mut off);
        let first = u128::from(read_u64(body, &mut off));
        let len = u128::from(read_u32(body, &mut off));
        total += len;
        max_reach = max_reach.max(first + len - 1);
    }
    assert_eq!(off, body.len(), "Change body not fully consumed by oracle");
    total.max(max_reach)
}

fn assert_canonical_change_bytes(buf: &[u8], encoded: &[u8]) {
    match buf.get(6) {
        Some(&1) => assert_eq!(encoded, buf, "noncanonical Change accepted"),
        Some(&3) => {
            let mut as_snapshot = encoded.to_vec();
            assert!(
                as_snapshot.len() >= 11,
                "encoded Change shorter than envelope"
            );
            as_snapshot[6] = 3;
            let as_snapshot = reseal(as_snapshot);
            assert_eq!(
                as_snapshot.as_slice(),
                buf,
                "noncanonical or bad-checksum Snapshot-as-Change accepted"
            );
        }
        other => panic!("unexpected frame kind decoded as Change: {other:?}"),
    }
}

fn mutate_body(rng: &mut Rng, base: &[u8]) -> Vec<u8> {
    let mut buf = base.to_vec();
    match rng.range(5) {
        // Flip 1..=4 bits anywhere in the body (including the trailing bytes).
        0 if !buf.is_empty() => {
            let flips = 1 + rng.range(4);
            for _ in 0..flips {
                let idx = rng.range(buf.len());
                buf[idx] ^= 1u8 << rng.range(8);
            }
        }
        // Overwrite any byte (including the final 4 bytes) with a boundary value.
        1 if !buf.is_empty() => {
            const INTERESTING: [u8; 8] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x7f, 0x80, 0xff];
            let idx = rng.range(buf.len());
            buf[idx] = INTERESTING[rng.range(INTERESTING.len())];
        }
        // Truncate to a random length.
        2 if !buf.is_empty() => {
            let new_len = rng.range(buf.len());
            buf.truncate(new_len);
        }
        // Append random bytes at a random offset.
        3 => {
            let at = rng.range(buf.len() + 1);
            let extra = 1 + rng.range(16);
            let mut add = vec![0u8; extra];
            rng.fill(&mut add);
            buf.splice(at..at, add);
        }
        // Delete a slice from anywhere in the body.
        4 if buf.len() > 1 => {
            let start = rng.range(buf.len());
            let del = 1 + rng.range((buf.len() - start).min(12));
            buf.drain(start..start + del);
        }
        _ => {}
    }
    buf
}

fn seal_wal_record(checkpoint_prefix: &[u8], record_body: &[u8]) -> Vec<u8> {
    let mut head = Vec::with_capacity(checkpoint_prefix.len() + 8 + record_body.len() + 4);
    head.extend_from_slice(checkpoint_prefix);
    let seal_bytes: [u8; 4] = head[head.len() - 4..].try_into().unwrap();
    let body_len = u32::try_from(record_body.len()).unwrap();
    let mut lead_in = [0u8; 8];
    lead_in[..4].copy_from_slice(&seal_bytes);
    lead_in[4..8].copy_from_slice(&body_len.to_be_bytes());
    let lead_crc = crc32(&lead_in);

    let rec_start = head.len();
    head.extend_from_slice(&body_len.to_be_bytes());
    head.extend_from_slice(&lead_crc.to_be_bytes());
    head.extend_from_slice(record_body);
    let mut crc_in = Vec::with_capacity(4 + (head.len() - rec_start));
    crc_in.extend_from_slice(&seal_bytes);
    crc_in.extend_from_slice(&head[rec_start..]);
    let rec_crc = crc32c(&crc_in);
    head.extend_from_slice(&rec_crc.to_be_bytes());
    head
}

fn mutate(rng: &mut Rng, corpus: &[Vec<u8>], reseal_crc: bool) -> Vec<u8> {
    let base = &corpus[rng.range(corpus.len())];
    let mut buf = base.clone();
    let mode = rng.range(6);
    match mode {
        // Flip 1..=4 bits inside the body.
        0 if buf.len() > 4 => {
            let flips = 1 + rng.range(4);
            for _ in 0..flips {
                let idx = rng.range(buf.len() - 4);
                buf[idx] ^= 1u8 << rng.range(8);
            }
        }
        // Overwrite a byte with interesting boundary values.
        1 if buf.len() > 4 => {
            const INTERESTING: [u8; 8] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x7f, 0x80, 0xff];
            let idx = rng.range(buf.len() - 4);
            buf[idx] = INTERESTING[rng.range(INTERESTING.len())];
        }
        // Truncate to a random length.
        2 if !buf.is_empty() => {
            let new_len = rng.range(buf.len());
            buf.truncate(new_len);
        }
        // Append random trailing bytes before CRC.
        3 => {
            let insert_at = buf.len().saturating_sub(4);
            let extra = 1 + rng.range(24);
            let mut tail = vec![0u8; extra];
            rng.fill(&mut tail);
            buf.splice(insert_at..insert_at, tail);
        }
        // Splice prefix of one frame with suffix of another.
        4 if corpus.len() > 1 => {
            let other = &corpus[rng.range(corpus.len())];
            let cut_a = rng.range(buf.len() + 1);
            let cut_b = rng.range(other.len() + 1);
            buf.truncate(cut_a);
            buf.extend_from_slice(&other[cut_b..]);
        }
        // Delete a slice from the middle.
        5 if buf.len() > 8 => {
            let start = rng.range(buf.len() - 4);
            let del = 1 + rng.range((buf.len() - 4 - start).min(16));
            buf.drain(start..start + del);
        }
        _ => {}
    }
    if reseal_crc && buf.len() >= 4 {
        reseal(buf)
    } else {
        buf
    }
}

#[test]
fn fuzz_soak_text_decoders_never_panic_and_enforce_canonicality_and_limits() {
    let doc = DocumentId(42);
    let limits = TextLimits::default().with_max_retained(64);
    let tight = TextLimits::default().with_max_retained(8);

    let mut a = Text::new(doc, Writer::assume_exclusive(1), limits);
    let mut b = Text::new(doc, Writer::assume_exclusive(2), limits);
    let empty_claim = a.claim().to_bytes().unwrap();
    let empty_snap = a.snapshot().to_bytes().unwrap();
    a.insert(0, "hello 🦀 world").unwrap();
    let chg_a = a.changes_since(&b.claim()).unwrap().to_bytes().unwrap();
    b.insert(0, "éé").unwrap();
    let claim_b = b.claim().to_bytes().unwrap();
    let chg_b = b.changes_since(&a.claim()).unwrap().to_bytes().unwrap();
    a.receive(&Change::from_bytes(&chg_b, limits).unwrap())
        .unwrap();
    a.delete(2..6).unwrap();
    let del_chg = a.changes_since(&b.claim()).unwrap().to_bytes().unwrap();
    let snap_a = a.snapshot().to_bytes().unwrap();
    let claim_a = a.claim().to_bytes().unwrap();

    // Explicit exact-limit (8 retained) and one-over-limit (9 retained) checks across
    // Claim, Change, and Snapshot under `tight` (max_retained = 8).
    let mut exact = Text::new(doc, Writer::assume_exclusive(3), limits);
    exact.insert(0, "12345678").unwrap();
    let exact_claim = exact.claim().to_bytes().unwrap();
    let exact_chg = exact
        .changes_since(&Text::new(doc, Writer::assume_exclusive(4), limits).claim())
        .unwrap()
        .to_bytes()
        .unwrap();
    let exact_snap = exact.snapshot().to_bytes().unwrap();
    let mut over_one = Text::new(doc, Writer::assume_exclusive(3), limits);
    over_one.insert(0, "123456789").unwrap();
    let over_one_claim = over_one.claim().to_bytes().unwrap();
    let over_one_chg = over_one
        .changes_since(&Text::new(doc, Writer::assume_exclusive(4), limits).claim())
        .unwrap()
        .to_bytes()
        .unwrap();
    let over_one_snap = over_one.snapshot().to_bytes().unwrap();

    for frame in [&empty_claim, &claim_b, &exact_claim] {
        let ct = Claim::from_bytes(frame, tight).expect("in-limit Claim must pass tight limits");
        assert_eq!(ct.to_bytes().unwrap(), *frame);
    }
    for frame in [&over_one_claim, &claim_a] {
        assert!(matches!(
            Claim::from_bytes(frame, tight),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: 8,
                ..
            }))
        ));
    }
    for frame in [&empty_snap, &chg_b, &exact_chg, &exact_snap] {
        let ct = Change::from_bytes(frame, tight).expect("in-limit Change must pass tight limits");
        assert_canonical_change_bytes(frame, &ct.to_bytes().unwrap());
    }
    for frame in [&over_one_chg, &over_one_snap, &chg_a, &snap_a] {
        assert!(matches!(
            Change::from_bytes(frame, tight),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: 8,
                ..
            }))
        ));
    }
    for frame in [&empty_snap, &exact_snap] {
        let st =
            Snapshot::from_bytes(frame, tight).expect("in-limit Snapshot must pass tight limits");
        assert_eq!(st.to_bytes().unwrap(), *frame);
    }
    for frame in [&over_one_snap, &snap_a] {
        assert!(matches!(
            Snapshot::from_bytes(frame, tight),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: 8,
                ..
            }))
        ));
    }

    let corpus = vec![
        empty_claim,
        empty_snap,
        chg_a,
        claim_b,
        chg_b,
        del_chg,
        snap_a,
        claim_a,
    ];

    let mut rng = Rng::new(0x1111_2222_3333_4444);
    let mut accepted_claims = 0usize;
    let mut accepted_changes = 0usize;
    let mut accepted_snapshots = 0usize;

    let check_all = |buf: &[u8],
                     accepted_claims: &mut usize,
                     accepted_changes: &mut usize,
                     accepted_snapshots: &mut usize| {
        let _ = peek(buf);

        if let Ok(claim) = Claim::from_bytes(buf, limits) {
            *accepted_claims += 1;
            assert_eq!(
                claim.to_bytes().unwrap(),
                buf,
                "noncanonical Claim accepted"
            );
            let required = claim_required_retained(buf);
            assert!(
                required <= limits.max_retained() as u128,
                "Claim exceeded limits ({required} > {})",
                limits.max_retained()
            );
            if required > tight.max_retained() as u128 {
                assert!(matches!(
                    Claim::from_bytes(buf, tight),
                    Err(FrameError::Invalid(TextError::LimitExceeded {
                        limit: 8,
                        ..
                    }))
                ));
            } else {
                let ct =
                    Claim::from_bytes(buf, tight).expect("in-budget Claim must pass tight limits");
                assert_eq!(ct.to_bytes().unwrap(), buf);
            }
        }

        if let Ok(change) = Change::from_bytes(buf, limits) {
            *accepted_changes += 1;
            assert_canonical_change_bytes(buf, &change.to_bytes().unwrap());
            let required = change_required_retained(buf);
            assert!(
                required <= limits.max_retained() as u128,
                "Change exceeded limits ({required} > {})",
                limits.max_retained()
            );
            if required > tight.max_retained() as u128 {
                assert!(matches!(
                    Change::from_bytes(buf, tight),
                    Err(FrameError::Invalid(TextError::LimitExceeded {
                        limit: 8,
                        ..
                    }))
                ));
            } else {
                let ct = Change::from_bytes(buf, tight)
                    .expect("in-budget Change must pass tight limits");
                assert_canonical_change_bytes(buf, &ct.to_bytes().unwrap());
            }
        }

        if let Ok(snap) = Snapshot::from_bytes(buf, limits) {
            *accepted_snapshots += 1;
            assert_eq!(
                snap.to_bytes().unwrap(),
                buf,
                "noncanonical Snapshot accepted"
            );
            let required = change_required_retained(buf);
            assert!(
                required <= limits.max_retained() as u128,
                "Snapshot exceeded limits ({required} > {})",
                limits.max_retained()
            );
            let restored = Text::restore(snap.clone(), Writer::assume_exclusive(99), limits)
                .expect("decoded Snapshot must restore cleanly");
            assert_eq!(restored.snapshot().to_bytes().unwrap(), buf);
            if required > tight.max_retained() as u128 {
                assert!(matches!(
                    Snapshot::from_bytes(buf, tight),
                    Err(FrameError::Invalid(TextError::LimitExceeded {
                        limit: 8,
                        ..
                    }))
                ));
            } else {
                let st = Snapshot::from_bytes(buf, tight)
                    .expect("in-budget Snapshot must pass tight limits");
                assert_eq!(st.to_bytes().unwrap(), buf);
                assert!(Text::restore(st, Writer::assume_exclusive(98), tight).is_ok());
            }
        }
    };

    // 1. Seed corpus sanity.
    for frame in &corpus {
        check_all(
            frame,
            &mut accepted_claims,
            &mut accepted_changes,
            &mut accepted_snapshots,
        );
    }

    // 2. Pure random byte streams.
    for _ in 0..1_000 {
        let len = rng.range(192);
        let mut buf = vec![0u8; len];
        rng.fill(&mut buf);
        check_all(
            &buf,
            &mut accepted_claims,
            &mut accepted_changes,
            &mut accepted_snapshots,
        );
    }

    // 3. Valid-header + valid-CRC32 random bodies for every Text kind (1=Change, 2=Claim, 3=Snapshot).
    for kind in [1u8, 2u8, 3u8] {
        for _ in 0..600 {
            let body_len = rng.range(160);
            let mut raw = Vec::with_capacity(7 + 16 + body_len + 4);
            raw.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
            raw.extend_from_slice(&doc.0.to_be_bytes());
            let start = raw.len();
            raw.resize(start + body_len, 0);
            rng.fill(&mut raw[start..]);
            let frame = seal(raw);
            check_all(
                &frame,
                &mut accepted_claims,
                &mut accepted_changes,
                &mut accepted_snapshots,
            );
        }
    }

    // 4. Structured mutations of valid corpus frames (both raw and valid-CRC32 re-sealed).
    for i in 0..3_000 {
        let buf = mutate(&mut rng, &corpus, i % 4 != 0);
        check_all(
            &buf,
            &mut accepted_claims,
            &mut accepted_changes,
            &mut accepted_snapshots,
        );
    }

    assert!(accepted_claims >= 3);
    assert!(accepted_changes >= 5);
    assert!(accepted_snapshots >= 2);
}

#[test]
fn fuzz_soak_domain_and_collection_decoders_never_panic_and_enforce_canonicality() {
    let scope = Scope {
        object: 11,
        domain: 22,
        generation: 33,
    };
    let bounds = FrameLimits::default()
        .with_max_stations(8)
        .with_max_runs(32)
        .with_max_live(32)
        .with_max_item_bytes(64);
    let tight = FrameLimits::default()
        .with_max_stations(2)
        .with_max_runs(4)
        .with_max_live(4)
        .with_max_item_bytes(8);
    let rec_frames = Frames::records(bounds.max_bytes());

    let mut reg = MultiValueRegister::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let reg_chg = reg
        .assign(b"alpha".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    let reg_clm = reg.claim().to_bytes(bounds).unwrap();
    let reg_snp = reg.snapshot().to_bytes(bounds).unwrap();

    let mut set = ObservedSet::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let set_chg = set
        .insert(b"key1".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    set.insert(b"key2".to_vec()).unwrap();
    set.remove(&b"key1".to_vec()).unwrap();
    let set_clm = set.claim().to_bytes(bounds).unwrap();
    let set_snp = set.snapshot().to_bytes(bounds).unwrap();

    let mut map = ObservedMap::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let map_chg = map
        .put(b"k".to_vec(), b"val".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    let map_clm = map.claim().to_bytes(bounds).unwrap();
    let map_snp = map.snapshot().to_bytes(bounds).unwrap();

    let mut dom = Domain::<Vec<u8>>::new(DomainLimits::default());
    let w1 = Writer::assume_exclusive(1);
    let w2 = Writer::assume_exclusive(2);
    let (d1, r1) = dom.write(&w1, b"rec1".to_vec(), []).unwrap();
    r1.commit().unwrap();
    dom.write(&w2, b"rec2".to_vec(), [d1])
        .unwrap()
        .1
        .commit()
        .unwrap();
    let dom_clm = rec_frames.encode_claim(scope, &dom.claim()).unwrap();
    let dom_abr = rec_frames
        .encode_claim(scope, &dom.abridged_claim())
        .unwrap();
    let dom_chg = rec_frames
        .encode_change(
            scope,
            &dom.changes_since(&Domain::<Vec<u8>>::new(DomainLimits::default()).claim()),
        )
        .unwrap();
    let dom_snp = rec_frames.encode_snapshot(scope, &dom.snapshot()).unwrap();

    // Explicit tight-limit boundary and over-limit checks across Register, Set, and Map.
    assert_eq!(
        RegisterClaim::from_bytes(&reg_clm, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        reg_clm
    );
    assert_eq!(
        RegisterChange::<Vec<u8>>::from_bytes(&reg_chg, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        reg_chg
    );
    assert_eq!(
        RegisterSnapshot::<Vec<u8>>::from_bytes(&reg_snp, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        reg_snp
    );
    assert_eq!(
        SetClaim::from_bytes(&set_clm, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        set_clm
    );
    assert_eq!(
        SetChange::<Vec<u8>>::from_bytes(&set_chg, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        set_chg
    );
    assert_eq!(
        SetSnapshot::<Vec<u8>>::from_bytes(&set_snp, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        set_snp
    );
    assert_eq!(
        MapClaim::from_bytes(&map_clm, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        map_clm
    );
    assert_eq!(
        MapChange::<Vec<u8>, Vec<u8>>::from_bytes(&map_chg, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        map_chg
    );
    assert_eq!(
        MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(&map_snp, tight)
            .unwrap()
            .to_bytes(tight)
            .unwrap(),
        map_snp
    );

    // Build frames within `bounds` that exceed `tight` (item > 8 bytes, or > 2 stations).
    let mut reg_big = MultiValueRegister::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let reg_big_chg = reg_big
        .assign(b"0123456789ab".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    let reg_big_snp = reg_big.snapshot().to_bytes(bounds).unwrap();
    for s in 2..=3u32 {
        let mut p = MultiValueRegister::new(
            scope,
            Writer::assume_exclusive(s),
            CollectionLimits::default(),
        );
        p.assign(vec![s as u8]).unwrap();
        let d = p.changes_since(&reg_big.claim()).unwrap();
        reg_big.receive(&d).unwrap();
    }
    let reg_big_clm = reg_big.claim().to_bytes(bounds).unwrap();
    assert_eq!(
        RegisterChange::<Vec<u8>>::from_bytes(&reg_big_chg, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        RegisterSnapshot::<Vec<u8>>::from_bytes(&reg_big_snp, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        RegisterClaim::from_bytes(&reg_big_clm, tight),
        Err(FrameError::InvalidFormat)
    );

    let mut set_big = ObservedSet::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let set_big_chg = set_big
        .insert(b"0123456789ab".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    let set_big_snp = set_big.snapshot().to_bytes(bounds).unwrap();
    for s in 2..=3u32 {
        let mut p = ObservedSet::new(
            scope,
            Writer::assume_exclusive(s),
            CollectionLimits::default(),
        );
        p.insert(vec![s as u8]).unwrap();
        let d = p.changes_since(&set_big.claim()).unwrap();
        set_big.receive(&d).unwrap();
    }
    let set_big_clm = set_big.claim().to_bytes(bounds).unwrap();
    assert_eq!(
        SetChange::<Vec<u8>>::from_bytes(&set_big_chg, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        SetSnapshot::<Vec<u8>>::from_bytes(&set_big_snp, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        SetClaim::from_bytes(&set_big_clm, tight),
        Err(FrameError::InvalidFormat)
    );

    let mut map_big = ObservedMap::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let map_big_chg = map_big
        .put(b"k".to_vec(), b"0123456789ab".to_vec())
        .unwrap()
        .change()
        .to_bytes(bounds)
        .unwrap();
    let map_big_snp = map_big.snapshot().to_bytes(bounds).unwrap();
    for s in 2..=3u32 {
        let mut p = ObservedMap::new(
            scope,
            Writer::assume_exclusive(s),
            CollectionLimits::default(),
        );
        p.put(vec![s as u8], vec![s as u8]).unwrap();
        let d = p.changes_since(&map_big.claim()).unwrap();
        map_big.receive(&d).unwrap();
    }
    let map_big_clm = map_big.claim().to_bytes(bounds).unwrap();
    assert_eq!(
        MapChange::<Vec<u8>, Vec<u8>>::from_bytes(&map_big_chg, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(&map_big_snp, tight),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        MapClaim::from_bytes(&map_big_clm, tight),
        Err(FrameError::InvalidFormat)
    );

    let corpus = vec![
        reg_chg, reg_clm, reg_snp, set_chg, set_clm, set_snp, map_chg, map_clm, map_snp, dom_clm,
        dom_abr, dom_chg, dom_snp,
    ];

    let check_all = |buf: &[u8]| {
        let _ = peek(buf);

        if let Ok((s, clm)) = rec_frames.decode_claim(buf) {
            assert_eq!(rec_frames.encode_claim(s, &clm).unwrap(), buf);
        }
        if let Ok((s, chg)) = rec_frames.decode_change::<Vec<u8>>(buf) {
            assert_canonical_change_bytes(buf, &rec_frames.encode_change(s, &chg).unwrap());
        }
        if let Ok((s, snp)) = rec_frames.decode_snapshot::<Vec<u8>>(buf) {
            assert_eq!(rec_frames.encode_snapshot(s, &snp).unwrap(), buf);
        }

        if let Ok(v) = RegisterClaim::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = RegisterClaim::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }
        if let Ok(v) = RegisterChange::<Vec<u8>>::from_bytes(buf, bounds) {
            assert_canonical_change_bytes(buf, &v.to_bytes(bounds).unwrap());
            if let Ok(vt) = RegisterChange::<Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_canonical_change_bytes(buf, &vt.to_bytes(tight).unwrap());
            }
        }
        if let Ok(v) = RegisterSnapshot::<Vec<u8>>::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = RegisterSnapshot::<Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }

        if let Ok(v) = SetClaim::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = SetClaim::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }
        if let Ok(v) = SetChange::<Vec<u8>>::from_bytes(buf, bounds) {
            assert_canonical_change_bytes(buf, &v.to_bytes(bounds).unwrap());
            if let Ok(vt) = SetChange::<Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_canonical_change_bytes(buf, &vt.to_bytes(tight).unwrap());
            }
        }
        if let Ok(v) = SetSnapshot::<Vec<u8>>::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = SetSnapshot::<Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }

        if let Ok(v) = MapClaim::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = MapClaim::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }
        if let Ok(v) = MapChange::<Vec<u8>, Vec<u8>>::from_bytes(buf, bounds) {
            assert_canonical_change_bytes(buf, &v.to_bytes(bounds).unwrap());
            if let Ok(vt) = MapChange::<Vec<u8>, Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_canonical_change_bytes(buf, &vt.to_bytes(tight).unwrap());
            }
        }
        if let Ok(v) = MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(buf, bounds) {
            assert_eq!(v.to_bytes(bounds).unwrap(), buf);
            if let Ok(vt) = MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(buf, tight) {
                assert!(buf.len() <= tight.max_bytes());
                assert_eq!(vt.to_bytes(tight).unwrap(), buf);
            }
        }
    };

    for frame in &corpus {
        check_all(frame);
    }

    let mut rng = Rng::new(0x5555_6666_7777_8888);

    // Valid-header + valid-CRC32 random bodies across families 1..=5 and kinds 1..=4.
    for family in [1u8, 2u8, 3u8, 5u8] {
        for kind in [1u8, 2u8, 3u8, 4u8] {
            for _ in 0..150 {
                let body_len = rng.range(160);
                let mut raw = Vec::with_capacity(7 + 40 + body_len + 4);
                raw.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, family, kind]);
                raw.extend_from_slice(&scope.object.to_be_bytes());
                raw.extend_from_slice(&scope.domain.to_be_bytes());
                raw.extend_from_slice(&scope.generation.to_be_bytes());
                let start = raw.len();
                raw.resize(start + body_len, 0);
                rng.fill(&mut raw[start..]);
                check_all(&seal(raw));
            }
        }
    }

    // Structured mutations (raw + re-sealed) across all collection and domain frames.
    for i in 0..3_000 {
        let buf = mutate(&mut rng, &corpus, i % 4 != 0);
        check_all(&buf);
    }
}

struct MemStore {
    head: Rc<RefCell<Option<Vec<u8>>>>,
    allow_append: bool,
}

impl Store for MemStore {
    type Error = core::convert::Infallible;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.head.borrow().clone())
    }

    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        let mut slot = self.head.borrow_mut();
        if slot.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        *slot = Some(next.to_vec());
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, expected: &[u8], record: &[u8]) -> Result<bool, Self::Error> {
        if !self.allow_append {
            return Ok(false);
        }
        let mut slot = self.head.borrow_mut();
        if slot.as_deref() != Some(expected) {
            return Ok(false);
        }
        slot.as_mut().unwrap().extend_from_slice(record);
        Ok(true)
    }
}

#[test]
fn fuzz_soak_durable_checkpoint_and_wal_readers_never_panic() {
    let doc = DocumentId(77);
    let station = 1u32;
    let peer_station = 2u32;
    let limits = TextLimits::default().with_max_retained(32);
    let manifest =
        Manifest::empty(doc, [(station, 16), (peer_station, 16)].into(), limits, 16).unwrap();

    let cell = Rc::new(RefCell::new(None));
    let mut writer = DurableText::create(
        manifest.clone(),
        Writer::assume_exclusive(station),
        MemStore {
            head: Rc::clone(&cell),
            allow_append: true,
        },
    )
    .unwrap();
    let ckpt_empty = cell.borrow().clone().unwrap();
    let snap_empty = writer.snapshot().clone();

    let op1 = OperationId::new(core::num::NonZeroU32::new(1).unwrap());
    let v0 = writer.view_version();
    writer.replace(op1, v0, 0..0, "hello").unwrap();
    let ckpt_with_wal1 = cell.borrow().clone().unwrap();
    let snap_wal1 = writer.snapshot().clone();

    let mut peer = Text::new(doc, Writer::assume_exclusive(peer_station), limits);
    peer.insert(0, "🌍").unwrap();
    let peer_change = peer.changes_since(&writer.claim()).unwrap();
    writer.receive(&peer_change).unwrap();
    let ckpt_with_wal2 = cell.borrow().clone().unwrap();
    let snap_wal2 = writer.snapshot().clone();

    let op2 = OperationId::new(core::num::NonZeroU32::new(2).unwrap());
    let v2 = writer.view_version();
    writer.replace(op2, v2, 1..3, "!").unwrap();
    let ckpt_with_wal3 = cell.borrow().clone().unwrap();
    let snap_wal3 = writer.snapshot().clone();

    // Force a fresh compacted checkpoint by reopening and committing without append.
    let cell_compact = Rc::new(RefCell::new(Some(ckpt_with_wal3.clone())));
    let mut compact_writer = DurableText::open(
        manifest.clone(),
        Writer::assume_exclusive(station),
        MemStore {
            head: Rc::clone(&cell_compact),
            allow_append: false,
        },
    )
    .unwrap();
    let op3 = OperationId::new(core::num::NonZeroU32::new(3).unwrap());
    let vc = compact_writer.view_version();
    compact_writer.replace(op3, vc, 0..1, "Z").unwrap();
    let ckpt_compacted = cell_compact.borrow().clone().unwrap();
    let snap_compacted = compact_writer.snapshot().clone();

    let expected_snaps = [snap_empty, snap_wal1, snap_wal2, snap_wal3, snap_compacted];
    let corpus = vec![
        ckpt_empty.clone(),
        ckpt_with_wal1,
        ckpt_with_wal2,
        ckpt_with_wal3,
        ckpt_compacted,
    ];
    let ckpt_prefix = &ckpt_empty[..ckpt_empty.len() - 24];

    let mut rng = Rng::new(0x9999_aaaa_bbbb_cccc);
    let mut opened_ok = 0usize;

    let try_open = |bytes: Vec<u8>, opened_ok: &mut usize| -> Option<Snapshot> {
        let store = MemStore {
            head: Rc::new(RefCell::new(Some(bytes))),
            allow_append: false,
        };
        if let Ok(mut opened) =
            DurableText::open(manifest.clone(), Writer::assume_exclusive(station), store)
        {
            *opened_ok += 1;
            let snap_bytes = opened.snapshot().to_bytes().unwrap();
            let round = Snapshot::from_bytes(&snap_bytes, limits).unwrap();
            assert_eq!(round.to_bytes().unwrap(), snap_bytes);
            opened.reload().unwrap();
            return Some(opened.snapshot().clone());
        }
        None
    };

    for (head, expected) in corpus.iter().zip(&expected_snaps) {
        let recovered =
            try_open(head.clone(), &mut opened_ok).expect("every valid durable seed must open");
        assert_eq!(recovered, *expected, "recovered seed snapshot diverged");
    }
    assert_eq!(
        opened_ok,
        corpus.len(),
        "every valid durable seed must open"
    );

    // 1. Mutated checkpoints and checkpoint+WAL heads (raw and re-sealed).
    for i in 0..1_200 {
        let buf = mutate(&mut rng, &corpus, i % 3 == 0);
        try_open(buf, &mut opened_ok);
    }

    // 2. Valid header + exact manifest prefix + mutated checkpoint tail with valid length & CRC32.
    for _ in 0..600 {
        let tail_len = rng.range(160);
        let mut raw = Vec::with_capacity(ckpt_prefix.len() + tail_len + 4);
        raw.extend_from_slice(ckpt_prefix);
        let start = raw.len();
        raw.resize(start + tail_len, 0);
        rng.fill(&mut raw[start..]);
        let body_len = u32::try_from(raw.len() - 27).unwrap();
        raw[23..27].copy_from_slice(&body_len.to_be_bytes());
        try_open(seal(raw), &mut opened_ok);
    }

    // 3. Valid checkpoint followed by valid-CRC32-lead + valid-CRC32C-checksum random WAL record.
    for _ in 0..600 {
        let body_len = rng.range(128);
        let mut body = vec![0u8; body_len];
        rng.fill(&mut body);
        try_open(seal_wal_record(&ckpt_empty, &body), &mut opened_ok);
    }

    // 4. Record-aware structured mutations of a real WAL record body (including the trailing
    // bytes), re-sealed with valid lead CRC-32 and chained CRC-32C so mutations reach deep
    // journal decode and replay checks.
    let wal1_body = &corpus[1][ckpt_empty.len() + 8..corpus[1].len() - 4];
    assert_eq!(
        seal_wal_record(&ckpt_empty, wal1_body),
        corpus[1],
        "WAL resealer must reproduce the exact original head"
    );
    for _ in 0..600 {
        let mutated_body = mutate_body(&mut rng, wal1_body);
        try_open(seal_wal_record(&ckpt_empty, &mutated_body), &mut opened_ok);
    }
}

#[test]
fn golden_determinism_transcript_matches_pinned_vector() {
    // Sanity-check the in-file SHA-256 against the NIST "abc" test vector.
    assert_eq!(
        scenario::sha256(b"abc"),
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad,
        ]
    );

    // Golden length and SHA-256 verified natively on `aarch64-apple-darwin` and
    // `x86_64-unknown-linux-gnu`, and differentially verified bit-for-bit against
    // freestanding `wasm32-unknown-unknown` (`--no-default-features`) under Node.js
    // WebAssembly by including `scenario.rs` in a `no_std` cdylib.
    const EXPECTED_LEN: usize = 44_122;
    const EXPECTED_SHA256: [u8; 32] = [
        0xfc, 0x7c, 0xd0, 0x66, 0x3c, 0xec, 0x52, 0xd4, 0x93, 0x2a, 0x8a, 0x96, 0xf9, 0xe2, 0xd7,
        0x95, 0x66, 0x7b, 0xfb, 0x55, 0xb6, 0xa7, 0x99, 0x66, 0x45, 0xa7, 0x12, 0xbe, 0xec, 0x03,
        0x16, 0xf9,
    ];

    let transcript = scenario::run_determinism_transcript();
    assert_eq!(
        transcript.len(),
        EXPECTED_LEN,
        "determinism transcript length drifted"
    );
    assert_eq!(
        scenario::sha256(&transcript),
        EXPECTED_SHA256,
        "determinism transcript bytes diverged from pinned golden"
    );
}
