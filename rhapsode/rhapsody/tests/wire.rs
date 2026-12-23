//! Public record codecs against independent v1 frames and generated causal pairs.

use std::collections::BTreeMap;
use std::error::Error as _;
use std::fmt::Debug;
use std::rc::Rc;

use minerva::metis::{Dot, DotFun, DotMap, DotSet, HaveSetDecodeError};
use proptest::prelude::*;
use rhapsody::wire::{
    OwnedBytes, WireError, WireLimits, decode_register_change, decode_register_claim,
    decode_register_snapshot, decode_set_change, decode_set_claim, decode_set_snapshot,
    encode_register_change, encode_register_claim, encode_register_snapshot, encode_set_change,
    encode_set_claim, encode_set_snapshot,
};
use rhapsody::{
    Error, Identity, Limits, MultiValueRegister, ObservedSet, RegisterChange, RegisterClaim,
    RegisterSnapshot, Resource, SetChange, SetClaim, SetSnapshot, Writer,
};

type Bytes = Rc<[u8]>;

const ID: Identity = Identity::new(
    0x000102030405060708090a0b0c0d0e0f,
    0x101112131415161718191a1b1c1d1e1f,
    0x2021222324252627,
);
const LIMITS: WireLimits = WireLimits::new(8192, 64, Limits::new(128, 32, 512));

// One station at ID zero. Build independent frames, including invalid ones,
// without asking Minerva or Rhapsody to serialize any part of the fixture.
fn frame(family: u8, kind: u8, floor: u64, runs: &[(u64, u64)]) -> Vec<u8> {
    let mut bytes = b"RHAP".to_vec();
    bytes.extend([1, family, kind]);
    bytes.extend(0u8..40);
    bytes.extend([1, 0, 0, 0, 1]);
    bytes.extend(0u32.to_be_bytes());
    bytes.extend(floor.to_be_bytes());
    bytes.extend((runs.len() as u32).to_be_bytes());
    for (start, len) in runs {
        bytes.extend(start.to_be_bytes());
        bytes.extend(len.to_be_bytes());
    }
    bytes
}

fn register(kind: u8, rows: &[(u64, &[u8])]) -> Vec<u8> {
    bind(frame(1, kind, 3, &[]), rows)
}

fn bind(mut bytes: Vec<u8>, rows: &[(u64, &[u8])]) -> Vec<u8> {
    bytes.extend((rows.len() as u32).to_be_bytes());
    for (counter, value) in rows {
        bytes.extend(0u32.to_be_bytes());
        bytes.extend(counter.to_be_bytes());
        bytes.extend((value.len() as u32).to_be_bytes());
        bytes.extend(*value);
    }
    bytes
}

fn set(kind: u8, rows: &[(&[u8], &[u64])]) -> Vec<u8> {
    let mut bytes = frame(2, kind, 3, &[]);
    bytes.extend((rows.len() as u32).to_be_bytes());
    for (key, counters) in rows {
        bytes.extend((key.len() as u32).to_be_bytes());
        bytes.extend(*key);
        bytes.extend((counters.len() as u32).to_be_bytes());
        for counter in *counters {
            bytes.extend(0u32.to_be_bytes());
            bytes.extend(counter.to_be_bytes());
        }
    }
    bytes
}

fn fixture<T: Debug>(
    bytes: Vec<u8>,
    decode: fn(&[u8], WireLimits) -> Result<T, WireError>,
    encode: fn(&T) -> Result<Vec<u8>, WireError>,
) -> T {
    let mut exact = LIMITS;
    exact.frame_bytes = bytes.len();
    let record = decode(&bytes, exact).unwrap();
    assert_eq!(encode(&record).unwrap(), bytes);
    exact.frame_bytes -= 1;
    assert_eq!(decode(&bytes, exact).unwrap_err(), WireError::FrameTooLarge);
    for cut in 0..bytes.len() {
        assert!(
            decode(&bytes[..cut], LIMITS).is_err(),
            "accepted cut at {cut}"
        );
    }
    let mut extra = bytes;
    extra.push(0);
    assert_eq!(
        decode(&extra, LIMITS).unwrap_err(),
        WireError::TrailingBytes
    );
    record
}

#[test]
fn six_exact_frames_and_every_truncation() {
    let values: &[(u64, &[u8])] = &[(1, &[0, 255]), (3, &[0, 255])];
    let keys: &[(&[u8], &[u64])] = &[(b"", &[1, 3]), (&[255], &[2])];
    let register_change = fixture(
        register(1, values),
        decode_register_change::<Bytes>,
        encode_register_change,
    );
    let register_claim = fixture(
        frame(1, 2, 3, &[]),
        decode_register_claim,
        encode_register_claim,
    );
    let register_snapshot = fixture(
        register(3, values),
        decode_register_snapshot::<Bytes>,
        encode_register_snapshot,
    );
    assert_eq!(register_change.identity(), ID);
    assert_eq!(register_claim.identity(), ID);
    assert_eq!(register_snapshot.identity(), ID);
    assert_eq!(register_change.kernel(), register_snapshot.kernel());
    assert_eq!(register_change.kernel().context(), register_claim.context());
    let owner = MultiValueRegister::resume(
        register_snapshot,
        Writer::assume_exclusive(0),
        LIMITS.structural,
    )
    .unwrap();
    assert_eq!(
        owner
            .versions()
            .map(|(id, _)| id.dot().counter())
            .collect::<Vec<_>>(),
        [1, 3]
    );

    let set_change = fixture(set(1, keys), decode_set_change::<Bytes>, encode_set_change);
    let set_claim = fixture(frame(2, 2, 3, &[]), decode_set_claim, encode_set_claim);
    let set_snapshot = fixture(
        set(3, keys),
        decode_set_snapshot::<Bytes>,
        encode_set_snapshot,
    );
    assert_eq!(set_change.identity(), ID);
    assert_eq!(set_claim.identity(), ID);
    assert_eq!(set_snapshot.identity(), ID);
    assert_eq!(set_change.kernel(), set_snapshot.kernel());
    assert_eq!(set_change.kernel().context(), set_claim.context());
    let mut owner =
        ObservedSet::resume(set_snapshot, Writer::assume_exclusive(0), LIMITS.structural).unwrap();
    assert_eq!(owner.additions(&Bytes::from(&[][..])).count(), 2);
    let edit = owner.insert(Bytes::from(&[0][..])).unwrap();
    assert_eq!(edit.events()[0].dot(), Dot::from_parts(0, 4).unwrap());
}

#[test]
fn reject_mistagged_records_before_interpreting_the_body() {
    let bytes = register(1, &[]);
    assert_eq!(
        decode_set_change::<Bytes>(&bytes, LIMITS),
        Err(WireError::WrongFamily)
    );
    assert_eq!(
        decode_register_snapshot::<Bytes>(&bytes, LIMITS),
        Err(WireError::WrongKind)
    );
    assert_eq!(
        decode_register_claim(&bytes, LIMITS),
        Err(WireError::WrongKind)
    );
    assert_eq!(
        decode_register_claim(&frame(2, 2, 3, &[]), LIMITS),
        Err(WireError::WrongFamily)
    );
    for (offset, error) in [
        (0, WireError::InvalidMagic),
        (4, WireError::UnknownVersion(255)),
        (5, WireError::WrongFamily),
        (6, WireError::WrongKind),
        (
            47,
            WireError::ContextDecode(HaveSetDecodeError::UnknownVersion(255)),
        ),
    ] {
        let mut bad = bytes.clone();
        bad[offset] = 255;
        assert_eq!(decode_register_change::<Bytes>(&bad, LIMITS), Err(error));
    }
}

#[test]
fn reject_noncanonical_live_bindings_and_preserve_checked_import_witnesses() {
    for (first, second) in [(2, 2), (3, 1)] {
        assert_eq!(
            decode_register_change::<Bytes>(&register(1, &[(first, b"a"), (second, b"b")]), LIMITS),
            Err(WireError::NonAscending)
        );
        assert_eq!(
            decode_set_change::<Bytes>(&set(1, &[(b"x", &[first, second])]), LIMITS),
            Err(WireError::NonAscending)
        );
    }
    for key in [b"a", b"b"] {
        assert_eq!(
            decode_set_snapshot::<Bytes>(&set(3, &[(b"b", &[1]), (key, &[2])]), LIMITS),
            Err(WireError::NonAscending)
        );
    }
    assert_eq!(
        decode_set_change::<Bytes>(&set(1, &[(b"a", &[]), (b"b", &[1, 2])]), LIMITS),
        Err(WireError::EmptyAdditions)
    );
    assert_eq!(
        decode_set_change::<Bytes>(&set(1, &[(b"a", &[0])]), LIMITS),
        Err(WireError::ZeroCounter)
    );
    assert_eq!(
        decode_register_change::<Bytes>(&register(1, &[(0, b"")]), LIMITS),
        Err(WireError::ZeroCounter)
    );

    let collision = set(1, &[(b"a", &[1, 2]), (b"b", &[2])]);
    assert!(matches!(
        decode_set_change::<Bytes>(&collision, LIMITS),
        Err(WireError::Admission(Error::BindingConflict { element }))
            if element.identity() == ID && element.dot() == Dot::from_parts(0, 2).unwrap()
    ));
    for refusal in [
        decode_set_snapshot::<Bytes>(&set(3, &[(b"a", &[4])]), LIMITS).unwrap_err(),
        decode_register_change::<Bytes>(&register(1, &[(4, b"")]), LIMITS).unwrap_err(),
    ] {
        assert!(matches!(
            refusal,
            WireError::Admission(Error::UncoveredBinding { element })
                if element.identity() == ID && element.dot() == Dot::from_parts(0, 4).unwrap()
        ));
    }
}

fn limit(resource: Resource, limit: usize, required: u128) -> WireError {
    WireError::Admission(Error::LimitExceeded {
        resource,
        limit,
        required,
    })
}

#[test]
fn byte_and_live_limits_apply_to_each_item_and_the_whole_store() {
    let bytes = set(1, &[(b"", &[1]), (b"ab", &[2, 3])]);
    let values = register(3, &[(1, b""), (2, b"ab"), (3, b"")]);
    let exact = WireLimits::new(1024, 2, Limits::new(3, 1, 0));
    assert!(decode_set_change::<Bytes>(&bytes, exact).is_ok());
    assert!(decode_register_snapshot::<Bytes>(&values, exact).is_ok());
    let mut too_small = exact;
    too_small.item_bytes = 1;
    assert_eq!(
        decode_set_change::<Bytes>(&bytes, too_small),
        Err(WireError::ItemTooLarge)
    );
    assert_eq!(
        decode_register_snapshot::<Bytes>(&values, too_small),
        Err(WireError::ItemTooLarge)
    );
    let two = WireLimits::new(1024, 2, Limits::new(2, 1, 0));
    let live = limit(Resource::LiveBindings, 2, 3);
    assert!(live.source().is_none(), "it already prints as the refusal");
    assert_eq!(decode_set_change::<Bytes>(&bytes, two), Err(live.clone()));
    assert_eq!(decode_register_snapshot::<Bytes>(&values, two), Err(live));
    let empty = WireLimits::new(1024, 0, Limits::new(0, 1, 0));
    assert!(decode_set_change::<Bytes>(&set(1, &[]), empty).is_ok());
    assert!(decode_register_change::<Bytes>(&register(1, &[]), empty).is_ok());
}

#[test]
fn huge_declared_counts_cannot_reserve_or_expand_from_short_frames() {
    let max = u32::MAX;
    let mut context = frame(1, 2, 1, &[]);
    context[48..52].copy_from_slice(&max.to_be_bytes());
    assert_eq!(
        decode_register_claim(&context, LIMITS),
        Err(limit(Resource::ContextStations, 32, u128::from(max)))
    );
    let mut values = register(1, &[]);
    values[68..72].copy_from_slice(&max.to_be_bytes());
    let mut additions = set(1, &[(b"", &[1])]);
    additions[76..80].copy_from_slice(&max.to_be_bytes());
    let refusal = limit(Resource::LiveBindings, 128, u128::from(max));
    assert_eq!(
        decode_register_change::<Bytes>(&values, LIMITS),
        Err(refusal.clone())
    );
    assert_eq!(decode_set_change::<Bytes>(&additions, LIMITS), Err(refusal));

    let huge = WireLimits::new(1024, usize::MAX, Limits::new(usize::MAX, 1, 0));
    assert_eq!(
        decode_register_change::<Bytes>(&values, huge),
        Err(WireError::Truncated)
    );
    assert_eq!(
        decode_set_change::<Bytes>(&additions, huge),
        Err(WireError::Truncated)
    );
    let mut key = set(1, &[(b"", &[1])]);
    key[72..76].copy_from_slice(&max.to_be_bytes());
    assert_eq!(
        decode_set_change::<Bytes>(&key, LIMITS),
        Err(WireError::ItemTooLarge)
    );
    assert_eq!(
        decode_set_change::<Bytes>(&key, huge),
        Err(WireError::Truncated)
    );
}

#[test]
fn compact_context_never_enumerates_floors_and_charges_all_runs() {
    let no_exceptions = WireLimits::new(1024, 0, Limits::new(1, 1, 0));
    let mut bytes = frame(2, 3, u64::MAX, &[]);
    bytes.extend(1u32.to_be_bytes());
    bytes.extend(0u32.to_be_bytes());
    bytes.extend(1u32.to_be_bytes());
    bytes.extend(0u32.to_be_bytes());
    bytes.extend(u64::MAX.to_be_bytes());
    let snapshot = decode_set_snapshot::<Bytes>(&bytes, no_exceptions).unwrap();
    assert_eq!(encode_set_snapshot(&snapshot).unwrap(), bytes);
    let mut owner = ObservedSet::resume(
        snapshot,
        Writer::assume_exclusive(0),
        no_exceptions.structural,
    )
    .unwrap();
    assert_eq!(
        owner.insert(Bytes::from(&[][..])),
        Err(Error::CounterExhausted { station: 0 })
    );

    // Two runs expand to many more exceptions than the frame's byte length.
    let runs = frame(1, 2, 0, &[(2, 200), (204, 312)]);
    let claim = decode_register_claim(&runs, LIMITS).unwrap();
    assert_eq!(claim.context().exceptions_len(), 512);
    assert_eq!(encode_register_claim(&claim).unwrap(), runs);
    let short = WireLimits::new(1024, 0, Limits::new(0, 1, 511));
    assert_eq!(
        decode_register_claim(&runs, short),
        Err(limit(Resource::ContextExceptions, 511, 512))
    );
    let huge_run = frame(2, 2, 0, &[(2, u64::MAX - 1)]);
    assert_eq!(
        decode_set_claim(&huge_run, LIMITS),
        Err(limit(
            Resource::ContextExceptions,
            512,
            u128::from(u64::MAX - 1)
        ))
    );
    for bad in [
        frame(2, 2, 0, &[]),
        frame(2, 2, 0, &[(2, 0)]),
        frame(2, 2, 1, &[(2, 1)]),
        frame(2, 2, 0, &[(2, 2), (4, 1)]),
        frame(2, 2, 0, &[(u64::MAX, 2)]),
    ] {
        assert!(matches!(
            decode_set_claim(&bad, LIMITS),
            Err(WireError::ContextDecode(_))
        ));
    }
}

fn round_trip<T: Eq + Debug>(
    record: T,
    encode: fn(&T) -> Result<Vec<u8>, WireError>,
    decode: fn(&[u8], WireLimits) -> Result<T, WireError>,
    mutation: (usize, u8),
) {
    let mut bytes = encode(&record).unwrap();
    let decoded = decode(&bytes, LIMITS).unwrap();
    assert_eq!(decoded, record);
    assert_eq!(encode(&decoded).unwrap(), bytes);

    // Even if a mutation still describes a valid record, it must have
    // exactly one representation. Decoding cannot silently normalize it.
    let offset = mutation.0 % bytes.len();
    bytes[offset] ^= mutation.1;
    if let Ok(other) = decode(&bytes, LIMITS) {
        assert_eq!(encode(&other).unwrap(), bytes);
    }
}

proptest! {
    #[test]
    fn canonical_pairs_and_single_byte_mutations(
        object in any::<u128>(), domain in any::<u128>(), generation in any::<u64>(),
        events in prop::collection::vec((
            prop_oneof![0u32..6, Just(u32::MAX)],
            prop_oneof![1u64..30, Just(u64::MAX)],
            prop::option::of(prop::collection::vec(any::<u8>(), 0..12))
        ), 0..40),
        mutation in (any::<usize>(), 1u8..=255),
    ) {
        let id = Identity::new(object, domain, generation);
        let mut context = DotSet::new();
        let mut register = DotFun::new();
        let mut keys = BTreeMap::<Bytes, DotSet>::new();
        for (station, counter, value) in events {
            let dot = Dot::from_parts(station, counter).unwrap();
            if context.insert(dot) && let Some(value) = value {
                let bytes = Bytes::from(value);
                assert!(register.insert(dot, bytes.clone()));
                assert!(keys.entry(bytes).or_default().insert(dot));
            }
        }
        let set = DotMap::from_disjoint(keys).unwrap();
        let limits = LIMITS.structural;
        let register_change = RegisterChange::try_from_parts(id, register, context.clone(), limits).unwrap();
        let set_change = SetChange::try_from_parts(id, set, context.clone(), limits).unwrap();
        let register_snapshot = RegisterSnapshot::try_from_kernel(id, register_change.kernel().clone(), limits).unwrap();
        let set_snapshot = SetSnapshot::try_from_kernel(id, set_change.kernel().clone(), limits).unwrap();
        let register_claim = RegisterClaim::try_from_context(id, context.clone(), limits).unwrap();
        let set_claim = SetClaim::try_from_context(id, context, limits).unwrap();

        round_trip(register_change, encode_register_change, decode_register_change, mutation);
        round_trip(set_change, encode_set_change, decode_set_change, mutation);
        round_trip(register_claim, encode_register_claim, decode_register_claim, mutation);
        round_trip(set_claim, encode_set_claim, decode_set_claim, mutation);
        round_trip(register_snapshot, encode_register_snapshot, decode_register_snapshot, mutation);
        round_trip(set_snapshot, encode_set_snapshot, decode_set_snapshot, mutation);
    }
}

#[test]
fn every_bytes_type_reads_and_writes_the_same_frames() {
    fn check<B: OwnedBytes + Debug>() {
        let values: &[(u64, &[u8])] = &[(1, &[0, 255]), (3, &[])];
        let keys: &[(&[u8], &[u64])] = &[(b"", &[1]), (&[1, 0], &[3]), (&[2], &[2])];
        fixture(
            register(1, values),
            decode_register_change::<B>,
            encode_register_change,
        );
        fixture(
            register(3, values),
            decode_register_snapshot::<B>,
            encode_register_snapshot,
        );
        fixture(set(1, keys), decode_set_change::<B>, encode_set_change);
        fixture(set(3, keys), decode_set_snapshot::<B>, encode_set_snapshot);
    }
    check::<Rc<[u8]>>();
    #[cfg(target_has_atomic = "ptr")]
    check::<std::sync::Arc<[u8]>>();
    check::<Vec<u8>>();
    check::<Box<[u8]>>();
}

#[test]
fn a_register_change_from_0_1_0_still_decodes() {
    // Station 0 assigned three values and the second change was lost. 0.1.0 sent
    // the third as versions `{2, 3}`. It is now the whole state.
    let read = |bytes| {
        fixture(
            bytes,
            decode_register_change::<Bytes>,
            encode_register_change,
        )
    };
    let first = read(bind(frame(1, 1, 1, &[]), &[(1, b"a")]));
    let sparse = read(bind(frame(1, 1, 0, &[(2, 2)]), &[(3, b"c")]));
    let whole = read(register(1, &[(3, b"c")]));

    let mut peer = MultiValueRegister::new(ID, Writer::assume_exclusive(1), LIMITS.structural);
    peer.receive(&first).unwrap();
    peer.receive(&sparse).unwrap();
    assert_eq!(peer.versions().count(), 2);
    peer.receive(&whole).unwrap();
    assert_eq!(peer.versions().count(), 1);
}

#[cfg(target_has_atomic = "ptr")]
#[test]
fn shared_records_cross_threads_without_changing_the_wire_format() {
    use std::sync::Arc;

    let values: &[(u64, &[u8])] = &[(1, &[0, 255]), (3, &[])];
    let keys: &[(&[u8], &[u64])] = &[(b"", &[1, 3]), (&[255], &[2])];
    let reg = fixture(
        register(3, values),
        decode_register_snapshot::<Arc<[u8]>>,
        encode_register_snapshot,
    );
    let tags = fixture(
        set(3, keys),
        decode_set_snapshot::<Arc<[u8]>>,
        encode_set_snapshot,
    );
    let reg_change = fixture(
        register(1, values),
        decode_register_change::<Arc<[u8]>>,
        encode_register_change,
    );
    let set_change = fixture(
        set(1, keys),
        decode_set_change::<Arc<[u8]>>,
        encode_set_change,
    );
    std::thread::spawn(move || {
        let mut reg =
            MultiValueRegister::resume(reg, Writer::assume_exclusive(2), LIMITS.structural)
                .unwrap();
        let mut tags =
            ObservedSet::resume(tags, Writer::assume_exclusive(2), LIMITS.structural).unwrap();
        assert!(!reg.receive(&reg_change).unwrap().changed());
        assert!(!tags.receive(&set_change).unwrap().changed());
    })
    .join()
    .unwrap();
}
