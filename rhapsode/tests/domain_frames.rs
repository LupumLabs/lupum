//! The frames of a domain and of the collections: their bytes, the one spelling of each value, and
//! their bounds.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::rc::Rc;
use std::sync::Arc;

use proptest::prelude::*;
use proptest::test_runner::TestRunner;
use rhapsode::collections::{
    self, Frame, FrameLimits, Map, MapChange, MapSnapshot, Register, RegisterChange, Set,
};
use rhapsode::domain::{
    Canonical, Change, Claim, Digest, Domain, DomainLimits, Dot, DotRuns, Fingerprint, Frames,
    Holdings, Record, Run, Scope, Told, Writer,
};
use rhapsode::text;
use rhapsode::{Family, FrameError, Kind, peek};

/// It is spelled 0, 1, 2 and so on up to 39.
const SCOPE: Scope = Scope {
    object: 0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f,
    domain: 0x1011_1213_1415_1617_1819_1a1b_1c1d_1e1f,
    generation: 0x2021_2223_2425_2627,
};
const FRAMES: Frames = Frames::records(1 << 20);
const RECORDS: Codec = Codec::Records(FRAMES);

const CHANGE: u8 = 1;
const CLAIM: u8 = 2;
const SNAPSHOT: u8 = 3;
const ABRIDGED: u8 = 4;

type Entry = collections::Entry<Vec<u8>, Vec<u8>>;

/// What writes and reads the frames of one family, here with byte strings for records.
#[derive(Clone, Copy)]
enum Codec {
    Register(FrameLimits),
    Set(FrameLimits),
    Map(FrameLimits),
    Records(Frames),
}

/// The code, name and frames of each family.
fn families() -> [(u8, Family, Codec); 4] {
    let bounds = FrameLimits::default();
    [
        (1, Family::Register, Codec::Register(bounds)),
        (2, Family::Set, Codec::Set(bounds)),
        (3, Family::Map, Codec::Map(bounds)),
        (5, Family::Records, RECORDS),
    ]
}

fn sealed(payload: &[u8]) -> Vec<u8> {
    let crc = payload.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xedb8_8320 * (crc & 1))
        })
    });
    [payload, &(!crc).to_be_bytes()].concat()
}

/// The same frame with a checksum that does not hold.
fn damaged(frame: &[u8]) -> Vec<u8> {
    let (last, rest) = frame.split_last().unwrap();
    [rest, &[last ^ 1]].concat()
}

/// The same frame with one more byte in its body.
fn longer(frame: &[u8]) -> Vec<u8> {
    sealed(&[&frame[..frame.len() - 4], &[0]].concat())
}

fn framed(family: u8, kind: u8, body: &[u8]) -> Vec<u8> {
    let scope: Vec<u8> = (0..40).collect();
    sealed(&[b"RHAP\x01", &[family, kind][..], &scope, body].concat())
}

fn counted(rows: &[Vec<u8>]) -> Vec<u8> {
    [&(rows.len() as u32).to_be_bytes()[..], &rows.concat()].concat()
}

/// A station and two numbers, which is a run in one place and a digest in another.
type Row = (u32, u64, u64);

fn table(rows: &[Row]) -> Vec<u8> {
    let row = |&(station, one, two): &Row| {
        [
            &station.to_be_bytes()[..],
            &one.to_be_bytes(),
            &two.to_be_bytes(),
        ]
        .concat()
    };
    counted(&rows.iter().map(row).collect::<Vec<_>>())
}

fn tagged(station: u32, counter: u64, tag: u8, rest: &[u8]) -> Vec<u8> {
    let [station, counter] = [&station.to_be_bytes()[..], &counter.to_be_bytes()];
    [station, counter, &[tag], rest].concat()
}

fn live(station: u32, counter: u64, item: &[u8]) -> Vec<u8> {
    let len = (item.len() as u32).to_be_bytes();
    tagged(station, counter, 1, &[&len, item].concat())
}

fn withheld(station: u32, counter: u64) -> Vec<u8> {
    tagged(station, counter, 0, &[0xab; 8])
}

fn change(runs: &[Row], rows: &[Vec<u8>]) -> Vec<u8> {
    [table(runs), counted(rows)].concat()
}

fn claim(runs: &[Row], digests: &[Row]) -> Vec<u8> {
    [table(runs), table(digests)].concat()
}

fn abridged(runs: &[Row], digests: &[Row]) -> Vec<u8> {
    [vec![0xcd; 8], claim(runs, digests)].concat()
}

#[derive(Clone, Debug, PartialEq)]
enum Said {
    Change(Change<Vec<u8>>),
    Snapshot(Change<Vec<u8>>),
    Claim(Claim),
}

fn encode(codec: Codec, scope: Scope, said: &Said) -> Result<Vec<u8>, FrameError> {
    match (codec, said) {
        (Codec::Register(bounds), _) => encode_view::<Vec<u8>, Register>(bounds, scope, said),
        (Codec::Set(bounds), _) => encode_view::<Vec<u8>, Set>(bounds, scope, said),
        (Codec::Map(bounds), _) => encode_view::<Entry, Map>(bounds, scope, said),
        (Codec::Records(frames), Said::Change(change)) => frames.encode_change(scope, change),
        (Codec::Records(frames), Said::Snapshot(state)) => frames.encode_snapshot(scope, state),
        (Codec::Records(frames), Said::Claim(claim)) => frames.encode_claim(scope, claim),
    }
}

/// The frame of a collection with this family, whose records have the spellings said.
fn encode_view<R: Canonical, F>(
    bounds: FrameLimits,
    scope: Scope,
    said: &Said,
) -> Result<Vec<u8>, FrameError>
where
    collections::Change<R, F>: Frame,
    collections::Snapshot<R, F>: Frame,
    collections::Claim<F>: Frame,
{
    match said {
        Said::Change(change) => {
            let read = |item: &Vec<u8>| R::decode(item).unwrap();
            let change = mapped(change.spans(), change.told(), read);
            collections::Change::<R, F>::new(scope, change).to_bytes(bounds)
        }
        // No one makes a snapshot but a replica, or whoever reads one.
        Said::Snapshot(state) => {
            let state = Said::Change(state.clone());
            let mut frame = encode_view::<R, F>(self::bounds([usize::MAX; 4]), scope, &state)?;
            frame[6] = SNAPSHOT;
            let frame = sealed(&frame[..frame.len() - 4]);
            let endless = self::bounds([usize::MAX; 4]);
            let state = collections::Snapshot::<R, F>::from_bytes(&frame, endless);
            state.unwrap().to_bytes(bounds)
        }
        Said::Claim(Claim::Exact(holdings)) => {
            collections::Claim::<F>::new(scope, holdings.clone()).to_bytes(bounds)
        }
        Said::Claim(Claim::Abridged { .. }) => panic!("a collection has no abridged claim"),
    }
}

type Heard = Result<(Scope, Said), FrameError>;

/// What each decoder answers: that of changes, which reads snapshots too, of claims and snapshots.
fn heard(codec: Codec, bytes: &[u8]) -> [Heard; 3] {
    let (change, claim, snapshot) = match codec {
        Codec::Register(bounds) => return view_heard::<Vec<u8>, Register>(bounds, bytes),
        Codec::Set(bounds) => return view_heard::<Vec<u8>, Set>(bounds, bytes),
        Codec::Map(bounds) => return view_heard::<Entry, Map>(bounds, bytes),
        Codec::Records(frames) => (
            frames.decode_change(bytes),
            frames.decode_claim(bytes),
            frames.decode_snapshot(bytes),
        ),
    };
    [
        change.map(|(scope, change)| (scope, Said::Change(change))),
        claim.map(|(scope, claim)| (scope, Said::Claim(claim))),
        snapshot.map(|(scope, snapshot)| (scope, Said::Snapshot(snapshot))),
    ]
}

fn view_heard<R: Canonical, F>(bounds: FrameLimits, bytes: &[u8]) -> [Heard; 3]
where
    collections::Change<R, F>: Frame,
    collections::Snapshot<R, F>: Frame,
    collections::Claim<F>: Frame,
{
    use collections::{Change, Claim, Snapshot};
    let change = Change::<R, F>::from_bytes(bytes, bounds);
    let claim = Claim::<F>::from_bytes(bytes, bounds);
    let snapshot = Snapshot::<R, F>::from_bytes(bytes, bounds);
    [
        change.map(|change| (change.scope(), Said::Change(records(&change)))),
        claim.map(|claim| {
            let holdings = claim.holdings().clone();
            (claim.scope(), Said::Claim(self::Claim::Exact(holdings)))
        }),
        snapshot.map(|state| (state.scope(), Said::Snapshot(records(&state.into())))),
    ]
}

/// The change of a collection as one of a domain, with the spellings of its records.
fn records<R: Canonical, F>(change: &collections::Change<R, F>) -> Change<Vec<u8>> {
    mapped(change.spans(), change.told(), |record| {
        let mut spelling = Vec::new();
        record.encode(&mut spelling);
        spelling
    })
}

/// A change of these parts with other records.
fn mapped<A, B>(spans: &DotRuns, told: &BTreeMap<Dot, Told<A>>, to: impl Fn(&A) -> B) -> Change<B> {
    let told = told.iter().map(|(&dot, told)| match told {
        Told::Live(record) => (dot, Told::Live(to(record))),
        Told::Withheld(print) => (dot, Told::Withheld(*print)),
    });
    Change::from_parts(spans.clone(), told.collect()).unwrap()
}

/// What the change says that is read from a snapshot.
fn as_change(snapshot: Heard) -> Heard {
    snapshot.map(|(scope, said)| match said {
        Said::Snapshot(state) => (scope, Said::Change(state)),
        other => panic!("no snapshot: {other:?}"),
    })
}

/// What the decoder for its kind makes of a frame.
fn decode(codec: Codec, frame: &[u8]) -> Heard {
    let [change, claim, snapshot] = heard(codec, frame);
    match frame[6] {
        CHANGE => change,
        CLAIM | ABRIDGED => claim,
        SNAPSHOT => snapshot,
        kind => panic!("no decoder is for {kind}"),
    }
}

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn runs(runs: &[Row]) -> DotRuns {
    let run = |&(station, first, last): &Row| Run::new(dot(station, first), dot(station, last));
    runs.iter().map(|row| run(row).unwrap()).collect()
}

fn holdings(seen: &[Row], digests: &[Row]) -> Holdings {
    let digest = |&(station, live, sum): &Row| (station, Digest::new(live, sum));
    Holdings::from_parts(runs(seen), digests.iter().map(digest).collect())
}

/// Spaces are for the reader.
fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<_> = text
        .chars()
        .filter_map(|digit| digit.to_digit(16))
        .collect();
    let bytes = digits.chunks(2).map(|pair| (16 * pair[0] + pair[1]) as u8);
    bytes.collect()
}

/// One value of each kind, and its body written out by hand. Its items are entries of a map too.
fn samples() -> [(u8, Said, Vec<u8>); 4] {
    let spans = runs(&[(1, 1, 4), (9, 2, 2)]);
    let live = |station, counter, item: &[u8]| (dot(station, counter), Told::Live(item.to_vec()));
    let print = Fingerprint::from_bits(0x1112_1314_1516_1718);
    let told = [
        (dot(1, 2), Told::Withheld(print)),
        live(1, 4, b"\0\0\0\x01ab"),
        live(9, 2, b"\0\0\0\0"),
    ];
    let change = Change::from_parts(spans.clone(), told.into()).unwrap();
    let whole = [live(1, 4, b"\0\0\0\x01ab"), live(9, 2, b"\0\0\0\0")];
    let snapshot = Change::from_parts(spans, whole.into()).unwrap();
    let exact = holdings(
        &[(1, 1, 4), (9, 2, 2)],
        &[(1, 4, 0x2122_2324_2526_2728), (9, 1, 0x3132_3334_3536_3738)],
    );
    let part = holdings(&[(1, 1, 4), (9, 1, 2)], &[(9, 2, 0x3132_3334_3536_3738)]);
    let whole = Fingerprint::from_bits(0x4142_4344_4546_4748);
    let change_body = "
        00000002  00000001 0000000000000001 0000000000000004
                  00000009 0000000000000002 0000000000000002
        00000003  00000001 0000000000000002 00 1112131415161718
                  00000001 0000000000000004 01 00000006 00000001 6162
                  00000009 0000000000000002 01 00000004 00000000";
    let claim_body = "
        00000002  00000001 0000000000000001 0000000000000004
                  00000009 0000000000000002 0000000000000002
        00000002  00000001 0000000000000004 2122232425262728
                  00000009 0000000000000001 3132333435363738";
    let snapshot_body = "
        00000002  00000001 0000000000000001 0000000000000004
                  00000009 0000000000000002 0000000000000002
        00000002  00000001 0000000000000004 01 00000006 00000001 6162
                  00000009 0000000000000002 01 00000004 00000000";
    let abridged_body = "
        4142434445464748
        00000002  00000001 0000000000000001 0000000000000004
                  00000009 0000000000000001 0000000000000002
        00000001  00000009 0000000000000002 3132333435363738";
    [
        (CHANGE, Said::Change(change), hex(change_body)),
        (CLAIM, Said::Claim(Claim::Exact(exact)), hex(claim_body)),
        (SNAPSHOT, Said::Snapshot(snapshot), hex(snapshot_body)),
        (
            ABRIDGED,
            Said::Claim(Claim::Abridged { part, whole }),
            hex(abridged_body),
        ),
    ]
}

/// The samples of every family, each with its codec and kind.
fn sample_frames() -> impl Iterator<Item = (Codec, u8, Vec<u8>)> {
    families().into_iter().flat_map(|(code, family, codec)| {
        let known = move |kind: u8| kind != ABRIDGED || family == Family::Records;
        let samples = samples().into_iter().filter(move |sample| known(sample.0));
        samples.map(move |(kind, _, body)| (codec, kind, framed(code, kind, &body)))
    })
}

#[test]
fn each_kind_has_these_bytes_in_each_family() {
    for (code, family, frames) in families() {
        for (kind, said, body) in samples() {
            let frame = framed(code, kind, &body);
            if kind == ABRIDGED && family != Family::Records {
                let unknown = FrameError::UnknownKind { family, kind };
                assert_eq!(decode(frames, &frame), Err(unknown));
            } else {
                assert_eq!(encode(frames, SCOPE, &said).as_ref(), Ok(&frame));
                assert_eq!(decode(frames, &frame), Ok((SCOPE, said)));
            }
        }
    }
}

#[test]
fn a_frame_is_read_only_as_its_own_family_and_kind() {
    let names = [
        Family::Register,
        Family::Set,
        Family::Map,
        Family::Text,
        Family::Records,
    ];
    let kinds = [Kind::Change, Kind::Claim, Kind::Snapshot];
    for (own, _, frames) in families() {
        for (code, family) in (1..).zip(names) {
            for (kind, _, body) in samples() {
                let frame = framed(code, kind, &body);
                let known = kind != ABRIDGED || family == Family::Records;
                let refusal = match kind {
                    ABRIDGED if !known => FrameError::UnknownKind { family, kind },
                    ABRIDGED => FrameError::Unexpected {
                        family,
                        kind: Kind::AbridgedClaim,
                    },
                    _ => FrameError::Unexpected {
                        family,
                        kind: kinds[usize::from(kind) - 1],
                    },
                };
                // An abridged claim is read with the claims.
                let reader = if kind == ABRIDGED { CLAIM } else { kind };
                let answers = heard(frames, &frame);
                let state = (code, reader) == (own, SNAPSHOT);
                let state = state.then(|| as_change(answers[2].clone()));
                for (decoder, heard) in (1..).zip(answers) {
                    if known && (code, reader) == (own, decoder) {
                        assert!(heard.is_ok(), "{heard:?}");
                    } else if let (CHANGE, Some(change)) = (decoder, &state) {
                        assert_eq!(heard, *change);
                    } else {
                        assert_eq!(heard, Err(refusal.clone()));
                    }
                }
            }
        }
        let other = sealed(b"RHAP\x03\x01\x01");
        let refusal = Err(FrameError::UnknownVersion(3));
        assert_eq!(heard(frames, &other), [(); 3].map(|()| refusal.clone()));
    }
}

#[test]
fn every_cut_and_every_flipped_bit_is_refused() {
    for (codec, kind, frame) in sample_frames() {
        let refused = |bytes: &[u8], magic: bool| {
            let error = if magic {
                FrameError::ChecksumMismatch
            } else {
                FrameError::InvalidFormat
            };
            let expected = [(); 3].map(|()| Err(error.clone()));
            assert_eq!(heard(codec, bytes), expected, "{kind}: {bytes:x?}");
        };
        for cut in 0..frame.len() {
            refused(&frame[..cut], cut >= 4);
        }
        for bit in 0..8 * frame.len() {
            let mut flipped = frame.clone();
            flipped[bit / 8] ^= 1 << (bit % 8);
            refused(&flipped, bit >= 8 * 4);
        }
        // A checksum over the rest does not make up for what is missing.
        for cut in 7..frame.len() - 4 {
            let short = sealed(&frame[..cut]);
            assert_eq!(decode(codec, &short), Err(FrameError::InvalidFormat));
        }
        let longer = decode(codec, &longer(&frame));
        assert_eq!(longer, Err(FrameError::InvalidFormat));
    }
}

/// Seals a payload, and holds whatever reads it to spelling it the same way.
fn has_one_spelling(codec: Codec, payload: &[u8]) -> bool {
    let frame = sealed(payload);
    let mut read = false;
    let [change, claim, snapshot] = heard(codec, &frame);
    // A change that was read from a snapshot is spelled as a change.
    let state = change.is_ok() && frame[6] == SNAPSHOT;
    if state {
        assert_eq!(change, as_change(snapshot.clone()));
    }
    let change = (!state).then_some(change);
    for (scope, said) in change.into_iter().chain([claim, snapshot]).flatten() {
        assert_eq!(encode(codec, scope, &said).as_ref(), Ok(&frame));
        read = true;
    }
    read
}

#[test]
fn what_another_bit_turns_a_frame_into_has_one_spelling_too() {
    for (codec, kind, frame) in sample_frames() {
        let mut read = 0;
        for bit in 0..8 * (frame.len() - 4) {
            let mut payload = frame[..frame.len() - 4].to_vec();
            payload[bit / 8] ^= 1 << (bit % 8);
            read += usize::from(has_one_spelling(codec, &payload));
        }
        // Every bit of a scope, item, print or sum is free.
        assert!(read > 8 * 40, "{kind}: {read}");
    }
}

#[test]
fn a_peek_says_whom_a_frame_is_for() {
    for (_, kind, frame) in sample_frames() {
        let header = peek(&frame).unwrap();
        assert_eq!([header.family as u8, header.kind as u8], [frame[5], kind]);
        assert_eq!(header.scope, SCOPE);
        // It needs no more than this, and verifies nothing.
        let end = 7 + 40;
        assert_eq!(peek(&frame[..end]), Ok(header));
        for cut in 0..end {
            assert_eq!(peek(&frame[..cut]), Err(FrameError::InvalidFormat));
        }
    }
}

/// A record that no one may read.
#[derive(Debug, PartialEq, Eq)]
struct Unread;

impl Record for Unread {
    fn fingerprint(&self) -> Fingerprint {
        unreachable!()
    }
}

impl Canonical for Unread {
    fn encode(&self, _: &mut Vec<u8>) {
        unreachable!()
    }

    fn decode(_: &[u8]) -> Option<Self> {
        panic!("a record was read")
    }
}

#[test]
fn whoever_takes_one_family_reads_no_body_of_another() {
    let many: Vec<Row> = (1..=1_000).map(|at| (at, 1, 1)).collect();
    let rows: Vec<_> = (1..=1_000).map(|at| live(at, 1, &[0; 4])).collect();
    let body = change(&many, &rows);
    let edits = |kind| families().map(|(code, family, _)| (code, family, kind));
    for (code, family, kind) in [Kind::Change, Kind::Snapshot].into_iter().flat_map(edits) {
        let frame = framed(code, kind as u8, &body);
        let unexpected = FrameError::Unexpected { family, kind };
        let limits = text::TextLimits::MAX.with_max_retained(0);
        let usage = allocation_counter::measure(|| {
            let heard = text::Change::from_bytes(&frame, limits);
            assert_eq!(heard, Err(unexpected.clone()));
            if family != Family::Register {
                let heard = RegisterChange::<Unread>::from_bytes(&frame, FrameLimits::default());
                assert_eq!(heard, Err(unexpected));
            }
        });
        assert_eq!(usage.count_total, 0, "{family:?}: {usage:?}");
    }
}

#[test]
fn any_other_spelling_is_refused() {
    let runs = [(1, 1, 4), (1, 6, 6), (2, 1, 1)];
    let rows = [live(1, 2, b"a"), live(1, 6, b"b"), live(2, 1, b"")];
    let good = change(&runs, &rows);
    let with_runs = |runs: &[Row]| change(runs, &[]);
    let with_row = |row: Vec<u8>| change(&runs, &[row]);
    let fewer = |mut body: Vec<u8>, at: usize| {
        body[at + 3] -= 1;
        body
    };
    let changes = [
        ("stations descend", with_runs(&[(2, 1, 1), (1, 1, 4)])),
        ("runs descend", with_runs(&[(1, 6, 6), (1, 1, 4)])),
        ("runs repeat", with_runs(&[(1, 1, 4), (1, 1, 4)])),
        ("runs overlap", with_runs(&[(1, 1, 4), (1, 4, 6)])),
        ("runs touch", with_runs(&[(1, 1, 4), (1, 5, 6)])),
        ("a run is reversed", with_runs(&[(1, 4, 1)])),
        ("a run starts at zero", with_runs(&[(1, 0, 4)])),
        ("a run is zero", with_runs(&[(1, 0, 0)])),
        ("too few runs are declared", fewer(good.clone(), 0)),
        (
            "rows descend",
            change(&runs, &[live(1, 6, b"b"), live(1, 2, b"a")]),
        ),
        (
            "rows repeat",
            change(&runs, &[live(1, 2, b"a"), live(1, 2, b"a")]),
        ),
        ("a row is in a gap", with_row(live(1, 5, b""))),
        ("a row is past the runs", with_row(live(1, 7, b""))),
        ("a row is of no station told", with_row(live(3, 1, b""))),
        ("a row is zero", with_row(live(1, 0, b""))),
        ("a third tag is live", with_row(tagged(1, 2, 2, &[0; 4]))),
        ("a third tag withholds", with_row(tagged(1, 2, 2, &[0; 8]))),
        ("too few rows are declared", fewer(good.clone(), 64)),
    ];
    let withheld = with_row(withheld(1, 2));
    for kind in [CHANGE, SNAPSHOT] {
        assert!(decode(RECORDS, &framed(5, kind, &good)).is_ok());
        for (flaw, body) in &changes {
            let heard = decode(RECORDS, &framed(5, kind, body));
            assert_eq!(heard, Err(FrameError::InvalidFormat), "{flaw}");
        }
        // As a snapshot, the decoder of a change refuses it too.
        let [change, _, snapshot] = heard(RECORDS, &framed(5, kind, &withheld));
        assert_eq!((change.is_ok(), snapshot.is_ok()), (kind == CHANGE, false));
    }

    let [prefixes, gap] = [&[(1, 1, 4), (2, 1, 1)][..], &[(1, 1, 4), (1, 6, 6)]];
    let claims = [
        ("stations descend", prefixes, &[(2, 1, 9), (1, 1, 9)][..]),
        ("stations repeat", prefixes, &[(1, 1, 9), (1, 1, 9)]),
        ("nothing is live", prefixes, &[(1, 0, 0)]),
        ("more are live than seen", prefixes, &[(1, 5, 9)]),
        ("a station is unseen", prefixes, &[(3, 1, 9)]),
        ("runs touch", &[(1, 1, 4), (1, 5, 6)], &[]),
    ];
    for (kind, body) in [
        (CLAIM, claim as fn(&[Row], &[Row]) -> _),
        (ABRIDGED, abridged),
    ] {
        let decode = |body: Vec<u8>| decode(RECORDS, &framed(5, kind, &body));
        assert!(decode(body(prefixes, &[(1, 4, 0), (2, 1, 9)])).is_ok());
        for (flaw, runs, digests) in claims {
            let heard = decode(body(runs, digests));
            assert_eq!(heard, Err(FrameError::InvalidFormat), "{flaw}");
        }
        // Only a claim to everything can have gaps, and then counts across them.
        let exact = kind == CLAIM;
        assert_eq!(decode(body(&[(1, 2, 4)], &[])).is_ok(), exact);
        assert_eq!(decode(body(gap, &[(1, 5, 9)])).is_ok(), exact);
        assert!(decode(body(gap, &[(1, 6, 9)])).is_err());
    }
}

#[test]
fn an_encoder_refuses_what_no_decoder_reads() {
    let refused = |said: Said| {
        let refusal = Err(FrameError::InvalidFormat);
        assert_eq!(encode(RECORDS, SCOPE, &said), refusal, "{said:?}");
    };
    let [(_, Said::Change(withholding), _), ..] = samples() else {
        panic!("a change comes first");
    };
    refused(Said::Snapshot(withholding));
    let seen = [(1, 1, 4)];
    for digest in [(1, 0, 0), (1, 5, 9), (2, 1, 9)] {
        refused(Said::Claim(Claim::Exact(holdings(&seen, &[digest]))));
    }
    let whole = Fingerprint::from_bits(0);
    for seen in [&[(1, 2, 4)][..], &[(1, 1, 4), (1, 6, 6)]] {
        let part = holdings(seen, &[]);
        refused(Said::Claim(Claim::Abridged { part, whole }));
    }
}

fn bounds([max_stations, max_runs, max_live, max_item_bytes]: [usize; 4]) -> FrameLimits {
    FrameLimits::default()
        .with_max_stations(max_stations)
        .with_max_runs(max_runs)
        .with_max_live(max_live)
        .with_max_item_bytes(max_item_bytes)
}

#[test]
fn a_frame_at_its_bounds_is_read_and_one_beyond_any_is_refused() {
    let one_each = |stations: u32| -> Vec<Row> { (1..=stations).map(|at| (at, 1, 1)).collect() };
    // All but one are of the same station.
    let gaps = |runs: u64| -> Vec<Row> {
        let first = (0..runs - 1).map(|at| (1, 2 * at + 1, 2 * at + 1));
        first.chain([(2, 1, 1)]).collect()
    };
    for item in [0, 3, 4, 5, 9] {
        let tight = bounds([2, 4, 2, item]);
        let frames = Codec::Set(tight);
        // As many runs as two histories have and live dots split off, and the wider sort of row.
        let row = |station| {
            if item < 4 {
                withheld(station, 1)
            } else {
                live(station, 1, &vec![7; item])
            }
        };
        let longest_change = framed(2, CHANGE, &change(&gaps(10), &[row(1), row(2)]));
        let longest_claim = framed(2, CLAIM, &claim(&gaps(4), &[(1, 1, 9), (2, 1, 9)]));
        assert_eq!(
            longest_change.len(),
            59 + 20 * (2 * 4 + 2) + 2 * (17 + item).max(21)
        );
        assert_eq!(longest_claim.len(), 59 + 20 * (4 + 2));
        assert_eq!(tight.max_bytes(), longest_change.len());
        for frame in [&longest_change, &longest_claim] {
            let (scope, said) = decode(frames, frame).unwrap();
            assert_eq!(encode(frames, scope, &said).as_ref(), Ok(frame));
            // One byte more is refused unread, and before the checksum could tell damage.
            for longer in [longer(frame), damaged(&longer(frame))] {
                let usage = allocation_counter::measure(|| {
                    for heard in heard(frames, &longer) {
                        assert_eq!(heard, Err(FrameError::InvalidFormat));
                    }
                });
                assert_eq!(usage.count_total, 0, "{usage:?}");
            }
        }
        // None of these is too long, and whoever has room for them reads them.
        let digests = [(1, 1, 9), (2, 1, 9), (3, 1, 9)];
        let small = [live(1, 1, b""), live(1, 3, b""), live(2, 1, b"")];
        let item = [live(1, 1, &vec![7; item + 1])];
        for (kind, body) in [
            (CHANGE, change(&gaps(11), &[])),
            (CHANGE, change(&one_each(3), &[])),
            (CHANGE, change(&gaps(3), &small)),
            (CHANGE, change(&one_each(1), &item)),
            (CLAIM, claim(&gaps(5), &[])),
            (CLAIM, claim(&one_each(3), &[])),
            (CLAIM, claim(&one_each(3), &digests)),
        ] {
            let frame = framed(2, kind, &body);
            let longest = [&longest_change, &longest_claim][usize::from(kind) - 1];
            assert!(frame.len() <= longest.len());
            let roomy = Codec::Set(FrameLimits::default());
            let (_, said) = decode(roomy, &frame).unwrap();
            assert_eq!(decode(frames, &frame), Err(FrameError::InvalidFormat));
            let refusal = Err(FrameError::InvalidFormat);
            assert_eq!(encode(frames, SCOPE, &said), refusal);
        }
    }
}

#[test]
fn the_length_is_judged_before_the_checksum_and_the_checksum_before_the_rest() {
    // Here a claim can be the longest frame.
    let tight = bounds([9, 1, 0, 0]);
    let frames = Codec::Set(tight);
    assert_eq!(tight.max_bytes(), 59 + 20 * (1 + 9));
    let of = |start: &[u8], len: usize| {
        let mut frame = vec![0; len];
        frame[..start.len()].copy_from_slice(start);
        frame
    };
    let all = |bytes: &[u8], error: FrameError| {
        let expected = [(); 3].map(|()| Err(error.clone()));
        assert_eq!(heard(frames, bytes), expected);
    };
    let (change, map) = (&b"RHAP\x01\x02\x01"[..], &b"RHAP\x01\x03\x01"[..]);
    all(&of(change, 59 + 20 * 2), FrameError::ChecksumMismatch);
    all(&of(change, 59 + 20 * 2 + 1), FrameError::InvalidFormat);
    // Nothing is known of the lengths of other families and versions but the greatest of all.
    let unexpected = FrameError::Unexpected {
        family: Family::Map,
        kind: Kind::Change,
    };
    for (start, error) in [
        (map, unexpected),
        (b"RHAP\x03", FrameError::UnknownVersion(3)),
    ] {
        let longest = sealed(&of(start, tight.max_bytes() - 4));
        all(&longest, error);
        all(&damaged(&longest), FrameError::ChecksumMismatch);
        all(&longer(&longest), FrameError::InvalidFormat);
    }
}

#[test]
fn the_defaults_fit_the_hard_maxima_and_records_their_byte_cap() {
    assert_eq!(FrameLimits::default().max_bytes(), 70_336_571);
    let frames = Codec::Map(FrameLimits::default());
    for (kind, longest) in [
        (CHANGE, 70_336_571),
        (SNAPSHOT, 70_336_571),
        (CLAIM, 1_392_699),
    ] {
        let mut frame = vec![0; longest + 1];
        frame[..7].copy_from_slice(&[b'R', b'H', b'A', b'P', 1, 3, kind]);
        // Its checksum is wrong, so an answer about the length did not wait for it.
        let refusal = |frame: &[u8]| decode(frames, frame).unwrap_err();
        assert_eq!(refusal(&frame), FrameError::InvalidFormat);
        assert_eq!(refusal(&frame[..longest]), FrameError::ChecksumMismatch);
    }
    // A bound that no length can reach is none.
    let beyond = |width: usize| usize::MAX / width + 1;
    for endless in [
        [beyond(20), 0, 0, 0],
        [0, beyond(20), 0, 0],
        [0, 0, beyond(21), 0],
        [0, 0, 1, usize::MAX],
    ] {
        assert_eq!(bounds(endless).max_bytes(), usize::MAX);
    }
    for (runs, live) in [(usize::MAX / 2 + 1, 0), (usize::MAX / 2, 2)] {
        let frames = Codec::Register(bounds([1, runs, live, 0]));
        assert!(decode(frames, &framed(1, CHANGE, &change(&[(1, 1, 1)], &[]))).is_ok());
    }

    // No count is out of bounds here, only the length of the whole.
    for (kind, said, body) in samples() {
        let frame = framed(5, kind, &body);
        let [fits, short] = [0, 1].map(|less| Codec::Records(Frames::records(frame.len() - less)));
        assert_eq!(encode(fits, SCOPE, &said).as_ref(), Ok(&frame));
        assert_eq!(decode(fits, &frame), Ok((SCOPE, said.clone())));
        let refusal = FrameError::InvalidFormat;
        assert_eq!(encode(short, SCOPE, &said), Err(refusal.clone()));
        assert_eq!(decode(short, &damaged(&frame)), Err(refusal));
    }
    // The longest abridged claim has a live record at each station.
    let mut store = Domain::new(DomainLimits::default());
    for station in 1..=300 {
        commit_write(&mut store, station, b"x");
    }
    let frame = FRAMES.encode_claim(SCOPE, &store.abridged_claim());
    assert_eq!(frame.unwrap().len(), 67 + 40 * 300);
}

type Store = Domain<Vec<u8>>;

fn commit_write(store: &mut Store, station: u32, item: &[u8]) -> Dot {
    let writer = Writer::assume_exclusive(station);
    let (dot, preview) = store.write(&writer, item.to_vec(), []).unwrap();
    preview.commit().unwrap();
    dot
}

fn commit_change(store: &mut Store, change: &Change<Vec<u8>>) {
    store.preview(change).unwrap().commit().unwrap();
}

/// Sends a value there, and returns what arrives.
fn sent(codec: Codec, scope: Scope, said: Said) -> Said {
    let frame = encode(codec, scope, &said).unwrap();
    let (from, heard) = decode(codec, &frame).unwrap();
    assert_eq!((from, &heard), (scope, &said));
    heard
}

/// The dots of these runs, with a record for each that is live and the rest retired.
fn knowing(limits: DomainLimits, runs: &[Row], live: &[Dot]) -> Store {
    let told = live.iter().map(|&dot| (dot, Told::Live(b"x".to_vec())));
    let mut store = Domain::new(limits);
    let known = Change::from_parts(self::runs(runs), told.collect());
    commit_change(&mut store, &known.unwrap());
    store
}

/// What one store answers another, both by way of frames.
fn answered(codec: Codec, asker: &Store, holder: &Store) -> Change<Vec<u8>> {
    let Said::Claim(asked) = sent(codec, SCOPE, Said::Claim(asker.claim())) else {
        panic!("a claim arrives as one");
    };
    let answer = Said::Change(holder.changes_since(&asked));
    let Said::Change(answer) = sent(codec, SCOPE, answer) else {
        panic!("a change arrives as one");
    };
    answer
}

#[test]
fn a_change_may_have_more_runs_than_any_replica_holds() {
    let within = |max_runs, max_live| {
        let mut limits = DomainLimits::default();
        (limits.max_runs, limits.max_live) = (max_runs, max_live);
        (limits, Codec::Set(bounds([1, max_runs, max_live, 1])))
    };
    let singles =
        |counters: &[u64]| -> Vec<Row> { counters.iter().map(|&at| (1, at, at)).collect() };

    // The gaps of both cut the answer.
    let (limits, frames) = within(2, 1);
    let ahead = knowing(limits, &[(1, 1, 5), (1, 7, 7)], &[]);
    let mut behind = knowing(limits, &singles(&[2, 4]), &[]);
    let answer = answered(frames, &behind, &ahead);
    assert_eq!(answer.spans(), &runs(&singles(&[1, 3, 5, 7])));
    commit_change(&mut behind, &answer);
    assert_eq!(behind, ahead);

    // The live dots that both have cut it, since only one knows that the rest are gone.
    let (limits, frames) = within(4, 4);
    let live = [2, 4, 6, 8].map(|at| dot(1, at));
    let ahead = knowing(limits, &[(1, 1, 9)], &live);
    let mut behind = knowing(limits, &singles(&[2, 4, 6, 8]), &live);
    let answer = answered(frames, &behind, &ahead);
    assert_eq!(answer.spans(), &runs(&singles(&[1, 3, 5, 7, 9])));
    commit_change(&mut behind, &answer);
    assert_eq!(behind, ahead);

    // What a replica passes on reaches the ceiling: the ends are new to it, and one more is gone.
    let (limits, frames) = within(1, 1);
    let ahead = knowing(limits, &[(1, 1, 5)], &[]);
    let mut behind = knowing(limits, &[(1, 2, 4)], &[dot(1, 3)]);
    let everything = ahead.snapshot();
    let preview = behind.preview(&everything).unwrap();
    let news = preview.change();
    assert_eq!(news.spans(), &runs(&singles(&[1, 3, 5])));
    sent(frames, SCOPE, Said::Change(news));
}

/// Reads two spellings as one value.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Mended([u8; 16]);

/// Two spellings with one print. The second word undoes what the first one changes.
fn twins() -> [[u8; 16]; 2] {
    let after = |word: u64| {
        let mixed = (16 ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    };
    [1u64, 2].map(|word| {
        let words = [word, after(word)].map(u64::to_le_bytes);
        words.concat().try_into().unwrap()
    })
}

impl Record for Mended {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::of(&self.0)
    }
}

impl Canonical for Mended {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend(self.0);
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        twins()
            .iter()
            .any(|twin| twin == bytes)
            .then(|| Self(twins()[0]))
    }
}

/// Its print is not of its spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Misprinted;

impl Record for Misprinted {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::from_bits(1)
    }
}

impl Canonical for Misprinted {
    fn encode(&self, _: &mut Vec<u8>) {}

    fn decode(bytes: &[u8]) -> Option<Self> {
        bytes.is_empty().then_some(Self)
    }
}

#[test]
fn a_record_that_breaks_the_law_is_refused() {
    let [first, second] = twins();
    assert_ne!(first, second);
    assert_eq!(Fingerprint::of(&first), Fingerprint::of(&second));
    let holding = |item: &[u8]| framed(5, CHANGE, &change(&[(1, 1, 1)], &[live(1, 1, item)]));
    let read = |item: &[u8]| FRAMES.decode_change::<Mended>(&holding(item));
    assert!(read(&first).is_ok());
    // One is mended to the other, and one is not read at all.
    assert_eq!(read(&second), Err(FrameError::InvalidFormat));
    assert_eq!(read(b"none"), Err(FrameError::InvalidFormat));
    let misprinted = FRAMES.decode_change::<Misprinted>(&holding(b""));
    assert_eq!(misprinted, Err(FrameError::InvalidFormat));
}

#[test]
fn every_kind_of_bytes_is_spelled_alike() {
    fn check<B: Canonical + Clone + Debug>() {
        let frame = framed(5, CHANGE, &change(&[(1, 1, 1)], &[live(1, 1, b"\0\xff")]));
        let (scope, change) = FRAMES.decode_change::<B>(&frame).unwrap();
        assert_eq!(FRAMES.encode_change(scope, &change), Ok(frame));
        let empty = B::decode(b"").unwrap();
        assert_eq!(empty.fingerprint(), Fingerprint::of(b""));
        // It appends.
        let mut out = b"a".to_vec();
        B::decode(b"b").unwrap().encode(&mut out);
        assert_eq!(out, b"ab");
    }
    check::<Vec<u8>>();
    check::<Box<[u8]>>();
    check::<Rc<[u8]>>();
    check::<Arc<[u8]>>();
    check::<Arc<Vec<u8>>>();
}

#[test]
fn an_entry_of_a_map_travels_as_its_key_length_key_and_value() {
    type Put = MapChange<Vec<u8>, Vec<u8>>;
    let bounds = FrameLimits::default();
    let holding = |item: &[u8]| framed(3, CHANGE, &change(&[(1, 1, 1)], &[live(1, 1, item)]));
    let [frame, other] = [&b"\0\0\0\x01abc"[..], b"\0\0\0\x02abc"].map(holding);
    let put = Put::from_bytes(&frame, bounds).unwrap();
    let entry = collections::Entry {
        key: b"a".to_vec(),
        value: b"bc".to_vec(),
    };
    assert_eq!(put.told()[&dot(1, 1)], Told::Live(entry));
    assert_eq!(put.to_bytes(bounds).as_ref(), Ok(&frame));
    assert_ne!(Put::from_bytes(&other, bounds).unwrap(), put);
    for item in [&b""[..], b"\0\0\0", b"\0\0\0\x01", b"\0\0\0\x04abc"] {
        let refused = Put::from_bytes(&holding(item), bounds);
        assert_eq!(refused, Err(FrameError::InvalidFormat), "{item:?}");
    }
    // Whatever another byte makes of it has one spelling too, or none.
    let mut read = 0;
    for (at, flip) in (0..frame.len() - 4).flat_map(|at| (1..=255).map(move |flip| (at, flip))) {
        let mut other = frame[..frame.len() - 4].to_vec();
        other[at] ^= flip;
        let other = sealed(&other);
        if let Ok(put) = Put::from_bytes(&other, bounds) {
            let spelled = match other[6] {
                SNAPSHOT => MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(&other, bounds)
                    .unwrap()
                    .to_bytes(bounds),
                _ => put.to_bytes(bounds),
            };
            assert_eq!(spelled, Ok(other));
            read += 1;
        }
    }
    // Every byte of a scope, key or value is free.
    assert!(read > 255 * 40, "{read}");
}

#[test]
fn memory_follows_the_input_and_not_what_it_declares() {
    let many: Vec<Row> = (1..=1_000).map(|at| (at, 1, 1)).collect();
    let rows: Vec<_> = (1..=1_000).map(|at| live(1, at, b"")).collect();
    let more = |mut body: Vec<u8>, at: usize, count: u32| {
        body[at..at + 4].copy_from_slice(&count.to_be_bytes());
        body
    };
    // Every row but the last is there, or all of too many are.
    for count in [1_001, u32::MAX] {
        for (kind, body) in [
            (CHANGE, more(change(&many, &[]), 0, count)),
            (CHANGE, more(change(&[(1, 1, 1_000)], &rows), 24, count)),
            (CLAIM, more(claim(&many, &[]), 0, count)),
            (CLAIM, more(claim(&many[..1], &many), 24, count)),
        ] {
            let frame = framed(5, kind, &body);
            let usage = allocation_counter::measure(|| {
                assert_eq!(decode(RECORDS, &frame), Err(FrameError::InvalidFormat));
            });
            // Structural preflight rejects before allocating runs or rows.
            assert_eq!(usage.count_total, 0, "{usage:?}");
        }
    }
    let frames = Codec::Set(bounds([999, 499, 0, 0]));
    for (kind, body) in [(CHANGE, change(&many, &[])), (CLAIM, claim(&many, &[]))] {
        let frame = framed(2, kind, &body);
        let usage = allocation_counter::measure(|| {
            assert_eq!(decode(frames, &frame), Err(FrameError::InvalidFormat));
        });
        assert_eq!(usage.count_total, 0, "{usage:?}");
    }
    // The least input for each run, record and digest.
    for (kind, body) in [
        (CHANGE, change(&many, &[])),
        (CHANGE, change(&[(1, 1, 1_000)], &rows)),
        (CLAIM, claim(&many, &many)),
    ] {
        let frame = framed(5, kind, &body);
        let usage = allocation_counter::measure(|| assert!(decode(RECORDS, &frame).is_ok()));
        assert!(usage.bytes_max < 6 * frame.len() as u64, "{usage:?}");
    }
}

#[test]
fn an_encoder_stops_where_the_frame_would_outgrow_its_cap() {
    let held = |item: &[u8], count: u64| {
        let record: Arc<[u8]> = item.into();
        let told = (1..=count).map(|at| (dot(1, at), Told::Live(record.clone())));
        Change::from_parts(runs(&[(1, 1, count)]), told.collect()).unwrap()
    };
    let many: Vec<Row> = (1..=100_000).map(|at| (at, 1, 1)).collect();
    let gaps = Change::<Arc<[u8]>>::from_parts(runs(&many), BTreeMap::new()).unwrap();
    let digests: Vec<_> = many.iter().map(|&(station, ..)| (station, 1, 9)).collect();
    let claim = Claim::Exact(holdings(&many, &digests));
    let refused = |cap: usize, item: usize, encode: &dyn Fn(Frames) -> Result<_, _>| {
        let usage = allocation_counter::measure(|| {
            let refusal: Result<Vec<u8>, _> = encode(Frames::records(cap));
            assert_eq!(refusal, Err(FrameError::InvalidFormat));
        });
        // One spelling, and a buffer that doubles until it reaches the cap. It is copied to grow.
        assert!(usage.bytes_max <= (item + 2 * cap) as u64, "{usage:?}");
        assert!(usage.bytes_total < (item + 3 * cap) as u64, "{usage:?}");
    };
    // The records share one buffer, so a small change can say a great deal.
    let changes = [
        (1 << 20, 1 << 20, 64),
        (1 << 20, 1 << 10, 1 << 14),
        (1 << 10, 1 << 20, 1),
        (1 << 10, 0, 100_000),
    ];
    for (cap, item, count) in changes {
        let change = held(&vec![7; item], count);
        refused(cap, item, &|frames| frames.encode_change(SCOPE, &change));
        refused(cap, item, &|frames| frames.encode_snapshot(SCOPE, &change));
    }
    refused(1 << 10, 0, &|frames| frames.encode_change(SCOPE, &gaps));
    refused(1 << 10, 0, &|frames| frames.encode_claim(SCOPE, &claim));
}

/// Tallies what generated cases reach, so that a weak generator fails.
#[derive(Default)]
struct Reached(RefCell<BTreeMap<&'static str, u32>>);

impl Reached {
    fn note(&self, name: &'static str, hit: bool) {
        *self.0.borrow_mut().entry(name).or_default() += u32::from(hit);
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Write,
    Retire,
    Ask { whom: usize, abridge: bool },
}

/// The spelling of an entry of a map, whose key is the first half of these bytes.
fn entry(bytes: &[u8]) -> Vec<u8> {
    [&(bytes.len() as u32 / 2).to_be_bytes(), bytes].concat()
}

/// What to do, at which store, and a number to pick by.
type Script = Vec<(Op, usize, usize)>;

#[test]
fn whatever_domains_say_arrives() {
    let op = prop_oneof![
        4 => Just(Op::Write),
        3 => Just(Op::Retire),
        3 => (0usize..3, any::<bool>()).prop_map(|(whom, abridge)| Op::Ask { whom, abridge }),
    ];
    let script = prop::collection::vec((op, 0usize..3, any::<usize>()), 0..40);
    let scope = (any::<u128>(), any::<u128>(), any::<u64>());
    let edits = prop::collection::vec((any::<usize>(), any::<u8>()), 8);
    let reached = Reached::default();
    let property = |(script, scope, edits): (Script, _, Vec<(usize, u8)>)| {
        let (object, domain, generation) = scope;
        let scope = Scope {
            object,
            domain,
            generation,
        };
        // All know a few records of one station, so that two can retire different ones.
        let mut known = Domain::new(DomainLimits::default());
        for item in [&b"a"[..], b"b", b"c", b"d"] {
            commit_write(&mut known, 3, &entry(item));
        }
        let mut stores: [Store; 3] = [(); 3].map(|()| known.clone());
        for (op, at, pick) in script {
            let (whom, abridge) = match op {
                Op::Write => {
                    let item = entry(&vec![pick as u8; pick % 11]);
                    commit_write(&mut stores[at], at as u32, &item);
                    continue;
                }
                Op::Retire => {
                    let live: Vec<_> = stores[at].live().map(|(dot, _)| dot).collect();
                    if let Some(&dot) = live.get(pick % live.len().max(1)) {
                        stores[at].retire([dot]).unwrap().commit().unwrap();
                    }
                    continue;
                }
                Op::Ask { whom, abridge } => (whom, abridge),
            };
            let (frames, asked) = if abridge {
                (RECORDS, stores[at].abridged_claim())
            } else {
                (families()[pick % 4].2, stores[at].claim())
            };
            let Said::Claim(claim) = sent(frames, scope, Said::Claim(asked)) else {
                panic!("a claim arrives as one");
            };
            let answer = Said::Change(stores[whom].changes_since(&claim));
            let snapshot = Said::Snapshot(stores[whom].snapshot());
            for said in [&answer, &snapshot, &Said::Claim(claim)] {
                let frame = encode(frames, scope, said).unwrap();
                for &(at, byte) in &edits {
                    let mut payload = frame[..frame.len() - 4].to_vec();
                    let at = 47 + at % (payload.len() - 47);
                    payload[at] = byte;
                    let read = has_one_spelling(frames, &payload);
                    reached.note(
                        "an edit that reads",
                        read && payload != frame[..payload.len()],
                    );
                }
            }
            let [Said::Change(answer), Said::Snapshot(snapshot)] =
                [answer, snapshot].map(|said| sent(frames, scope, said))
            else {
                panic!("each arrives as what it is");
            };
            let withholds = |told: &Told<_>| matches!(told, Told::Withheld(_));
            reached.note("withheld", answer.told().values().any(withholds));
            reached.note("live", !snapshot.told().is_empty());
            let gaps = answer.spans().run_count() > answer.spans().station_count();
            reached.note("gaps", gaps);

            let mut merged = stores[at].clone();
            commit_change(&mut merged, &snapshot);
            commit_change(&mut stores[at], &answer);
            assert_eq!(stores[at], merged);
            let mut restored = Domain::new(DomainLimits::default());
            commit_change(&mut restored, &snapshot);
            assert_eq!(restored, stores[whom]);
        }
        Ok(())
    };
    let mut runner = TestRunner::new(ProptestConfig::with_cases(256));
    runner.run(&(script, scope, edits), property).unwrap();
    let reached = reached.0.borrow();
    assert!(
        reached.len() == 4 && reached.values().all(|&count| count >= 20),
        "{reached:?}"
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Unseen,
    Live,
    Gone,
}

#[test]
fn whatever_replicas_within_bounds_say_is_within_them() {
    const STATIONS: usize = 3;
    const COUNTERS: usize = 8;
    // Many runs come of few where each replica has gaps that the other one lacks.
    let filled = |unseen, live, gone| {
        let state = prop_oneof![
            unseen => Just(State::Unseen),
            live => Just(State::Live),
            gone => Just(State::Gone),
        ];
        prop::collection::vec(state, COUNTERS)
    };
    let station = prop_oneof![
        3 => filled(0, 0, 1),
        2 => filled(1, 0, 0),
        3 => filled(1, 0, 1),
        1 => filled(2, 1, 6),
    ];
    let replica = prop::collection::vec(station, STATIONS);
    let reached = Reached::default();
    let property = |replicas: [Vec<Vec<State>>; 2]| {
        let [mut one, mut two] = replicas.map(|stations| {
            let states = stations.concat();
            let dots = |wanted: fn(State) -> bool| -> Vec<Dot> {
                let known = states
                    .iter()
                    .enumerate()
                    .filter(|(_, state)| wanted(**state));
                known
                    .map(|(at, _)| dot((at / COUNTERS) as u32, (at % COUNTERS) as u64 + 1))
                    .collect()
            };
            let seen: Vec<Row> = dots(|state| state != State::Unseen)
                .iter()
                .map(|dot| (dot.station(), dot.counter(), dot.counter()))
                .collect();
            knowing(
                DomainLimits::default(),
                &seen,
                &dots(|state| state == State::Live),
            )
        });
        // No higher than what the fuller of these stores holds.
        let tightest = |stores: &[&Store]| {
            let most = |count: fn(&Store) -> usize| stores.iter().map(|store| count(store)).max();
            let [stations, runs, live] = [
                most(|store| store.seen().station_count()),
                most(|store| store.seen().run_count()),
                most(Domain::live_len),
            ]
            .map(Option::unwrap);
            (runs, live, Codec::Set(bounds([stations, runs, live, 1])))
        };
        let (runs, live, frames) = tightest(&[&one, &two]);
        let answers = [(&one, &two), (&two, &one)].map(|(asker, holder)| {
            // A peer that doubts every station may be told all that is known of them.
            let told = holder
                .live()
                .map(|(dot, item)| match asker.seen().contains(dot) {
                    true => (dot, Told::Withheld(item.fingerprint())),
                    false => (dot, Told::Live(item.clone())),
                });
            let told = Change::from_parts(holder.seen().clone(), told.collect()).unwrap();
            sent(frames, SCOPE, Said::Change(told));
            sent(frames, SCOPE, Said::Snapshot(holder.snapshot()));
            answered(frames, asker, holder)
        });
        for answer in &answers {
            let count = answer.spans().run_count();
            reached.note("more runs than are held", count > runs);
            reached.note("and than live dots split off", count > runs + live);
        }
        for (store, answer) in [&mut one, &mut two].into_iter().zip(&answers) {
            let before = store.clone();
            let preview = store.preview(answer).unwrap();
            let news = preview.change();
            preview.commit().unwrap();
            let (runs, live, frames) = tightest(&[&before, store]);
            let passed_on = news.spans().run_count();
            reached.note(
                "more passed on than live dots split off",
                passed_on > runs + live,
            );
            sent(frames, SCOPE, Said::Change(news));
        }
        Ok(())
    };
    let mut runner = TestRunner::new(ProptestConfig::with_cases(1_024));
    let replicas = [replica.clone(), replica];
    runner.run(&replicas, property).unwrap();
    let reached = reached.0.borrow();
    assert!(
        reached.len() == 3 && reached.values().all(|&count| count >= 20),
        "{reached:?}"
    );
}
