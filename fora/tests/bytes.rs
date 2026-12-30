//! Bytes: one spelling per value, and what no station wrote is refused by every reader alike, which
//! says whether it is damaged or has another number.

mod support;

use fora::{
    Address, Board, BoardId, Cursor, DecodeError, Delta, Frame, Glance, Journal, Limit, Limits,
    MessageId, ParseError, Query, Refusal, RestoreError, Station, ThreadId,
};
use proptest::prelude::*;
use support::*;

const DELTA: u8 = 5;
const SNAPSHOT: u8 = 6;
const BEACON: u8 = 7;

fn stamp(station: u8, physical: u64) -> Vec<u8> {
    [&[1], &physical.to_be_bytes()[..], &[0; 7], &[station]].concat()
}

fn undecoded<T: std::fmt::Debug>(read: Result<T, RestoreError>) -> DecodeError {
    match read {
        Err(RestoreError::Decode(error)) => error,
        other => panic!("expected bytes that do not decode, got {other:?}"),
    }
}

/// What a board says of a snapshot, opened to read or to write.
fn restored(snapshot: &[u8]) -> DecodeError {
    let limits = Limits::default();
    let error = undecoded(Board::restore(BoardId::ZERO, snapshot, &limits));
    let none: [&[u8]; 0] = [];
    let station = replay(9.try_into().unwrap(), limits, snapshot, &none);
    assert_eq!(undecoded(station), error);
    error
}

/// What those say who only look at it.
fn glimpsed(snapshot: &[u8]) -> DecodeError {
    Glance::new(BoardId::ZERO, snapshot, &Journal::default()).unwrap_err()
}

/// What recovery and a glance say of a frame in a sound journal entry, before another or after.
fn replayed(frame: &[u8]) -> DecodeError {
    let limits = Limits::default();
    let empty = station(9, limits).board().snapshot();
    let (sound, bad) = (framed(&told(DELTA, &[1, 1, 0, 0])), framed(frame));
    let errors = [[&sound, &bad], [&bad, &sound]].map(|entries| {
        let station = replay(9.try_into().unwrap(), limits, &empty, &entries);
        let error = undecoded(station);
        let bytes = entries.map(Vec::as_slice).concat();
        let journal = Journal::read(&bytes).unwrap();
        assert_eq!(
            Glance::new(BoardId::ZERO, &empty, &journal).unwrap_err(),
            error
        );
        error
    });
    assert_eq!(errors[0], errors[1]);
    errors[0]
}

/// A few bytes must not claim a large amount of work.
#[test]
fn a_huge_length_or_count_is_refused_by_every_reader() {
    use DecodeError::{NotCanonical, Truncated};
    let limits = Limits::default();
    let top = var(u64::MAX);
    let past = NotCanonical("run past the counter ceiling");
    // One claim at 1:1.
    let claim = |record: &[&[u8]]| [&[1, 1, 0, 1, 0], &record.concat()[..]].concat();
    let mut cases = vec![
        ([&[1, 1], &top[..], &[0]].concat(), past),
        (claim(&[b"\x04\x01r\x01m\x01\x01\x01", &top]), past),
        (claim(&[&[2, 0xff], b"o"]), Truncated),
    ];
    // Cut to 32 bits, the second would be zero.
    for huge in [u64::MAX, 1 << 32] {
        let n = var(huge);
        let gap = [&[1, 1, 3, 1], &n[..], &[0; 9]].concat();
        let body = claim(&[&[1], &stamp(1, 1), b"\x01m\x01f\x01t\x00\x00", &n]);
        cases.extend([
            (gap, NotCanonical("claim outside its span")),
            ([&[1, 1], &var(u64::MAX - 1)[..], &n].concat(), Truncated),
            (claim(&[b"\x04\x01r\x01m", &n]), Truncated),
            (body, Truncated),
        ]);
    }
    for (spans, error) in cases {
        let (frame, snapshot) = (told(DELTA, &spans), sealed(&told(SNAPSHOT, &spans)));
        assert_eq!(
            Frame::decode(BoardId::ZERO, &frame, &limits),
            Err(error),
            "{spans:x?}"
        );
        assert_eq!(restored(&snapshot), error, "{spans:x?}");
        assert_eq!(glimpsed(&snapshot), error, "{spans:x?}");
        assert_eq!(replayed(&frame), error, "{spans:x?}");
    }

    for huge in [u64::MAX, 1 << 32] {
        // Runs that are not there, and a row for more than was seen, which does no harm.
        let runs = raw(BEACON, &[&[1, 0], &[0; 16], &var(huge), &[1, 1, 0]]);
        assert_eq!(Frame::decode(BoardId::ZERO, &runs, &limits), Err(Truncated));
        let row = raw(
            BEACON,
            &[
                &[1],
                &var(huge >> 1),
                &[0; 16],
                &[1, 1, 1, 0, 1, 1],
                &var(huge | 1),
                &[0; 8],
            ],
        );
        let Ok(Frame::Beacon(beacon)) = Frame::decode(BoardId::ZERO, &row, &limits) else {
            panic!("expected a beacon");
        };
        let _ = saved(&mut station(1, limits)).owed(&beacon).unwrap();
    }
}

/// No station saves such an entry.
#[test]
fn a_journal_entry_that_says_nothing_is_refused() {
    let nothing = DecodeError::NotCanonical("empty delta");
    assert_eq!(replayed(&told(DELTA, &[])), nothing);
}

/// Its complement vouches for it, so it passes for an entry that a crash cut short.
#[test]
fn an_entry_of_huge_length_ends_a_journal_and_hides_nothing_before_it() {
    let sound = framed(&told(DELTA, &[1, 1, 0, 0]));
    for length in [u64::MAX, u64::MAX - 23, 1 << 63, 1 << 32] {
        let head = |complement| [length, complement, 0].map(u64::to_be_bytes);
        let bytes = [&sound, head(!length).as_flattened(), b"left"].concat();
        assert_eq!(Journal::read(&bytes).unwrap().into_iter().count(), 1);
        let bytes = [&sound, head(length).as_flattened(), b"left"].concat();
        let damaged = DecodeError::DamagedJournal(sound.len());
        assert_eq!(Journal::read(&bytes).unwrap_err(), damaged);
    }
}

/// The snapshots among the samples.
fn sampled_snapshots() -> Vec<Vec<u8>> {
    let lines = include_str!("samples.txt").lines();
    let read = lines.filter(|line| line.starts_with("snapshot") && line.contains(" | ok | "));
    read.map(|line| {
        let hex = line.rsplit(" | ").next().unwrap();
        let byte = |at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    })
    .collect()
}

/// Cut between two spans, the rest would be sound. A reader would miss mail, and a station would
/// mint again what the lost span spoke for.
#[test]
fn a_snapshot_cut_or_changed_anywhere_is_refused_alike_by_all() {
    let snapshots = sampled_snapshots();
    assert!(snapshots.len() >= 2);
    for whole in snapshots {
        assert!(Board::restore(BoardId::ZERO, &whole, &Limits::default()).is_ok());
        for cut in 0..whole.len() {
            // Shorter than a header and a print, it has not come to what could be damaged.
            let expected = if cut < 14 {
                DecodeError::Truncated
            } else {
                DecodeError::DamagedSnapshot
            };
            assert_eq!(restored(&whole[..cut]), expected, "{cut}");
            assert_eq!(glimpsed(&whole[..cut]), expected, "{cut}");
        }
        for at in 0..whole.len() {
            // Each bit alone, and all at once.
            for bits in (0..8).map(|bit| 1 << bit).chain([0xff]) {
                let value = whole[at] ^ bits;
                let mut bytes = whole.clone();
                bytes[at] = value;
                let expected = match at {
                    0..4 => DecodeError::Magic,
                    4 => DecodeError::Version(value),
                    5 => DecodeError::Kind(value),
                    _ => DecodeError::DamagedSnapshot,
                };
                assert_eq!(restored(&bytes), expected, "{value} at {at}");
                assert_eq!(glimpsed(&bytes), expected, "{value} at {at}");
            }
        }
    }
}

/// A host that took such a file for a damaged one would put it aside.
#[test]
fn another_number_is_told_from_damage_by_every_reader() {
    let limits = Limits::default();
    let mut sender = station(1, limits);
    let sent = post(&mut sender, NOW, draft("m", b"news"));
    let [delta] = &sent.delta.frames(&limits)[..] else {
        panic!("expected one frame");
    };
    let whole = sender.board().snapshot();
    let beacon = sender.saved().unwrap().beacon().encode();
    for version in (0..=u8::MAX).filter(|version| *version != whole[4]) {
        let another = DecodeError::Version(version);
        let of = |bytes: &[u8]| {
            let mut bytes = bytes.to_vec();
            bytes[4] = version;
            bytes
        };
        // As it was printed, with a print of its own, in another grammar, and cut short.
        let written = of(&whole[..whole.len() - 8]);
        let other = [&written[..5], &[9, 9]].concat();
        for snapshot in [&of(&whole), &printed(&written), &other, &written[..5]] {
            assert_eq!(restored(snapshot), another);
            assert_eq!(glimpsed(snapshot), another);
        }
        for frame in [&of(delta), &of(&beacon), &of(&whole), &other, &written[..5]] {
            assert_eq!(Frame::decode(BoardId::ZERO, frame, &limits), Err(another));
            assert_eq!(replayed(frame), another);
        }
        assert!(!another.is_damage());
    }
    // An entry is one delta, whole. To skip any other would hide what it held.
    for (bad, error) in [
        (&delta[..delta.len() - 1], DecodeError::Truncated),
        (&[], DecodeError::Truncated),
        (&beacon, DecodeError::Kind(BEACON)),
        (&whole, DecodeError::Kind(SNAPSHOT)),
    ] {
        assert_eq!(replayed(bad), error);
    }
}

/// A host may set damaged files aside, and must leave any that other limits would read, or that has
/// another number.
#[test]
fn only_what_no_limits_would_read_is_called_damage() {
    let wide = Limits::default();
    let mut sender = station(1, wide);
    let _ = sender.send(NOW, draft("m", b"news")).unwrap();
    let journal = due(&mut sender).bytes().to_vec();
    let snapshot = sender.board().snapshot();
    let small = Limits {
        max_payload_bytes: 3,
        ..wide
    };
    let odd = Limits {
        max_frame_bytes: 0,
        ..wide
    };
    for limits in [small, odd] {
        let error = Board::restore(BoardId::ZERO, &snapshot, &limits).unwrap_err();
        assert!(!error.is_damage(), "{error}");
    }
    let frame = &save(&mut sender).frames(&wide)[0];
    let short = Limits {
        max_frame_bytes: frame.len() - 1,
        ..wide
    };
    assert!(
        !Frame::decode(BoardId::ZERO, frame, &short)
            .unwrap_err()
            .is_damage()
    );

    for at in 0..snapshot.len() {
        // The version is in the fifth byte, and another one is no damage.
        let mut flipped = snapshot.clone();
        flipped[at] ^= 1;
        let error = Board::restore(BoardId::ZERO, &flipped, &wide).unwrap_err();
        assert_eq!(error.is_damage(), at != 4, "{at}: {error}");
        assert!(restored(&snapshot[..at]).is_damage());
    }
    for at in 0..journal.len() {
        let mut flipped = journal.clone();
        flipped[at] ^= 1;
        assert!(Journal::read(&flipped).unwrap_err().is_damage(), "{at}");
    }
}

/// It says that all was seen and is gone, wherever it begins, and takes no more room than one dot.
#[test]
fn a_span_over_the_whole_counter_space_costs_one_gap_at_most() {
    let limits = Limits {
        max_gaps: 1,
        ..Limits::default()
    };
    let span = |station, first| {
        let extent = var(u64::MAX - u64::from(first));
        let body = [&stamp(0, 1)[..], &[station, first], &extent, &[0]].concat();
        decode(&raw(DELTA, &[&body]), &limits)
    };
    let mut victim = station(9, limits);
    let _ = victim.absorb(NOW, &span(1, 1)).unwrap();
    let _ = victim.absorb(NOW, &span(2, 2)).unwrap();
    let before = victim.board().clone();
    let refused = victim.absorb(NOW, &span(3, 3));
    assert_eq!(refused, Err(full(Limit::Gaps, 1)));
    assert_eq!(&before, victim.board());
}

#[test]
fn a_journal_entry_is_its_length_its_complement_a_checksum_and_the_frame() {
    let mut one = station(1, Limits::default());
    let _ = one.send(NOW, draft("inbox", b"news")).unwrap();
    let entry = due(&mut one);
    let written = entry.bytes().to_vec();
    let [frame] = &entry.done().frames(&Limits::default())[..] else {
        panic!("expected one frame");
    };
    assert_eq!(written, framed(frame));
    assert!(is_all_saved(&mut one));
}

/// A crash can end the file anywhere, and what it cuts had not been shipped. Any other change is an
/// error that names its entry: even a length that now runs past the end, which would pass for a
/// crash and hide the rest, and even in a head that is cut too.
#[test]
fn a_journal_tells_a_cut_from_damage_at_every_byte() {
    let mut sender = station(1, Limits::default());
    let (mut bytes, mut ends) = (Vec::new(), vec![0]);
    for body in [&b""[..], b"news", &[7; 300]] {
        let _ = sender.send(NOW, draft("inbox", body)).unwrap();
        let entry = due(&mut sender);
        bytes.extend(entry.bytes());
        ends.push(bytes.len());
        let _ = entry.done();
    }
    let last = ends[2];
    for cut in 0..=bytes.len() {
        let whole = Journal::read(&bytes[..cut]).unwrap();
        let ended = ends.iter().filter(|end| (1..=cut).contains(end));
        assert_eq!(whole.into_iter().count(), ended.count(), "{cut}");
        // A byte of the length is vouched for only once its complement is there, and one past the
        // head only by the whole entry.
        let vouched = |at: usize| match (cut.saturating_sub(last), at.saturating_sub(last)) {
            _ if cut == bytes.len() || at < last && cut >= last => true,
            (cut @ 0..24, at @ 0..8) => at + 8 < cut,
            (_, at) => at < 16,
        };
        if cut < last + 9 || cut > last + 24 && cut < bytes.len() {
            continue;
        }
        for at in (0..cut).filter(|at| vouched(*at)) {
            for bit in 0..8 {
                let mut damaged = bytes[..cut].to_vec();
                damaged[at] ^= 1 << bit;
                let entry = ends.iter().rfind(|end| **end <= at).unwrap();
                let error = Journal::read(&damaged).unwrap_err();
                assert_eq!(error, DecodeError::DamagedJournal(*entry), "{at} of {cut}");
            }
        }
    }
}

/// Whatever fits one frame is one frame, right up to the ceiling.
#[test]
fn a_delta_that_fits_one_frame_is_never_split() {
    let limits = Limits::default();
    let roomy = Limits {
        max_frame_bytes: 2 * limits.max_frame_bytes,
        ..limits
    };
    let mut sizes = std::collections::BTreeSet::new();
    for body in 3_960..=limits.max_payload_bytes {
        let mut sender = station(1, limits);
        for body in [limits.max_payload_bytes, body] {
            let _ = sender.send(NOW, draft("i", &vec![0; body])).unwrap();
        }
        let nothing = saved(&mut station(2, limits)).beacon();
        let owed = saved(&mut sender).owed(&nothing).unwrap();
        let [whole] = &owed.frames(&roomy)[..] else {
            panic!("expected one frame");
        };
        let split = owed.frames(&limits);
        for frame in &split {
            assert!(
                Frame::decode(BoardId::ZERO, frame, &limits).is_ok()
                    && is_canonical(frame, &limits)
            );
        }
        let fits = whole.len() <= limits.max_frame_bytes;
        assert_eq!(split.len(), if fits { 1 } else { 2 });
        let _ = sizes.insert(whole.len());
    }
    let max = limits.max_frame_bytes;
    assert!(sizes.contains(&max) && sizes.contains(&(max + 1)));
}

/// A round that starts in the middle goes round the end to what it skipped, and stops there.
#[test]
fn an_answer_from_the_middle_says_every_frame_once() {
    let limits = Limits::default();
    let mut sender = station(1, limits);
    let sent = [(); 3].map(|()| {
        let body = vec![0; limits.max_payload_bytes];
        sender.send(NOW, draft("i", &body)).unwrap().id
    });
    let nothing = saved(&mut station(2, limits)).beacon();
    let owed = saved(&mut sender).owed(&nothing).unwrap();
    let [one, two, three] = &owed.frames(&limits)[..] else {
        panic!("expected a frame for each");
    };
    let turned = owed.frames_from(Some(sent[1].dot()), usize::MAX.try_into().unwrap(), &limits);
    assert_eq!(turned, ([two, three, one].map(Clone::clone).to_vec(), None));
}

/// Whatever decodes must encode back to the very same bytes.
fn is_canonical(bytes: &[u8], limits: &Limits) -> bool {
    match Frame::decode(BoardId::ZERO, bytes, limits) {
        Ok(Frame::Delta(delta)) => delta.frames(limits) == [bytes],
        Ok(Frame::Beacon(beacon)) => beacon.encode() == bytes,
        Ok(_) => false,
        Err(_) => true,
    }
}

#[derive(Clone, Debug)]
enum Damage {
    Flip(prop::sample::Index, u8),
    Cut(prop::sample::Index),
    Insert(prop::sample::Index, u8),
    Splice(prop::sample::Index, prop::sample::Index),
}

fn damage() -> impl Strategy<Value = Damage> {
    let at = any::<prop::sample::Index>;
    prop_oneof![
        4 => (at(), 1..=255u8).prop_map(|(at, bits)| Damage::Flip(at, bits)),
        1 => at().prop_map(Damage::Cut),
        1 => (at(), any::<u8>()).prop_map(|(at, byte)| Damage::Insert(at, byte)),
        1 => (at(), at()).prop_map(|(from, to)| Damage::Splice(from, to)),
    ]
}

fn harm(bytes: &mut Vec<u8>, damage: &Damage) {
    if bytes.is_empty() {
        return;
    }
    match damage {
        Damage::Flip(at, bits) => {
            let at = at.index(bytes.len());
            bytes[at] ^= bits;
        }
        Damage::Cut(at) => bytes.truncate(at.index(bytes.len())),
        Damage::Insert(at, byte) => bytes.insert(at.index(bytes.len()), *byte),
        Damage::Splice(from, to) => {
            let (from, to) = (from.index(bytes.len()), to.index(bytes.len()));
            let tail = bytes[from..].to_vec();
            bytes.truncate(to);
            bytes.extend(tail);
        }
    }
}

/// What follows the last span, how far this one reaches, and its claims: how many dots each skips,
/// and how it is told.
type Span = (u64, u64, Vec<(u64, u8)>);

/// Mostly a few dots near the first, so that parts meet, and at times the whole counter space.
fn spans(withheld: u32) -> impl Strategy<Value = Vec<Vec<Span>>> {
    let gap = prop_oneof![6 => 0..3u64, 1 => u64::MAX - 6..=u64::MAX];
    let extent = prop_oneof![30 => 0..4u64, 1 => Just(1 << 40), 1 => Just(u64::MAX - 1)];
    let told = prop_oneof![40 => Just(0u8), withheld => Just(1), 1 => Just(2)];
    let claims = prop::collection::vec((0..2u64, told), 0..4);
    prop::collection::vec(prop::collection::vec((gap, extent, claims), 0..3), 2)
}

/// The record at a dot, the same wherever it is told, so that few parts clash.
fn record(station: u8, counter: u64) -> Vec<u8> {
    let near = 1 + counter % 5;
    match (counter ^ u64::from(station)) % 4 {
        0 | 1 => [
            &[1],
            &stamp(station, counter)[..],
            b"\x01m\x01f\x01t\x00\x00\x01x",
        ]
        .concat(),
        2 => [b"\x02\x01o\x01l\x00", &[3 - station][..], &var(near)].concat(),
        _ => [
            b"\x04\x01r\x01m\x02\x01",
            &var(near)[..],
            &[0, 2],
            &var(near),
            &[1],
        ]
        .concat(),
    }
}

fn written(stations: &[Vec<Span>]) -> Vec<u8> {
    let mut out = Vec::new();
    for (station, spans) in (1..).zip(stations) {
        let mut next = 1u64;
        for (gap, extent, claims) in spans {
            let first = next.saturating_add(*gap);
            // Reaching past the last counter is refused at once, so most stop there.
            let named = claims.iter().map(|(skip, _)| skip + 1).sum::<u64>();
            let extent = named.saturating_sub(1).max(*extent).min(u64::MAX - first);
            out.extend([&[station], &var(first)[..], &var(extent)].concat());
            out.extend(var(claims.len() as u64));
            let mut dot = first;
            for (skip, told) in claims {
                dot = dot.saturating_add(*skip);
                let record = record(station, dot.saturating_add(u64::from(*told == 2)));
                out.extend(var(*skip));
                match told {
                    1 => out.extend([&[0], &printed(&record)[record.len()..]].concat()),
                    _ => out.extend(record),
                }
                dot = dot.saturating_add(1);
            }
            next = first.saturating_add(extent).saturating_add(2);
        }
    }
    out
}

/// Both kinds of row, their prints worked out here from the grammar alone.
#[test]
fn a_row_is_printed_as_the_grammar_says() {
    let print = |bytes: &[u8]| *printed(bytes).last_chunk().unwrap();
    let step = |start: u64, words: [u64; 3]| {
        let words = [start, words[0], words[1], words[2]].map(u64::to_le_bytes);
        u64::from_be_bytes(print(&words.concat()))
    };
    let mix128 = |tag_lo: u64, tag_hi: u64, a: u64, b: u64, c: u64| {
        let lo = u64::from_be_bytes(print(&[tag_lo, a, b, c].map(u64::to_le_bytes).concat()));
        let hi = u64::from_be_bytes(print(&[tag_hi, a, b, c].map(u64::to_le_bytes).concat()));
        u128::from(lo) | (u128::from(hi) << 64)
    };
    let boundary = |station: u64, b: u128| {
        mix128(
            0x626e_6472_5f6c_0001,
            0x626e_6472_5f68_0002,
            station,
            b as u64,
            (b >> 64) as u64,
        )
    };
    let run_mix = |station: u64, first: u64, last: u64| {
        boundary(station, u128::from(first)).wrapping_sub(boundary(station, u128::from(last) + 1))
    };
    let live_mix = |station: u64, counter: u64, fp: u64| {
        mix128(
            0x6c69_7665_5f6c_0003,
            0x6c69_7665_5f68_0004,
            station,
            counter,
            fp,
        )
    };
    let limits = Limits::default();
    let (mut one, mut two) = (station(1, limits), station(2, limits));
    let sent = [(); 4].map(|()| post(&mut one, NOW, draft("inbox", b"mail")));

    // One live message, whose run is listed.
    let _ = two.absorb(NOW, &sent[0].delta).unwrap();
    const BEFORE: usize = 22 + 17 + 4 + 1;
    let record = print(&sent[0].delta.frames(&limits)[0][BEFORE..]);
    let record_fp = u64::from_be_bytes(record);
    let record = [1, 1, record_fp];
    let digest_one = run_mix(1, 1, 1)
        .wrapping_add(live_mix(1, 1, record_fp))
        .to_le_bytes();
    let live = step(0, record).to_be_bytes();
    let listed = raw(
        BEACON,
        &[&[1, 1], &digest_one, &[1, 1, 1, 0], &[1, 1, 3], &live],
    );
    assert_eq!(saved(&mut two).beacon().encode(), listed);

    // The same, if its run were not listed.
    let both = step(step(1, [1, 1, 1]), record).to_be_bytes();
    let hidden = raw(BEACON, &[&[1, 1], &digest_one, &[0], &[1, 1, 2], &both]);
    let Ok(Frame::Beacon(hidden)) = Frame::decode(BoardId::ZERO, &hidden, &limits) else {
        panic!("expected a beacon");
    };
    assert!(
        saved(&mut two).owed(&hidden).unwrap().is_empty()
            && !two.board().is_behind(&hidden).unwrap()
    );

    // Two runs with nothing live, 1:1 to 1:2 and 1:4.
    let _ = two.absorb(NOW, &sent[1].delta).unwrap();
    let _ = two.absorb(NOW, &sent[3].delta).unwrap();
    two.retire([0, 1, 3].map(|at| sent[at].id)).unwrap();
    let digest_two = run_mix(1, 1, 2)
        .wrapping_add(run_mix(1, 4, 4))
        .to_le_bytes();
    let runs = step(step(2, [1, 1, 2]), [1, 4, 4]).to_be_bytes();
    let hidden = raw(BEACON, &[&[2, 0], &digest_two, &[0], &[1, 1, 0], &runs]);
    assert_eq!(saved(&mut two).beacon().encode(), hidden);
}

proptest! {
    #[test]
    fn damaged_frames_refuse_or_stay_canonical(
        script in script(24),
        damage in prop::collection::vec(damage(), 1..3),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let limits = fleet.limits;
        let mut victim = station(9, limits);
        let beacons = fleet.stations.iter().map(|s| s.saved().unwrap().beacon().encode());
        for bytes in fleet.log.iter().cloned().chain(beacons) {
            prop_assert!(is_canonical(&bytes, &limits));
            prop_assert!(Frame::decode(BoardId::ZERO, &bytes, &limits).is_ok());
            prop_assert!(Frame::decode(BoardId::ZERO, &bytes[..bytes.len() - 1], &limits).is_err());
            let mut bytes = bytes;
            damage.iter().for_each(|damage| harm(&mut bytes, damage));
            prop_assert!(is_canonical(&bytes, &limits));
            match Frame::decode(BoardId::ZERO, &bytes, &limits) {
                Ok(Frame::Delta(delta)) => {
                    let before = victim.board().clone();
                    if victim.absorb(NOW, &delta).is_err() {
                        prop_assert_eq!(&before, victim.board());
                    }
                }
                Ok(Frame::Beacon(beacon)) => {
                    let _ = saved(&mut victim).owed(&beacon);
                    let _ = victim.board().is_behind(&beacon);
                }
                Ok(other) => panic!("{other:?}"),
                Err(_) => {}
            }
        }
    }

    #[test]
    fn a_damaged_snapshot_is_refused_and_a_forged_one_is_canonical(
        script in script(24),
        damage in prop::collection::vec(damage(), 1..3),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        for station in &fleet.stations {
            let whole = station.board().snapshot();
            let mut bytes = whole.clone();
            damage.iter().for_each(|damage| harm(&mut bytes, damage));
            prop_assert_eq!(Board::restore(BoardId::ZERO, &bytes, &fleet.limits).is_ok(), bytes == whole);
            // Under a print of its own, only the grammar is left to refuse it.
            let mut written = whole[..whole.len() - SEAL].to_vec();
            damage.iter().for_each(|damage| harm(&mut written, damage));
            let forged = sealed(&written);
            if let Ok(board) = Board::restore(BoardId::ZERO, &forged, &fleet.limits) {
                prop_assert_eq!(board.snapshot(), forged);
            }
        }
    }

    #[test]
    fn arbitrary_bytes_never_panic(
        kind in 0..9u8,
        body in prop::collection::vec(any::<u8>(), 0..256),
    ) {
        let limits = Limits::default();
        let framed = raw(kind, &[&body]);
        prop_assert!(is_canonical(&framed, &limits));
        let _ = Frame::decode(BoardId::ZERO, &body, &limits);
        let _ = Board::restore(BoardId::ZERO, &framed, &limits);
        let _ = Board::restore(BoardId::ZERO, &sealed(&framed), &limits);
    }

    #[test]
    fn text_identities_have_one_spelling(
        raw in "[0-9:+ -]{0,12}|[0-9]{1,11}:[0-9]{1,21}|[+ -]?[0-9]{1,2}:[+ -]?[0-9]{1,2}",
    ) {
        if let Ok(id) = raw.parse::<MessageId>() {
            prop_assert_eq!(id.to_string(), raw.clone());
        }
        let thread = raw.parse().map(ThreadId::root);
        prop_assert_eq!(thread, raw.parse::<MessageId>());
    }

    /// However one is made, it is held to the same grammar, and is no more and no less than its text.
    #[test]
    fn a_name_is_its_text(
        raw in "[a-z0-9._:-]{0,3}|[a-z0-9._:-]{62,66}|[ -~\u{e9}]{0,4}",
        other in "[a-c]{1,2}",
    ) {
        let grammar = |byte| matches!(byte, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'-');
        let is_name = (1..=64).contains(&raw.len()) && raw.bytes().all(grammar);
        let made = Address::new(&raw);
        prop_assert_eq!(made.is_ok(), is_name);
        prop_assert_eq!(&raw.parse(), &made);
        prop_assert_eq!(&Address::try_from(&raw[..]), &made);
        if let Ok(name) = made {
            prop_assert_eq!((name.as_str(), name.as_ref(), &name.to_string()), (&*raw, &*raw, &raw));
            prop_assert_eq!(name.cmp(&address(&other)), raw.cmp(&other));
        }
    }

    #[test]
    fn text_cursors_have_one_spelling(raw in "01[0-9a-fA-F]{56}|[0-9a-g]{0,60}") {
        if let Ok(cursor) = raw.parse::<Cursor>() {
            prop_assert_eq!(cursor.to_string(), raw);
        }
    }

    /// What a board takes, a glance shows as the board does, and can be saved and opened again.
    #[test]
    fn forged_spans_never_panic_and_read_alike(
        snapshot in spans(0),
        entries in prop::collection::vec(spans(8), 0..4),
        damage in prop::option::weighted(0.3, any::<(prop::sample::Index, u8)>()),
    ) {
        let limits = Limits::default();
        let told_of = [&snapshot].into_iter().chain(&entries);
        let mut parts: Vec<_> = told_of.map(|spans| written(spans)).collect();
        if let Some((at, byte)) = damage {
            let len = parts.iter().map(Vec::len).sum::<usize>();
            let hit = parts.iter_mut().flatten().nth(at.index(len.max(1)));
            hit.into_iter().for_each(|hit| *hit = byte);
        }
        let snapshot = sealed(&told(SNAPSHOT, &parts[0]));
        let entries: Vec<_> = parts[1..].iter().map(|spans| framed(&told(DELTA, spans))).collect();
        let journal = entries.concat();
        let journal = Journal::read(&journal).unwrap();
        prop_assert_eq!(journal.into_iter().count(), entries.len());

        let (reader, mailbox) = (address("r"), address("m"));
        let glance = Glance::new(BoardId::ZERO, &snapshot, &journal);
        if let Err(error) = Glance::new(BoardId::ZERO, &snapshot, &Journal::default()) {
            prop_assert_eq!(glance.as_ref().unwrap_err(), &error);
        }
        let station = match replay(9.try_into().unwrap(), limits, &snapshot, &entries) {
            Ok(station) => station,
            // An entry's bytes, not a ceiling: a glance refuses them too, and for the same reason.
            Err(RestoreError::Decode(error)) if Board::restore(BoardId::ZERO, &snapshot, &limits).is_ok() => {
                prop_assert_eq!(glance.unwrap_err(), error);
                return Ok(());
            }
            Err(_) => return Ok(()),
        };
        let board = station.board();
        let unread = glance.unwrap().unread(&reader, &mailbox);
        prop_assert_eq!(unread.len(), board.unread_count(&reader, &mailbox));
        let query = Query::mailbox(&mailbox).unread_by(&reader).newest_first();
        let listed: Vec<_> = unread.iter().map(|unread| unread.id).collect();
        prop_assert_eq!(listed, ids(board, query));
        prop_assert_eq!(&Board::restore(BoardId::ZERO, &board.snapshot(), &limits).unwrap(), board);
    }
}

/// Preflight ceiling checks must never mask a syntax error, a live conflict, or a retired-message
/// label error, and must preserve exact `Index::within` refusal ordering on over-limit files.
#[test]
fn preflight_preserves_decode_conflict_and_limit_precedence() {
    let limits = Limits {
        max_total_messages: 4,
        max_messages_per_box: 2,
        max_total_labels: 4,
        max_labels_per_message: 2,
        max_read_marks: 4,
        ..Limits::default()
    };

    // Helper: N tiny topic labels in one span on station 1.
    let topic_labels = |n: u64| {
        let mut body = [&[1][..], &var(1), &var(n - 1), &var(n)].concat();
        for _ in 0..n {
            body.extend_from_slice(b"\x00\x02\x01o\x01l\x02\x01t");
        }
        body
    };

    // 1. Over-limit labels followed by a malformed trailing span -> DecodeError wins over Limit.
    let mut bad_after_over = topic_labels(10);
    bad_after_over.extend_from_slice(&[2, 1, 0, 1, 0, 0xfe]); // unknown record kind
    let bad_snap = sealed(&told(SNAPSHOT, &bad_after_over));
    assert_eq!(
        Board::restore(BoardId::ZERO, &bad_snap, &limits),
        Err(RestoreError::Decode(DecodeError::NotCanonical(
            "unknown record kind"
        )))
    );
    let empty_snap = station(9, limits).board().snapshot();
    let bad_entry = framed(&told(DELTA, &bad_after_over));
    let journal = Journal::read(&bad_entry).unwrap();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &empty_snap,
            &journal,
            &limits
        ),
        Err(RestoreError::Decode(DecodeError::NotCanonical(
            "unknown record kind"
        )))
    );

    // 2. Over-limit read marks in a journal entry plus a live conflict -> Conflict wins over Limit.
    let mut base = station(9, limits);
    let mut writer = station(2, limits);
    let sent = post(&mut writer, NOW, draft("m", b"original"));
    let _ = base.absorb(NOW, &sent.delta).unwrap();
    let base_snap = base.board().snapshot();
    // Entry: 10 new read marks on station 1, followed by a conflicting message at 2:1.
    let mut entry_spans = [&[1][..], &var(1), &var(9), &var(10)].concat();
    for k in 0..10u64 {
        entry_spans.extend_from_slice(b"\x00\x04\x01r\x01m\x01\x03");
        entry_spans.extend(var(k + 1));
        entry_spans.push(0);
    }
    // Conflicting claim at 2:1 (different body).
    entry_spans.extend_from_slice(&[2, 1, 0, 1, 0, 1]);
    entry_spans.extend(stamp(2, NOW));
    entry_spans.extend_from_slice(b"\x01m\x01f\x01t\x00\x00\x07forged!");
    let conflict_entry = framed(&told(DELTA, &entry_spans));
    let journal = Journal::read(&conflict_entry).unwrap();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &base_snap,
            &journal,
            &limits
        ),
        Err(RestoreError::Refused(fora::Refusal::Conflict(
            sent.id.dot()
        )))
    );

    // 3. Over-limit message-targeted labels where all target a retired dot -> NotCanonical wins.
    let mut retired_labels = [&[1][..], &var(1), &var(9), &var(10)].concat();
    for _ in 0..10 {
        retired_labels.extend_from_slice(b"\x00\x02\x01o\x01l\x00\x02\x01");
    }
    retired_labels.extend_from_slice(&[2, 1, 0, 0]); // 2:1 is seen and retired!
    let retired_snap = sealed(&told(SNAPSHOT, &retired_labels));
    assert_eq!(
        Board::restore(BoardId::ZERO, &retired_snap, &limits),
        Err(RestoreError::Decode(DecodeError::NotCanonical(
            "snapshot labels a retired message"
        )))
    );

    // 4. Over-limit messages in one box -> MessagesPerBox wins over TotalMessages.
    let mut boxed_msgs = [&[1][..], &var(1), &var(9), &var(10)].concat();
    for _ in 0..10 {
        boxed_msgs.extend_from_slice(&[0, 1]);
        boxed_msgs.extend(stamp(1, 1));
        boxed_msgs.extend_from_slice(b"\x01m\x01f\x01t\x00\x00\x00");
    }
    let boxed_snap = sealed(&told(SNAPSHOT, &boxed_msgs));
    assert_eq!(
        Board::restore(BoardId::ZERO, &boxed_snap, &limits),
        Err(RestoreError::Refused(full(Limit::MessagesPerBox, 2)))
    );

    // 5. Hostile 4 MiB snapshots and journal entries are refused cleanly by preflight.
    let defaults = Limits::default();
    let labels_4m = sealed(&told(SNAPSHOT, &topic_labels(450_000)));
    assert!(labels_4m.len() > 4_000_000);
    assert_eq!(
        Board::restore(BoardId::ZERO, &labels_4m, &defaults),
        Err(RestoreError::Refused(full(
            Limit::TotalLabels,
            defaults.max_total_labels
        )))
    );
    let glance = Glance::new(BoardId::ZERO, &labels_4m, &Journal::default()).unwrap();
    assert!(glance.unread(&address("r"), &address("r")).is_empty());
    assert!(glance.unread_newest(&address("r"), &address("r")).is_none());

    // 4 MiB snapshot of unread messages with and without read marks exercises both Glance::unread_newest paths.
    let mut msgs_4m_body = [&[1][..], &var(1), &var(149_999), &var(150_000)].concat();
    for k in 0..150_000u64 {
        msgs_4m_body.extend_from_slice(&[0, 1]);
        msgs_4m_body.extend(stamp(1, k + 1));
        msgs_4m_body.extend_from_slice(b"\x01r\x01f\x01t\x00\x00\x00");
    }
    let msgs_4m = sealed(&told(SNAPSHOT, &msgs_4m_body));
    assert!(msgs_4m.len() > 4_000_000);
    let glance_msgs = Glance::new(BoardId::ZERO, &msgs_4m, &Journal::default()).unwrap();
    let (count, newest) = glance_msgs
        .unread_newest(&address("r"), &address("r"))
        .unwrap();
    assert_eq!(count.get(), 150_000);
    assert_eq!(newest.stamp.physical(), 150_000);

    // Same snapshot with the newest message marked read via a read mark at the end.
    let mut marked_4m_body = [&[1][..], &var(1), &var(150_000), &var(150_001)].concat();
    for k in 0..150_000u64 {
        marked_4m_body.extend_from_slice(&[0, 1]);
        marked_4m_body.extend(stamp(1, k + 1));
        marked_4m_body.extend_from_slice(b"\x01r\x01f\x01t\x00\x00\x00");
    }
    marked_4m_body.extend_from_slice(b"\x00\x04\x01r\x01r\x01\x01");
    marked_4m_body.extend(var(150_000));
    marked_4m_body.push(0);
    let marked_4m = sealed(&told(SNAPSHOT, &marked_4m_body));
    assert!(marked_4m.len() > 4_000_000);
    let glance_marked = Glance::new(BoardId::ZERO, &marked_4m, &Journal::default()).unwrap();
    let (count, newest) = glance_marked
        .unread_newest(&address("r"), &address("r"))
        .unwrap();
    assert_eq!(count.get(), 149_999);
    assert_eq!(newest.stamp.physical(), 149_999);

    let mut marks_body = [&[1][..], &var(1), &var(349_999), &var(350_000)].concat();
    for k in 0..350_000u64 {
        marks_body.extend_from_slice(b"\x00\x04\x01r\x01m\x01\x02");
        marks_body.extend(var(k + 1));
        marks_body.push(0);
    }
    let marks_entry = framed(&told(DELTA, &marks_body));
    assert!(marks_entry.len() > 4_000_000);
    let journal = Journal::read(&marks_entry).unwrap();
    let empty_defaults = station(9, defaults).board().snapshot();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &empty_defaults,
            &journal,
            &defaults
        ),
        Err(RestoreError::Refused(full(
            Limit::ReadMarks,
            defaults.max_read_marks
        )))
    );

    // 6. max_boxes == 0 still reports MessagesPerBox before TotalMessages on the first mailbox.
    let zero_box_limits = Limits {
        max_boxes: 0,
        max_messages_per_box: 1,
        max_total_messages: 1,
        ..Limits::default()
    };
    let mut two_in_a = [&[1][..], &var(1), &var(1), &var(2)].concat();
    for _ in 0..2 {
        two_in_a.extend_from_slice(&[0, 1]);
        two_in_a.extend(stamp(1, 1));
        two_in_a.extend_from_slice(b"\x01a\x01f\x01t\x00\x00\x00");
    }
    let two_in_a_snap = sealed(&told(SNAPSHOT, &two_in_a));
    assert_eq!(
        Board::restore(BoardId::ZERO, &two_in_a_snap, &zero_box_limits),
        Err(RestoreError::Refused(full(Limit::MessagesPerBox, 1)))
    );

    // 7. Journal preflight accounts for existing live messages in first_msg_box (both kept and retired).
    let entry_limits = Limits {
        max_messages_per_box: 2,
        max_total_messages: 3,
        max_labels_per_message: 1,
        max_total_labels: 2,
        ..Limits::default()
    };
    let mut base = station(9, entry_limits);
    let _ = base.send(1, draft("a", &[])).unwrap();
    let _ = base.send(2, draft("a", &[])).unwrap();
    let base_snap = base.board().snapshot();
    // Entry adds 1 message to "a" (dot 2:1) + 3 to "b" (dots 2:2..=2:4) without retiring 9:1..=9:2.
    let mut add_without_retire = [&[2][..], &var(1), &var(3), &var(4)].concat();
    for to in *b"abbb" {
        add_without_retire.extend_from_slice(&[0, 1]);
        add_without_retire.extend(stamp(2, 1));
        add_without_retire.extend_from_slice(&[1, to, 1, b'f', 1, b't', 0, 0, 0]);
    }
    let j1_bytes = framed(&told(DELTA, &add_without_retire));
    let j1 = Journal::read(&j1_bytes).unwrap();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &base_snap,
            &j1,
            &entry_limits
        ),
        Err(RestoreError::Refused(full(Limit::MessagesPerBox, 2)))
    );
    // Same additions, but also retiring 9:1..=9:2 so mailbox "a" ends at 1 <= 2 while total is 4 > 3.
    let mut add_with_retire = add_without_retire;
    add_with_retire.extend_from_slice(&[9, 1, 1, 0]);
    let j2_bytes = framed(&told(DELTA, &add_with_retire));
    let j2 = Journal::read(&j2_bytes).unwrap();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &base_snap,
            &j2,
            &entry_limits
        ),
        Err(RestoreError::Refused(full(Limit::TotalMessages, 3)))
    );

    // 8. Journal entry repeating an existing live message does not treat labels on it as closed.
    let mut repeated_msg = [&[1][..], &var(1), &var(0), &var(1)].concat();
    repeated_msg.extend_from_slice(&[0, 1]);
    repeated_msg.extend(stamp(1, 1));
    repeated_msg.extend_from_slice(b"\x01a\x01f\x01t\x00\x00\x00");
    let one_msg_snap = sealed(&told(SNAPSHOT, &repeated_msg));
    let mut repeat_and_label = [&[1][..], &var(1), &var(3), &var(4)].concat();
    repeat_and_label.extend_from_slice(&[0, 1]);
    repeat_and_label.extend(stamp(1, 1));
    repeat_and_label.extend_from_slice(b"\x01a\x01f\x01t\x00\x00\x00");
    for _ in 0..3 {
        repeat_and_label.extend_from_slice(b"\x00\x02\x01o\x01l\x00\x01\x01");
    }
    let j3_bytes = framed(&told(DELTA, &repeat_and_label));
    let j3 = Journal::read(&j3_bytes).unwrap();
    assert_eq!(
        Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &one_msg_snap,
            &j3,
            &entry_limits
        ),
        Err(RestoreError::Refused(full(Limit::LabelsPerMessage, 1)))
    );
}

#[test]
fn hostile_cross_mailbox_read_mark_never_hides_other_mailbox_messages() {
    // Dot 1:1 is a message in mailbox "a" (topic "t1").
    // Dot 1:2 is a message in mailbox "b" (topic "t2").
    // Dot 1:3 is a hostile read mark for (reader "r", mailbox "b") covering dots 1:1..=1:2.
    let mut body = [&[1][..], &var(1), &var(2), &var(3)].concat();
    body.extend_from_slice(&[0, 1]);
    body.extend(stamp(1, 10));
    body.extend_from_slice(b"\x01a\x01f\x02t1\x00\x00\x00");
    body.extend_from_slice(&[0, 1]);
    body.extend(stamp(1, 20));
    body.extend_from_slice(b"\x01b\x01f\x02t2\x00\x00\x00");
    body.extend_from_slice(b"\x00\x04\x01r\x01b\x01\x01\x01\x01"); // run 1:1..=1:2 for ("r", "b")
    let snap = sealed(&told(SNAPSHOT, &body));
    let glance = Glance::new(BoardId::ZERO, &snap, &Journal::default()).unwrap();
    let r = address("r");
    let a = address("a");
    let b = address("b");
    let t1 = fora::Topic::new("t1").unwrap();
    let counts = glance.unread_counts(&r);
    assert_eq!(counts.len(), 1);
    assert_eq!(counts.get(&a).map(|n| n.get()), Some(1));
    assert!(!counts.contains_key(&b));
    assert_eq!(glance.unread(&r, &a).len(), 1);
    assert_eq!(glance.unread_in_topic(&r, &a, &t1).len(), 1);
    assert_eq!(
        glance
            .unread_newest_in_topic(&r, &a, &t1)
            .map(|(c, _)| c.get()),
        Some(1)
    );
    let root_a = fora::ThreadId::new(glance.unread(&r, &a)[0].id);
    assert_eq!(glance.unread_in_thread(&r, &a, root_a).len(), 1);
    assert_eq!(
        glance
            .unread_newest_in_thread(&r, &a, root_a)
            .map(|(c, _)| c.get()),
        Some(1)
    );
}

#[test]
fn board_id_is_enforced_across_frames_snapshots_journals_and_apis() {
    let alpha = BoardId::from_bytes(*b"board-alpha-0001");
    let beta = BoardId::from_bytes(*b"board-beta-00002");
    assert_eq!(alpha.to_string().parse::<BoardId>(), Ok(alpha));
    assert_eq!("short".parse::<BoardId>(), Err(ParseError::BoardId));
    assert_eq!(
        "0123456789ABCDEF0123456789abcdef".parse::<BoardId>(),
        Err(ParseError::BoardId)
    );

    let limits = Limits::default();
    let mut a = Station::new(alpha, 1.try_into().unwrap(), &limits).unwrap();
    let mut b = Station::new(beta, 2.try_into().unwrap(), &limits).unwrap();
    let _ = save(&mut a);
    let _ = save(&mut b);
    let _ = a.send(NOW, draft("m", b"from alpha")).unwrap();
    let entry_a = due(&mut a);
    let journal_a_bytes = entry_a.bytes().to_vec();
    let delta_a = entry_a.done();
    let snap_a = a.board().snapshot();
    let beacon_a = a.saved().unwrap().beacon();
    let beacon_a_bytes = beacon_a.encode();
    let frame_a = &delta_a.frames(&limits)[0];

    let _ = b.send(NOW, draft("m", b"from beta")).unwrap();
    let delta_b = save(&mut b);
    let snap_b = b.board().snapshot();
    let beacon_b = b.saved().unwrap().beacon();

    // Header peeking extracts BoardId for peer frames and rejects snapshots/short/invalid headers.
    assert_eq!(Frame::board_id(frame_a), Ok(alpha));
    assert_eq!(Frame::board_id(&beacon_a_bytes), Ok(alpha));
    assert_eq!(Frame::board_id(&snap_a), Err(DecodeError::Kind(SNAPSHOT)));
    assert_eq!(Frame::board_id(&frame_a[..21]), Err(DecodeError::Truncated));
    assert_eq!(
        Frame::board_id(b"nope000000000000000000"),
        Err(DecodeError::Magic)
    );

    // Intact snapshot of another board -> WrongBoard (is_damage == false).
    let wrong_a_for_b = DecodeError::WrongBoard {
        expected: beta,
        actual: alpha,
    };
    assert!(!wrong_a_for_b.is_damage());
    assert_eq!(
        Board::restore(beta, &snap_a, &limits),
        Err(RestoreError::Decode(wrong_a_for_b))
    );
    assert_eq!(
        Station::recover(
            beta,
            2.try_into().unwrap(),
            &snap_a,
            &Journal::default(),
            &limits
        ),
        Err(RestoreError::Decode(wrong_a_for_b))
    );
    assert_eq!(
        Glance::new(beta, &snap_a, &Journal::default()).unwrap_err(),
        wrong_a_for_b
    );

    // Corrupted byte inside snapshot board_id -> DamagedSnapshot (is_damage == true), not WrongBoard.
    let mut corrupt_id = snap_a.clone();
    corrupt_id[6] ^= 0x01;
    assert_eq!(
        Board::restore(alpha, &corrupt_id, &limits),
        Err(RestoreError::Decode(DecodeError::DamagedSnapshot))
    );
    assert_eq!(
        Board::restore(beta, &corrupt_id, &limits),
        Err(RestoreError::Decode(DecodeError::DamagedSnapshot))
    );
    assert_eq!(
        Glance::new(beta, &corrupt_id, &Journal::default()).unwrap_err(),
        DecodeError::DamagedSnapshot
    );

    // Intact journal entry from board alpha replayed on board beta -> WrongBoard (not damage).
    let journal_a = Journal::read(&journal_a_bytes).unwrap();
    assert_eq!(
        Station::recover(beta, 2.try_into().unwrap(), &snap_b, &journal_a, &limits),
        Err(RestoreError::Decode(wrong_a_for_b))
    );
    assert_eq!(
        Glance::new(beta, &snap_b, &journal_a).unwrap_err(),
        wrong_a_for_b
    );

    // Frame::decode rejects wrong-board delta and beacon as non-damage WrongBoard.
    assert_eq!(Frame::decode(beta, frame_a, &limits), Err(wrong_a_for_b));
    assert_eq!(
        Frame::decode(beta, &beacon_a_bytes, &limits),
        Err(wrong_a_for_b)
    );

    // In-memory APIs refuse cross-board deltas/beacons without mutating state.
    let before_b = b.board().clone();
    let refusal = Refusal::WrongBoard {
        expected: beta,
        actual: alpha,
    };
    assert_eq!(b.absorb(NOW, &delta_a), Err(refusal));
    assert_eq!(b.board(), &before_b);
    assert_eq!(Delta::join(beta, [delta_b, delta_a]), Err(refusal));
    assert_eq!(b.saved().unwrap().owed(&beacon_a), Err(refusal));
    assert_eq!(b.board().is_behind(&beacon_a), Err(refusal));
    assert_eq!(
        a.saved().unwrap().owed(&beacon_b),
        Err(Refusal::WrongBoard {
            expected: alpha,
            actual: beta,
        })
    );

    // Empty join preserves explicit BoardId.
    let empty_alpha = Delta::join(alpha, []).unwrap();
    assert!(empty_alpha.is_empty());
    assert_eq!(empty_alpha.board_id(), alpha);
    assert_eq!(empty_alpha, Delta::empty(alpha));
}

#[test]
fn adversarial_kind_varints_and_every_board_id_bit_flip_fail_closed() {
    use DecodeError::{DamagedSnapshot, NotCanonical, Truncated, WrongBoard};
    let limits = Limits::default();
    let board = BoardId::from_bytes(*b"f16a-board-id-01");
    let claim_with_kind = |kind_bytes: &[u8], tail: &[u8]| {
        let mut spans = vec![1, 1, 0, 1, 0, 1];
        spans.extend(stamp(1, 1));
        spans.extend_from_slice(b"\x01m\x01f\x01t");
        spans.extend_from_slice(kind_bytes);
        spans.extend_from_slice(tail);
        spans
    };
    let kind_cases = [
        (
            "overlong zero",
            claim_with_kind(&[0x80, 0x00], &[0, 0]),
            NotCanonical("padded integer"),
        ),
        (
            "overlong one",
            claim_with_kind(&[0x81, 0x00], &[0, 0]),
            NotCanonical("padded integer"),
        ),
        (
            "overflow 65536",
            claim_with_kind(&[0x80, 0x80, 0x04], &[0, 0]),
            NotCanonical("message kind past u16::MAX"),
        ),
        (
            "overflow u64::MAX",
            claim_with_kind(&var(u64::MAX), &[0, 0]),
            NotCanonical("message kind past u16::MAX"),
        ),
        ("truncated kind", claim_with_kind(&[0x80], &[]), Truncated),
    ];
    for (name, spans, expected) in kind_cases {
        let frame = told(DELTA, &spans);
        let snap = sealed(&told(SNAPSHOT, &spans));
        assert_eq!(
            Frame::decode(BoardId::ZERO, &frame, &limits),
            Err(expected),
            "{name} frame"
        );
        assert_eq!(restored(&snap), expected, "{name} restore");
        assert_eq!(glimpsed(&snap), expected, "{name} glance");
        assert_eq!(replayed(&frame), expected, "{name} journal");
    }

    // Single-bit flip at every byte offset of the 16-byte BoardId (header bytes 6..22).
    let mut st = Station::new(board, 1.try_into().unwrap(), &limits).unwrap();
    let _ = save(&mut st);
    let _ = st.send(NOW, draft("alice", b"hello")).unwrap();
    let delta = save(&mut st);
    let frame = delta.frames(&limits).remove(0);
    let beacon = st.saved().unwrap().beacon().encode();
    let snap = st.board().snapshot();

    for offset in 6..22 {
        for bit in [0x01u8, 0x80u8] {
            // Snapshot: fingerprint covers BoardId, so any flip is DamagedSnapshot (is_damage == true).
            let mut bad_snap = snap.clone();
            bad_snap[offset] ^= bit;
            let r_err = Board::restore(board, &bad_snap, &limits).unwrap_err();
            assert_eq!(
                r_err,
                RestoreError::Decode(DamagedSnapshot),
                "snap offset {offset} bit {bit:#x}"
            );
            assert!(r_err.is_damage());
            assert_eq!(
                Glance::new(board, &bad_snap, &Journal::default()).unwrap_err(),
                DamagedSnapshot
            );

            // Delta and Beacon frames have no trailing checksum: BoardId flip reports WrongBoard.
            let mut bad_frame = frame.clone();
            bad_frame[offset] ^= bit;
            let f_err = Frame::decode(board, &bad_frame, &limits).unwrap_err();
            assert!(matches!(f_err, WrongBoard { expected, .. } if expected == board));
            assert!(!f_err.is_damage());

            let mut bad_beacon = beacon.clone();
            bad_beacon[offset] ^= bit;
            let b_err = Frame::decode(board, &bad_beacon, &limits).unwrap_err();
            assert!(matches!(b_err, WrongBoard { expected, .. } if expected == board));
            assert!(!b_err.is_damage());
        }
    }
}

/// Differential oracle over zero-alloc preflight vs canonical wire decode for `Delta`, `Beacon`,
/// and `Journal`: every truncation, trailing byte, and single-byte bit flip either fails closed
/// without panicking or produces a canonical value that re-encodes identically.
#[test]
fn preflight_and_full_decode_agree_across_mutated_frames_beacons_and_journals() {
    let limits = Limits::default();
    let board = BoardId::from_bytes([0x5a; 16]);
    let mut s1 = Station::new(board, 1.try_into().unwrap(), &limits).unwrap();
    let _ = s1.snapshot().done();
    let m1 = s1.send(NOW, draft("alice", b"alpha")).unwrap().id;
    let m2 = s1.send(NOW + 1, draft("bob", b"beta")).unwrap().id;
    s1.label(
        &address("alice"),
        &fora::Subject::Message(m1),
        &fora::Label::new("pin").unwrap(),
    )
    .unwrap();
    s1.mark_read(&address("alice"), &address("alice"), [m1])
        .unwrap();
    let mut journal_bytes = Vec::new();
    let delta = match s1.save() {
        fora::Save::Entry(e) => {
            journal_bytes.extend_from_slice(e.bytes());
            e.done()
        }
        other => panic!("expected entry, got {other:?}"),
    };
    let _ = s1.supersede(NOW + 2, m2, draft("bob", b"gamma")).unwrap();
    match s1.save() {
        fora::Save::Entry(e) => {
            journal_bytes.extend_from_slice(e.bytes());
            let _ = e.done();
        }
        other => panic!("expected entry, got {other:?}"),
    }

    let delta_frame = delta.frames(&limits).remove(0);
    let beacon_frame = s1.beacon().unwrap().encode();

    // 1. Every prefix truncation of Delta and Beacon fails closed.
    for cut in 0..delta_frame.len() {
        assert!(
            Frame::decode(board, &delta_frame[..cut], &limits).is_err(),
            "truncated delta at {cut} must fail"
        );
    }
    for cut in 0..beacon_frame.len() {
        assert!(
            Frame::decode(board, &beacon_frame[..cut], &limits).is_err(),
            "truncated beacon at {cut} must fail"
        );
    }

    // 2. Trailing bytes on Delta and Beacon always fail closed.
    let mut trail_delta = delta_frame.clone();
    trail_delta.push(0x01);
    assert!(Frame::decode(board, &trail_delta, &limits).is_err());
    let mut trail_beacon = beacon_frame.clone();
    trail_beacon.push(0x01);
    assert!(Frame::decode(board, &trail_beacon, &limits).is_err());

    // 3. Single-byte bit flips across every byte of Delta and Beacon: if accepted, must re-encode
    //    identically (canonical bijection) and pass round-trip decode.
    for i in 0..delta_frame.len() {
        for mask in [0x01u8, 0x80u8, 0xffu8] {
            let mut mutated = delta_frame.clone();
            mutated[i] ^= mask;
            if let Ok(Frame::Delta(d)) = Frame::decode(board, &mutated, &limits) {
                let reencoded = d.frames(&limits);
                assert_eq!(reencoded.len(), 1);
                assert_eq!(reencoded[0], mutated, "non-canonical delta accepted at {i}");
            }
        }
    }
    for i in 0..beacon_frame.len() {
        for mask in [0x01u8, 0x80u8, 0xffu8] {
            let mut mutated = beacon_frame.clone();
            mutated[i] ^= mask;
            if let Ok(Frame::Beacon(b)) = Frame::decode(board, &mutated, &limits) {
                assert_eq!(b.encode(), mutated, "non-canonical beacon accepted at {i}");
            }
        }
    }

    // 4. Journal pre-scan vs independent reference oracle across every cut and single-byte flip.
    let ref_journal = |buf: &[u8]| -> Result<usize, DecodeError> {
        let mut count = 0usize;
        let mut off = 0usize;
        while off + 8 <= buf.len() {
            let len = u64::from_be_bytes(buf[off..off + 8].try_into().unwrap());
            let tail = &buf[off + 8..];
            let comp = &tail[..tail.len().min(8)];
            if !(!len).to_be_bytes().starts_with(comp) {
                return Err(DecodeError::DamagedJournal(off));
            }
            if tail.len() < 16 {
                break;
            }
            let sum = u64::from_be_bytes(tail[8..16].try_into().unwrap());
            let Ok(flen) = usize::try_from(len) else {
                break;
            };
            if tail.len() - 16 < flen {
                break;
            }
            let frame = &tail[16..16 + flen];
            let fnv = frame.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| {
                (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
            });
            if sum != fnv {
                return Err(DecodeError::DamagedJournal(off));
            }
            count += 1;
            off += 24 + flen;
        }
        Ok(count)
    };

    for cut in 0..=journal_bytes.len() {
        let slice = &journal_bytes[..cut];
        assert_eq!(
            Journal::read(slice).map(|j| (&j).into_iter().count()),
            ref_journal(slice),
            "journal cut {cut}"
        );
    }
    for i in 0..journal_bytes.len() {
        let mut mutated = journal_bytes.clone();
        mutated[i] ^= 0x55;
        assert_eq!(
            Journal::read(&mutated).map(|j| (&j).into_iter().count()),
            ref_journal(&mutated),
            "journal flip at {i}"
        );
    }
}
