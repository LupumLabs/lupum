//! Bytes: one spelling per value, and what no station wrote is refused by every reader alike, which
//! says whether it is damaged or only newer.

mod support;

use fora::{
    Board, Cursor, DecodeError, Delta, Frame, Glance, Journal, Limit, Limits, MessageId, Query,
    RestoreError, Unread,
};
use proptest::prelude::*;
use support::*;

const DELTA: u8 = 1;
const BEACON: u8 = 2;
const SNAPSHOT: u8 = 3;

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
    let error = undecoded(Board::restore(limits, snapshot));
    let none: [&[u8]; 0] = [];
    let station = replay(9.try_into().unwrap(), limits, snapshot, &none);
    assert_eq!(undecoded(station), error);
    error
}

/// What those say who only look at it.
fn glimpsed(snapshot: &[u8]) -> DecodeError {
    let me = address("m");
    let error = Glance::new(snapshot, &Journal::default()).unwrap_err();
    assert_eq!(Unread::peek(snapshot, &me, &me), Err(error));
    assert_eq!(Unread::peek_recent(snapshot, &me, &me, 1, 1), Err(error));
    error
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
        assert_eq!(Glance::new(&empty, &journal).unwrap_err(), error);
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
        (claim(&[b"\x03\x01r\x01m\x01\x01\x01", &top]), past),
        (claim(&[&[2, 0xff], b"o"]), Truncated),
    ];
    // Cut to 32 bits, the second would be zero.
    for huge in [u64::MAX, 1 << 32] {
        let n = var(huge);
        let gap = [&[1, 1, 3, 1], &n[..], &[0; 9]].concat();
        let body = claim(&[&[1], &stamp(1, 1), b"\x01m\x01f\x01t\x00", &n]);
        cases.extend([
            (gap, NotCanonical("claim outside its span")),
            ([&[1, 1], &var(u64::MAX - 1)[..], &n].concat(), Truncated),
            (claim(&[b"\x03\x01r\x01m", &n]), Truncated),
            (body, Truncated),
        ]);
    }
    for (spans, error) in cases {
        let (frame, snapshot) = (told(DELTA, &spans), sealed(&told(SNAPSHOT, &spans)));
        assert_eq!(Frame::decode(&frame, &limits), Err(error), "{spans:x?}");
        assert_eq!(restored(&snapshot), error, "{spans:x?}");
        assert_eq!(glimpsed(&snapshot), error, "{spans:x?}");
        assert_eq!(replayed(&frame), error, "{spans:x?}");
    }

    for huge in [u64::MAX, 1 << 32] {
        let frame = raw(BEACON, &[&[0], &var(huge), &[1, 0, 0, 0, 0]]);
        assert_eq!(Frame::decode(&frame, &limits), Err(Truncated));
    }
    // Stations; the runs of station 1; the dots in its one run, from 3.
    let row = [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0];
    let crowded = DecodeError::ContextExceptions {
        max: limits.max_context_exceptions,
    };
    let contexts = [
        ([&[1][..], &[0xff; 4]].concat(), DecodeError::Context),
        ([&row[..], &[0xff; 4]].concat(), DecodeError::Context),
        (
            [
                &row[..],
                &[0, 0, 0, 1],
                &[0, 0, 0, 0, 0, 0, 0, 3],
                &(1u64 << 32).to_be_bytes(),
            ]
            .concat(),
            crowded,
        ),
    ];
    for (context, error) in contexts {
        let frame = raw(BEACON, &[&[0, context.len() as u8], &context]);
        assert_eq!(Frame::decode(&frame, &limits), Err(error));
    }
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

/// The snapshots every version of this crate has to read.
fn frozen_snapshots() -> Vec<Vec<u8>> {
    let lines = include_str!("golden/v1.txt").lines();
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
fn a_frozen_snapshot_cut_or_changed_anywhere_is_refused_alike_by_all() {
    let snapshots = frozen_snapshots();
    assert!(snapshots.len() >= 2);
    for whole in snapshots {
        assert!(Board::restore(Limits::default(), &whole).is_ok());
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

/// A host that took a newer file for a damaged one would put it aside.
#[test]
fn a_newer_version_is_told_from_damage_by_every_reader() {
    let limits = Limits::default();
    let mut sender = station(1, limits);
    let sent = sender.send(NOW, draft("m", b"news")).unwrap();
    let [delta] = &sent.delta.frames(&limits)[..] else {
        panic!("expected one frame");
    };
    let (whole, beacon) = (sender.board().snapshot(), sender.board().beacon().encode());
    for version in [2, 3, 0x7f, 0x80, 0xff] {
        let newer = DecodeError::Version(version);
        let of = |bytes: &[u8]| {
            let mut bytes = bytes.to_vec();
            bytes[4] = version;
            bytes
        };
        // As it was printed, with a print of its own, in another grammar, and cut short.
        let written = of(&whole[..whole.len() - 8]);
        let other = [&written[..5], &[9, 9]].concat();
        for snapshot in [&of(&whole), &printed(&written), &other, &written[..5]] {
            assert_eq!(restored(snapshot), newer);
            assert_eq!(glimpsed(snapshot), newer);
        }
        for frame in [&of(delta), &of(&beacon), &of(&whole), &other, &written[..5]] {
            assert_eq!(Frame::decode(frame, &limits), Err(newer));
            assert_eq!(replayed(frame), newer);
        }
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

/// On the floor a span is honest shorthand. Past a gap it would cost a dot apiece.
#[test]
fn a_span_over_the_whole_counter_space_is_free_on_the_floor_alone() {
    let limits = Limits::default();
    let span = |station, first, extent| {
        let body = [&stamp(0, 1)[..], &[station, first], &var(extent), &[0]].concat();
        decode(&raw(DELTA, &[&body]), &limits)
    };
    let mut victim = station(9, limits);
    let _ = victim.absorb(NOW, &span(1, 1, u64::MAX - 1)).unwrap();
    assert_eq!(victim.board().seen().exceptions_len(), 0);
    let before = victim.board().clone();
    let refusal = victim.absorb(NOW, &span(2, 2, u64::MAX - 2)).unwrap_err();
    assert_eq!(
        refusal,
        full(Limit::ContextExceptions, limits.max_context_exceptions)
    );
    assert_eq!(&before, victim.board());
}

/// A host reads what an earlier one wrote, so these bytes stay as they are.
#[test]
fn a_journal_entry_is_its_length_its_complement_a_checksum_and_the_frame() {
    let limits = Limits::default();
    // Seen and retired: 1:1.
    let mut horizon = [0; 17];
    (horizon[0], horizon[8]) = (1, 1);
    let frame = raw(DELTA, &[&horizon, &[1, 1, 0, 0]]);
    let head = [27, 0xffff_ffff_ffff_ffe4, 0x7501_1e84_7481_25e9_u64].map(u64::to_be_bytes);
    let entry = Journal::entry(&decode(&frame, &limits));
    assert_eq!(entry, [head.as_flattened(), &frame].concat());
    assert_eq!(entry, framed(&frame));
    assert!(Journal::entry(&Delta::default()).is_empty());
}

/// A crash can end the file anywhere, and what it cuts had not been shipped. Any other change is an
/// error that names its entry: even a length that now runs past the end, which would pass for a
/// crash and hide the rest, and even in a head that is cut too.
#[test]
fn a_journal_tells_a_cut_from_damage_at_every_byte() {
    let mut sender = station(1, Limits::default());
    let (mut bytes, mut ends) = (Vec::new(), vec![0]);
    for body in [&b""[..], b"news", &[7; 300]] {
        let sent = sender.send(NOW, draft("inbox", body)).unwrap();
        bytes.extend(Journal::entry(&sent.delta));
        ends.push(bytes.len());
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
        let owed = sender.board().owed(&station(2, limits).board().beacon());
        let [whole] = &owed.frames(&roomy)[..] else {
            panic!("expected one frame");
        };
        let split = owed.frames(&limits);
        for frame in &split {
            assert!(Frame::decode(frame, &limits).is_ok() && is_canonical(frame, &limits));
        }
        let fits = whole.len() <= limits.max_frame_bytes;
        assert_eq!(split.len(), if fits { 1 } else { 2 });
        let _ = sizes.insert(whole.len());
    }
    let max = limits.max_frame_bytes;
    assert!(sizes.contains(&max) && sizes.contains(&(max + 1)));
}

/// Whatever decodes must encode back to the very same bytes.
fn is_canonical(bytes: &[u8], limits: &Limits) -> bool {
    match Frame::decode(bytes, limits) {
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
    // Past a gap a long one would cost a dot apiece, so it is refused. On the floor it is free.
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
            b"\x01m\x01f\x01t\x00\x01x",
        ]
        .concat(),
        2 => [b"\x02\x01o\x01l\x00", &[3 - station][..], &var(near)].concat(),
        _ => [
            b"\x03\x01r\x01m\x02\x01",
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

proptest! {
    #[test]
    fn damaged_frames_refuse_or_stay_canonical(
        script in script(24),
        damage in prop::collection::vec(damage(), 1..3),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let limits = fleet.limits;
        let mut victim = station(9, limits);
        let beacons = fleet.stations.iter().map(|s| s.board().beacon().encode());
        for bytes in fleet.log.iter().cloned().chain(beacons) {
            prop_assert!(is_canonical(&bytes, &limits));
            prop_assert!(Frame::decode(&bytes, &limits).is_ok());
            prop_assert!(Frame::decode(&bytes[..bytes.len() - 1], &limits).is_err());
            let mut bytes = bytes;
            damage.iter().for_each(|damage| harm(&mut bytes, damage));
            prop_assert!(is_canonical(&bytes, &limits));
            match Frame::decode(&bytes, &limits) {
                Ok(Frame::Delta(delta)) => {
                    let before = victim.board().clone();
                    if victim.absorb(NOW, &delta).is_err() {
                        prop_assert_eq!(&before, victim.board());
                    }
                }
                Ok(Frame::Beacon(beacon)) => {
                    let _ = victim.board().owed(&beacon);
                    let _ = victim.board().lags(&beacon);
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
            prop_assert_eq!(Board::restore(fleet.limits, &bytes).is_ok(), bytes == whole);
            // Under a print of its own, only the grammar is left to refuse it.
            let mut written = whole[..whole.len() - SEAL].to_vec();
            damage.iter().for_each(|damage| harm(&mut written, damage));
            let forged = sealed(&written);
            if let Ok(board) = Board::restore(fleet.limits, &forged) {
                prop_assert_eq!(board.snapshot(), forged);
            }
        }
    }

    #[test]
    fn arbitrary_bytes_never_panic(
        kind in 0..5u8,
        body in prop::collection::vec(any::<u8>(), 0..256),
    ) {
        let limits = Limits::default();
        let framed = [b"fora\x01".as_slice(), &[kind], &body].concat();
        prop_assert!(is_canonical(&framed, &limits));
        let _ = Frame::decode(&body, &limits);
        let _ = Board::restore(limits, &framed);
        let _ = Board::restore(limits, &sealed(&framed));
    }

    #[test]
    fn text_identities_have_one_spelling(raw in "[0-9:+ -]{0,12}|[0-9]{1,11}:[0-9]{1,21}") {
        if let Ok(id) = raw.parse::<MessageId>() {
            prop_assert_eq!(id.to_string(), raw);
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
        let glance = Glance::new(&snapshot, &journal);
        if let Err(error) = Unread::peek(&snapshot, &reader, &mailbox) {
            prop_assert_eq!(glance.as_ref().unwrap_err(), &error);
        }
        let station = match replay(9.try_into().unwrap(), limits, &snapshot, &entries) {
            Ok(station) => station,
            // An entry's bytes, not a ceiling: a glance refuses them too, and for the same reason.
            Err(RestoreError::Decode(error)) if Board::restore(limits, &snapshot).is_ok() => {
                prop_assert_eq!(glance.unwrap_err(), error);
                return Ok(());
            }
            Err(_) => return Ok(()),
        };
        let board = station.board();
        let (unread, recent) = glance.unwrap().recent(&reader, &mailbox, usize::MAX, 0);
        prop_assert_eq!(unread.count, board.unread(&reader, &mailbox));
        let query = Query::mailbox(mailbox).unread_by(reader).newest_first();
        let listed: Vec<_> = recent.iter().map(|preview| preview.id).collect();
        prop_assert_eq!(listed, ids(board, &query));
        prop_assert_eq!(&Board::restore(limits, &board.snapshot()).unwrap(), board);
    }
}
