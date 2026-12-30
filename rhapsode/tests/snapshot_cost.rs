//! What it costs to read a snapshot, for texts of several shapes. Run it alone, with
//! `cargo test --release --test snapshot_cost -- --ignored --nocapture`. To compare, copy it
//! into an older commit under the names there: at `1705f60`, `receive_change` for `receive`,
//! `Rhapsode` for `Text` and `Limits::default()` for `TextLimits::MAX`, all at the crate root.

use std::time::Instant;

use rhapsode::text::{Change, DocumentId, Snapshot, TextLimits};
use rhapsode::{Text, Writer};

/// A station and one of its counters.
type Dot = (u32, u64);
/// The side of an anchor on which a run stands.
const AFTER: u8 = 1;
const BEFORE: u8 = 2;

/// The inserted runs of a change, and how many. Spelling a million elements takes far
/// less time than typing them.
#[derive(Default)]
struct Runs(Vec<u8>, u32);

impl Runs {
    /// Adds a run at a tick, with its text, or its length if it was removed.
    fn add(&mut self, first: Dot, tick: u64, anchor: Option<(u8, Dot)>, text: Result<&str, u32>) {
        let dot = |dot: Dot| [&dot.0.to_be_bytes()[..], &dot.1.to_be_bytes()].concat();
        let anchor = anchor.map_or(vec![0], |(side, held)| [vec![side], dot(held)].concat());
        let (tag, len) = text.map_or_else(|len| (0, len), |text| (1, text.len() as u32));
        let fields = [dot(first), tick.to_be_bytes().into(), anchor, vec![tag]];
        self.1 += 1;
        self.0.extend(fields.concat());
        self.0.extend(len.to_be_bytes());
        self.0.extend(text.unwrap_or_default().bytes());
    }

    /// The text of someone who receives them all.
    fn received(self) -> Snapshot {
        let head = [&b"RHAP\x01\x04\x01"[..], &[0; 16], &self.1.to_be_bytes()].concat();
        let mut frame = [&head[..], &self.0, &[0; 4]].concat();
        let crc = frame.iter().fold(u32::MAX, |crc, &byte| {
            let step = |crc, _| (crc >> 1) ^ (0xedb8_8320 * (crc & 1));
            (0..8).fold(crc ^ u32::from(byte), step)
        });
        frame.extend((!crc).to_be_bytes());
        let change = Change::from_bytes(&frame, TextLimits::MAX).unwrap();
        let writer = Writer::assume_exclusive(u32::MAX);
        let mut reader = Text::new(DocumentId(0), writer, TextLimits::MAX);
        reader.receive(&change).unwrap();
        reader.into_snapshot()
    }
}

/// Two writers take turns at one place, on one side of what the other just typed.
fn take_turns(runs: &mut Runs, n: u64, side: u8) {
    let dot = |at: u64| (1 + (at % 2) as u32, 1 + at / 2);
    for at in 0..n {
        let last = at.checked_sub(1).map(|last| (side, dot(last)));
        runs.add(dot(at), at + 1, last, Ok("x"));
    }
}

/// Four writers type words all over the text, and strike out the end of every third.
fn edit_all_over(runs: &mut Runs, n: u64) {
    let (mut all, mut ends, mut seed) = (Vec::<Dot>::new(), [0; 4], 1u64);
    let mut below = |bound: u64| {
        seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        (seed >> 33) % bound
    };
    while all.len() < n as usize {
        let held = all.len() as u64;
        let place = (held > 0).then(|| (BEFORE, all[below(held) as usize]));
        let (writer, len) = (below(4), (1 + below(8)).min(n - held));
        let gone = if below(3) == 0 { below(len) } else { 0 };
        let (end, kept) = (&mut ends[writer as usize], len - gone);
        let dot = |offset| (1 + writer as u32, *end + offset);
        runs.add(dot(1), held + 1, place, Ok(&"a word. "[..kept as usize]));
        if gone > 0 {
            let last = Some((AFTER, dot(kept)));
            runs.add(dot(kept + 1), held + 1 + kept, last, Err(gone as u32));
        }
        all.extend((1..=len).map(dot));
        *end += len;
    }
}

type Shape = (&'static str, fn(&mut Runs, u64));

const SHAPES: [Shape; 6] = [
    ("one long run", |runs, n| {
        runs.add((1, 1), 1, None, Ok(&"x".repeat(n as usize)));
    }),
    ("typed backwards", |runs, n| take_turns(runs, n, BEFORE)),
    ("alternating", |runs, n| take_turns(runs, n, AFTER)),
    ("small edits", edit_all_over),
    ("every second deleted", |runs, n| {
        for at in 1..=n {
            let last = (at > 1).then(|| (AFTER, (1, at - 1)));
            let text = if at % 2 == 0 { Err(1) } else { Ok("x") };
            runs.add((1, at), at, last, text);
        }
    }),
    ("one element a station", |runs, n| {
        (1..=n).for_each(|station| runs.add((station as u32, 1), 1, None, Ok("x")));
    }),
];

fn measure((name, spell): Shape, n: u64, rounds: usize) {
    let mut runs = Runs::default();
    spell(&mut runs, n);
    let text = runs.received();
    let frame = text.to_bytes().unwrap();
    let mut taken = Vec::from_iter((0..rounds).map(|_| {
        let start = Instant::now();
        let read = Snapshot::from_bytes(&frame, TextLimits::MAX);
        let taken = start.elapsed();
        assert!(read.unwrap() == text);
        taken.as_secs_f64() * 1e3
    }));
    taken.sort_by(f64::total_cmp);
    let (min, median, bytes) = (taken[0], taken[rounds / 2], frame.len());
    println!("| {name} | {n} | {bytes} | {min:.1} | {median:.1} |");
}

#[test]
#[ignore = "a benchmark"]
fn reading_a_snapshot() {
    println!("| shape | elements | bytes | min ms | median ms |\n|---|---|---|---|---|");
    for (n, rounds) in [(100_000, 9), (1_000_000, 3)] {
        for shape in SHAPES {
            measure(shape, n, rounds);
        }
    }
}
