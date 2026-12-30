//! Frame layouts as WIRE.md states them, apart from any codec. A new
//! envelope changes this file and no other part of the suite.

use std::collections::{BTreeMap, BTreeSet};

// The version and a text. A change and a snapshot of one differ only in their kind.
const TEXT: &[u8] = b"RHAP\x01\x04";
const KIND: usize = 1;
const DOCUMENT: usize = 16;

/// A station and one of its counters.
type Dot = (u32, u64);

struct Element {
    /// 0 for the origin, 1 for after the dot, 2 for before it.
    side: u8,
    anchor: Dot,
    tick: u64,
    /// Absent if it was removed.
    character: Option<char>,
}

/// The text that these changes and snapshots spell, worked out from their bytes and the
/// documented order alone.
pub fn text<'a>(frames: impl IntoIterator<Item = &'a [u8]>) -> String {
    let (mut elements, mut removed) = (BTreeMap::new(), BTreeSet::new());
    for frame in frames {
        let (payload, seal) = frame.split_last_chunk().unwrap();
        assert_eq!(crc32(payload), u32::from_be_bytes(*seal), "checksum");
        let mut fields = Fields(payload.strip_prefix(TEXT).unwrap());
        fields.bytes(KIND + DOCUMENT);
        for _ in 0..fields.u32() {
            let (station, first) = fields.dot();
            let tick = fields.u64();
            let [mut side] = fields.fixed();
            let mut anchor = if side == 0 { (0, 0) } else { fields.dot() };
            let ([content], len) = (fields.fixed(), fields.u32() as usize);
            let run = match content {
                0 => vec![None; len],
                _ => std::str::from_utf8(fields.bytes(len))
                    .unwrap()
                    .chars()
                    .map(Some)
                    .collect(),
            };
            for (offset, character) in (0..).zip(run) {
                let dot = (station, first + offset);
                let tick = tick + offset;
                elements.insert(
                    dot,
                    Element {
                        side,
                        anchor,
                        tick,
                        character,
                    },
                );
                (side, anchor) = (1, dot);
            }
        }
        for _ in 0..fields.u32() {
            let (station, first) = fields.dot();
            removed.extend((first..first + u64::from(fields.u32())).map(|dot| (station, dot)));
        }
        assert!(fields.0.is_empty(), "trailing bytes");
    }
    let mut text = String::new();
    read(&elements, &removed, 0, (0, 0), &mut text);
    text
}

// The latest element after an anchor reads first, and the earliest one before it.
fn read(
    elements: &BTreeMap<Dot, Element>,
    removed: &BTreeSet<Dot>,
    side: u8,
    anchor: Dot,
    text: &mut String,
) {
    let placed = elements
        .iter()
        .filter(|(_, e)| (e.side, e.anchor) == (side, anchor));
    let mut placed: Vec<_> = placed
        .map(|(&dot, e)| (e.tick, dot.0, dot, e.character))
        .collect();
    placed.sort_unstable();
    if side != 2 {
        placed.reverse();
    }
    for (_, _, dot, character) in placed {
        read(elements, removed, 2, dot, text);
        text.extend(character.filter(|_| !removed.contains(&dot)));
        read(elements, removed, 1, dot, text);
    }
}

struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn bytes(&mut self, len: usize) -> &'a [u8] {
        let (field, rest) = self.0.split_at(len);
        self.0 = rest;
        field
    }

    fn fixed<const N: usize>(&mut self) -> [u8; N] {
        self.bytes(N).try_into().unwrap()
    }

    fn u32(&mut self) -> u32 {
        u32::from_be_bytes(self.fixed())
    }

    fn u64(&mut self) -> u64 {
        u64::from_be_bytes(self.fixed())
    }

    fn dot(&mut self) -> Dot {
        (self.u32(), self.u64())
    }
}

/// CRC-32/ISO-HDLC, bit by bit.
fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xedb8_8320 * (crc & 1))
        })
    })
}

// The first run of a snapshot follows the header of the frame, the document and the
// count of runs. Its counter ends 11 bytes on and its tick 19, before its anchor.
const FIRST: usize = 7 + 16 + 4;
// The body of a collection follows the header and a scope of 40 bytes. After the count of runs,
// each has a station, its first counter and its last. After the count of records, each has a
// station, its counter, a tag and an item.
const RUNS: usize = 7 + 40 + 4;
const RECORDS: usize = RUNS + 20 + 4;

/// The frame with one flaw. Those that are not mere damage are sealed again, so that
/// something other than the checksum must notice them.
///
/// Those of a collection need a frame with one run, and one record if they alter that.
pub fn forge(frame: &[u8], flaw: &str) -> Vec<u8> {
    let mut frame = frame.to_vec();
    let end = frame.len();
    // Offsets below zero count from the end.
    let (offset, bytes): (isize, &[u8]) = match flaw {
        "empty" => return Vec::new(),
        "beheaded" => return frame[1..].to_vec(),
        "cut" => return frame[..end - 1].to_vec(),
        // It has seen nothing.
        "no context" => {
            frame.drain(RUNS..RUNS + 20);
            (RUNS as isize - 1, &[0])
        }
        "extended" => return [&frame, &b"x"[..]].concat(),
        "flipped" => {
            frame[end - 1] ^= 1;
            return frame;
        }
        // Any frame of a text, checkpoints included.
        "another version" => (4, &[3]),
        "another family" => (5, &[6]),
        "another kind" => (6, &[6]),
        "kind of records alone" => (6, &[4]),
        "change of a register" => (5, &[1]),
        // Snapshots of a text whose only run starts at the origin.
        "history gap" => (FIRST as isize + 11, &[2]),
        "impossible rank" => (FIRST as isize + 19, &[2]),
        "anchored nowhere" => {
            // At tick two, after an element of station nine.
            let absent = [&[2, 1][..], &9u32.to_be_bytes(), &1u64.to_be_bytes()];
            frame.splice(FIRST + 19..FIRST + 21, absent.concat());
            (0, &[])
        }
        // Its last byte. The count of removed runs follows.
        "other character" => (-9, b"z"),
        // Its station has counted to one.
        "uncovered record" => (RECORDS as isize + 11, &[2]),
        "last counter" => (RUNS as isize + 12, &[0xff; 8]),
        // A checkpoint without edits. Three counts, all of them 0, follow its revision.
        "last revision" => (-(4 + 3 * 4 + 8), &[0xff; 8]),
        // A checkpoint of one insertion of "saved". Its last byte comes before the
        // snapshot: the count of runs, that run, and the count of removed runs.
        "other decision" => (-(4 + 4 + (26 + 5) + 4 + 1), b"z"),
        _ => panic!("unknown flaw: {flaw}"),
    };
    let offset = if offset < 0 {
        end.strict_add_signed(offset)
    } else {
        offset as usize
    };
    frame[offset..offset + bytes.len()].copy_from_slice(bytes);
    let end = frame.len();
    let seal = crc32(&frame[..end - 4]);
    frame[end - 4..].copy_from_slice(&seal.to_be_bytes());
    frame
}
