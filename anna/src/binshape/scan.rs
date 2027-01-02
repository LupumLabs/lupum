//! Fix the tags before reasoning about sizes. On one path every field admits
//! every size between its extrema, and sums of such intervals have no holes.
//! A record numbers its paths in mixed radix, one digit per field.

use super::{BinShape, MAX_PATHS, Size, Word};
use crate::paths::{self, Pass, Scan};
use crate::prefix::{Prefix, Read, Stop};
use crate::wire::{Expansion, Follow};

mod framing;

impl BinShape {
    /// Find a coupled length at this offset, surrounded only by fixed-size
    /// fields. Return its encoding, header width from there, and trailer size.
    pub(crate) fn framing(&self, offset: usize) -> Option<(Word, usize, usize)> {
        framing::locate(
            self.kind,
            self.size,
            offset,
            |field| field.size,
            Self::framing,
        )
    }

    pub(crate) const fn first_bytes(&self) -> [bool; 256] {
        let mut set = [false; 256];
        match self.kind.mark_head(self.size, &mut set) {
            Follow::Done => {}
            Follow::Lengths(word, payload) => payload.mark_lengths(word, &mut set),
            Follow::Record(fields) => {
                let mut i = 0;
                while i < fields.len() {
                    // A prefix-free field that admits empty has no other value.
                    if fields[i].size.max != 0 {
                        return fields[i].first_bytes();
                    }
                    i += 1;
                }
            }
        }
        set
    }

    // Fold shared fields just once, even for the largest const certificate.
    const fn mark_lengths(&self, word: Word, set: &mut [bool; 256]) {
        let mut sizes = [Size::fixed(0); MAX_PATHS as usize];
        self.extend_sizes(&mut sizes, 0, 1);
        let (paths, _) = sizes.split_at(self.limits.paths as usize);
        word.mark_lengths(set, paths);
    }

    /// Extend the `count` partial sizes at `start` with every path of this
    /// shape. The enclosing shape bounds the product by MAX_PATHS.
    const fn extend_sizes(&self, sizes: &mut [Size], start: usize, count: usize) {
        let end = paths::end(start, count, self.limits.paths);
        let common = match self.kind.expansion(self.size, count) {
            Expansion::Shared(size) => size,
            Expansion::Record(fields, mut product) => {
                let mut i = 0;
                while i < fields.len() {
                    let field = &fields[i];
                    if let Some(stride) = product.include(field.limits.paths, field.size) {
                        field.extend_sizes(sizes, start, stride);
                    }
                    i += 1;
                }
                product.common
            }
            Expansion::Tagged(cases, tag) => {
                // Fill from the back so every case sees the original inputs.
                let mut at = end;
                let mut i = cases.len();
                while i > 0 {
                    i -= 1;
                    let value = &cases[i].1;
                    at = paths::seed_case(sizes, start, at, count, value.limits.paths);
                    value.extend_sizes(sizes, at, count);
                }
                tag
            }
            Expansion::Frame(payload, header) => {
                payload.extend_sizes(sizes, start, count);
                header
            }
        };
        paths::add_common(sizes, start, end, common);
    }

    pub(crate) fn recognize(&self, bytes: &[u8]) -> Prefix {
        self.within(bytes, self.longest())
    }

    pub(crate) fn within(&self, bytes: &[u8], ceiling: usize) -> Prefix {
        paths::within(self, bytes, ceiling)
    }
}

impl Scan for BinShape {
    fn path_count(&self) -> u32 {
        self.limits.paths
    }

    fn size_on(&self, path: u32) -> Result<Size, Stop> {
        self.kind.size_on(self.size, self.limits.paths, path)
    }

    fn scan(&self, pass: Pass, path: u32, budget: Size, bytes: &[u8]) -> Read {
        self.kind
            .scan(self.size, self.limits.paths, pass, path, budget, bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binshape::Content;
    use crate::wire::Kind;
    use alloc::vec::Vec;
    use proptest::prelude::*;

    const FIELD: BinShape = BinShape::slice(Word::U8, Content::Alphabet(b"ab"), 0, 1);
    const RECORD: BinShape = BinShape::record(&[
        FIELD,
        BinShape::literal(b":"),
        BinShape::tagged(&[
            (1, BinShape::literal(b"")),
            (
                2,
                BinShape::tagged(&[(3, FIELD), (4, BinShape::literal(b"long"))]),
            ),
        ]),
        BinShape::flags(Word::U8, 1),
        BinShape::tagged(&[(5, BinShape::literal(b"!")), (6, BinShape::literal(b"end"))]),
    ]);
    const FRAME: BinShape = BinShape::complemented(Word::U8, &RECORD);

    #[test]
    fn branch_returns_the_declared_child_and_local_offset() {
        let cases = [(90, RECORD), (1, FIELD), (80, FRAME)];
        for (path, case, child) in [(0, 0, 0), (5, 0, 5), (6, 1, 0), (7, 2, 0), (12, 2, 5)] {
            let (tag, value, offset) = paths::branch(&cases, path).unwrap();
            assert_eq!((tag, offset), (cases[case].0, child));
            assert!(core::ptr::eq(value, &cases[case].1));
        }
        for path in [13, u32::MAX] {
            assert!(matches!(paths::branch(&cases, path), Err(Stop::Foreign)));
        }
    }

    #[test]
    fn size_on_combines_each_field_at_its_own_radix() {
        let Kind::Record(fields) = RECORD.kind else {
            unreachable!()
        };
        // Three choices in the first tagged field, two in the last.
        for (path, min, max) in [
            (0, 6, 7),
            (1, 8, 10),
            (2, 11, 12),
            (3, 8, 9),
            (4, 10, 12),
            (5, 13, 14),
        ] {
            let size = paths::record_size(fields, path).unwrap();
            assert_eq!((size.min, size.max), (min, max), "path {path}");
        }
        let empty = paths::record_size::<BinShape>(&[], 0).unwrap();
        assert_eq!((empty.min, empty.max), (0, 0));
    }

    const fn expanded() -> [Size; 22] {
        let mut sizes = [Size::fixed(99); 22];
        sizes[2] = Size::fixed(0);
        sizes[3] = Size { min: 1, max: 7 };
        sizes[4] = Size::fixed(8);
        FRAME.extend_sizes(&mut sizes, 2, 3);
        sizes
    }

    #[test]
    fn every_const_slot_agrees_with_the_runtime_path_and_input_interval() {
        const SIZES: [Size; 22] = expanded();
        for (i, slot) in SIZES.into_iter().enumerate() {
            let expected = if (2..20).contains(&i) {
                let path = (i - 2) / 3;
                let base = [Size::fixed(0), Size { min: 1, max: 7 }, Size::fixed(8)][(i - 2) % 3];
                base.plus(FRAME.size_on(path as u32).unwrap())
            } else {
                Size::fixed(99)
            };
            assert_eq!(
                (slot.min, slot.max),
                (expected.min, expected.max),
                "slot {i}"
            );
        }
    }

    #[test]
    fn all_256_slots_have_distinct_low_bytes_at_the_slice_limit() {
        // Each 257-byte step leaves a gap and changes the low byte.
        static CASES: [(u8, BinShape); 256] = {
            let mut cases = [(0, BinShape::bytes(0)); 256];
            let mut i = 0;
            while i < cases.len() {
                cases[i] = (255 - i as u8, BinShape::bytes(257 * i));
                i += 1;
            }
            cases
        };
        const PEAK: usize = isize::MAX as usize - 16;
        static BODY: BinShape = BinShape::record(&[
            BinShape::bytes(PEAK - 1 - 257 * 255),
            BinShape::tagged(&CASES),
        ]);
        const SLOTS: [Size; 256] = {
            let mut slots = [Size::fixed(0); 256];
            BODY.extend_sizes(&mut slots, 0, 1);
            slots
        };
        const FIRST: [bool; 256] = BinShape::complemented(Word::Le64, &BODY).first_bytes();

        for (path, slot) in SLOTS.into_iter().enumerate() {
            let size = BODY.size_on(path as u32).unwrap();
            let length = PEAK - (255 - path) * 257;
            assert_eq!((size.min, size.max), (length, length), "path {path}");
            assert_eq!((slot.min, slot.max), (size.min, size.max), "slot {path}");
            assert!(FIRST[length % 256], "missing path {path}");
        }
    }

    fn language() -> Vec<Vec<u8>> {
        let mut words = Vec::new();
        for field in [&b"\0"[..], b"\x01a", b"\x01b"] {
            for tag in [
                &b"\x01"[..],
                b"\x02\x03\0",
                b"\x02\x03\x01a",
                b"\x02\x03\x01b",
                b"\x02\x04long",
            ] {
                for flag in [0, 1] {
                    for last in [&b"\x05!"[..], b"\x06end"] {
                        let body = [field, b":", tag, &[flag], last].concat();
                        let n = body.len() as u8;
                        words.push([&[n, !n][..], &body].concat());
                    }
                }
            }
        }
        words
    }

    fn expected(words: &[Vec<u8>], input: &[u8], ceiling: usize) -> Prefix {
        for word in words {
            if word.len() <= ceiling && word.starts_with(input) {
                return if word.len() == input.len() {
                    Prefix::Whole
                } else {
                    Prefix::Cut
                };
            }
        }
        Prefix::Foreign
    }

    #[test]
    fn every_cut_and_ceiling_agree_with_the_writer_including_trailing_junk() {
        let words = language();
        for word in &words {
            let input = [&word[..], &[0xff]].concat();
            for end in 0..=input.len() {
                for ceiling in 0..=FRAME.longest() + 1 {
                    let bytes = &input[..end];
                    assert_eq!(
                        FRAME.within(bytes, ceiling),
                        expected(&words, bytes, ceiling)
                    );
                }
            }
        }
    }

    #[test]
    fn empty_fields_between_frames_consume_neither_budget_nor_input() {
        const PAIR: BinShape = BinShape::record(&[
            BinShape::literal(b""),
            FRAME,
            BinShape::record(&[]),
            FRAME,
            BinShape::bytes(0),
        ]);
        let words = language();
        for (first, second) in words.iter().zip(words.iter().rev()) {
            let pair = [first.as_slice(), second].concat();
            for end in 0..=pair.len() {
                // The first byte of each frame fixes its exact width.
                let needed = if end == 0 {
                    2 * FRAME.shortest()
                } else if end <= first.len() {
                    first.len() + FRAME.shortest()
                } else {
                    pair.len()
                };
                let expected = if end == pair.len() {
                    Prefix::Whole
                } else {
                    Prefix::Cut
                };
                assert_eq!(PAIR.within(&pair[..end], needed), expected);
                assert_eq!(PAIR.within(&pair[..end], needed - 1), Prefix::Foreign);
            }
        }
    }

    proptest! {
        #[test]
        fn expansion_keeps_the_input_stride_across_deferred_fields(
            start in 0usize..=6, bases in prop::collection::vec((any::<u8>(), any::<u8>()), 1..=8),
        ) {
            let count = bases.len();
            let mut cells = [Size::fixed(777); 56];
            let base = |(lo, extra): (u8, u8)| Size {
                min: usize::from(lo),
                max: usize::from(lo) + usize::from(extra),
            };
            for (cell, &pair) in cells[start..].iter_mut().zip(&bases) {
                *cell = base(pair);
            }
            FRAME.extend_sizes(&mut cells, start, count);
            for (i, cell) in cells.iter().enumerate() {
                let expected = if (start..start + count * 6).contains(&i) {
                    let path = (i - start) / count;
                    let input = (i - start) % count;
                    base(bases[input]).plus(FRAME.size_on(path as u32).unwrap())
                } else {
                    Size::fixed(777)
                };
                prop_assert_eq!((cell.min, cell.max), (expected.min, expected.max));
            }
        }

        #[test]
        fn corrupt_skipped_fields_cannot_be_rescued_by_a_later_tag(
            mut bytes in prop::sample::select(language()), i: prop::sample::Index,
            byte: u8, cut in 0usize..=16, cap in 0usize..=16,
        ) {
            let pos = i.index(bytes.len());
            bytes[pos] = byte;
            bytes.truncate(cut);
            prop_assert_eq!(FRAME.within(&bytes, cap), expected(&language(), &bytes, cap));
        }
    }
}
