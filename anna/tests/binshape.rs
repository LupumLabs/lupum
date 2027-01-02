//! Binary formats against independent writers and finite languages.

use std::collections::BTreeSet;
use std::panic::{UnwindSafe, catch_unwind};

use anna::binlog::{End, Endian, Layout, LengthWidth, Reader};
use anna::binshape::{BinShape as S, Content, Word::*};
use proptest::prelude::*;

/// Check all 256 outgoing edges at every viable strict prefix against an
/// independently enumerated language, including the first impossible byte.
fn oracle(shape: S, words: BTreeSet<Vec<u8>>) {
    let mut cuts = BTreeSet::new();
    for word in &words {
        assert!(
            shape.is_whole(word) && !shape.is_cut_short(word),
            "{word:?}"
        );
        for end in 0..word.len() {
            cuts.insert(&word[..end]);
        }
    }
    assert_eq!(words.iter().map(Vec::len).min(), Some(shape.shortest()));
    assert_eq!(words.iter().map(Vec::len).max(), Some(shape.longest()));
    for &cut in &cuts {
        assert!(shape.is_cut_short(cut) && !shape.is_whole(cut), "{cut:?}");
        for byte in 0..=255 {
            let p = [cut, &[byte]].concat();
            assert_eq!(shape.is_whole(&p), words.contains(&p), "{p:?}");
            assert_eq!(shape.is_cut_short(&p), cuts.contains(&*p), "{p:?}");
        }
    }
}

#[test]
fn every_prefix_in_a_small_universe_has_exactly_the_claimed_completions() {
    const FORMAT: S = S::frame(
        U8,
        &S::record(&[
            S::flags(U8, 1),
            S::tagged(&[
                (1, S::bytes(0)),
                (2, S::slice(U8, Content::Alphabet(&[0, 1]), 0, 1)),
            ]),
        ]),
    );
    // Every legal byte belongs to 0..=4. Include a foreign byte, every
    // continuation of a dead prefix, and a byte beyond the longest word.
    fn visit(p: &mut Vec<u8>) -> bool {
        let whole = FORMAT.is_whole(p);
        let mut longer = false;
        if p.len() <= FORMAT.longest() {
            for next in 0..=5 {
                p.push(next);
                longer |= visit(p);
                p.pop();
            }
        }
        assert_eq!(FORMAT.is_cut_short(p), longer, "{p:?}");
        assert!(!(whole && longer));
        whole || longer
    }
    assert!(visit(&mut Vec::new()));
}

#[test]
fn exhaustive_tagged_frames_include_length_holes_and_every_ascii_byte() {
    const BODY: S = S::record(&[
        S::flags(Be16, 0x0101),
        S::tagged(&[
            (2, S::literal(b"!")),
            (3, S::slice(Le16, Content::Ascii, 1, 1)),
        ]),
    ]);
    const FORMAT: S = S::record(&[
        S::literal(b"M"),
        S::complemented(Be16, &BODY),
        S::literal(b"."),
    ]);
    let mut words = BTreeSet::new();
    for flags in [0u16, 1, 256, 257] {
        let frame = |rest: &[u8]| {
            let n = (2 + rest.len()) as u16;
            [
                &b"M"[..],
                &n.to_be_bytes(),
                &(!n).to_be_bytes(),
                &flags.to_be_bytes(),
                rest,
                b".",
            ]
            .concat()
        };
        words.insert(frame(b"\x02!"));
        for byte in 0..=127 {
            words.insert(frame(&[3, 1, 0, byte]));
        }
    }
    oracle(FORMAT, words);
    assert!(!FORMAT.is_cut_short(b"M\0\x05"));
}

#[test]
fn a_counted_payload_stops_at_its_declared_length_across_ascii_blocks() {
    const ASCII: S = S::record(&[S::slice(Le16, Content::Ascii, 0, 385), S::literal(b"\xff")]);
    const SET: S = S::record(&[
        S::slice(Le16, Content::Alphabet(b"ax\x80"), 0, 385),
        S::literal(b"\xff"),
    ]);
    for n in [0u16, 1, 127, 128, 129, 255, 256, 257, 385] {
        let mut value = n.to_le_bytes().to_vec();
        value.resize(usize::from(n) + 2, b'a');
        assert!(ASCII.is_cut_short(&value) && SET.is_cut_short(&value));
        value.push(0xff);
        assert!(ASCII.is_whole(&value) && SET.is_whole(&value));
        for i in 2..value.len() - 1 {
            value[i] = 0x80;
            assert!(!ASCII.is_cut_short(&value[..=i]) && !ASCII.is_whole(&value));
            assert!(SET.is_cut_short(&value[..=i]) && SET.is_whole(&value));
            value[i] = b'b';
            assert!(ASCII.is_whole(&value));
            assert!(!SET.is_cut_short(&value[..=i]) && !SET.is_whole(&value));
            value[i] = b'a';
        }
    }
}

#[test]
fn exhaustive_utf8_through_two_bytes_and_incomplete_scalars_at_the_limit() {
    let shape = S::slice(U8, Content::Utf8, 0, 2);
    let words = (0..=0x7ff)
        .map(|n| {
            let text = char::from_u32(n).unwrap().to_string();
            [&[text.len() as u8][..], text.as_bytes()].concat()
        })
        .chain((0..=127).flat_map(|a| (0..=127).map(move |b| vec![2, a, b])))
        .chain([vec![0]])
        .collect();
    oracle(shape, words);
    let longer = S::slice(U8, Content::Utf8, 1, 4);
    for bad in [
        &b"\x02\xe0"[..],
        b"\x03\xed\xa0",
        b"\x04a\xf0",
        b"\x04\xf4\x90",
        b"\x04\xc0",
    ] {
        assert!(!longer.is_cut_short(bad) && !longer.is_whole(bad));
    }
    assert!(longer.is_cut_short(b"\x04\xf0\x90"));
}

#[test]
fn both_directions_of_the_budget_survive_nested_frames_and_independent_tags() {
    const TAG: S = S::tagged(&[(0, S::bytes(0)), (1, S::literal(b"xx"))]);
    const PART: S = S::slice(U8, Content::Alphabet(b"ab"), 0, 1);
    const FORMAT: S = S::frame(Le16, &S::record(&[TAG, S::frame(U8, &PART), PART, TAG]));
    let tags = [&b"\0"[..], b"\x01xx"];
    let slices = [&b"\0"[..], b"\x01a", b"\x01b"];
    let mut words = BTreeSet::new();
    for a in tags {
        for b in slices {
            for c in slices {
                for d in tags {
                    let body = [a, &[b.len() as u8], b, c, d].concat();
                    words.insert([&(body.len() as u16).to_le_bytes()[..], &body].concat());
                }
            }
        }
    }
    oracle(FORMAT, words);
}

#[test]
fn unequal_case_blocks_cross_independent_radices_inside_a_frame() {
    const FIRST: S = S::tagged(&[
        (1, S::literal(b"-")),
        (2, S::tagged(&[(3, S::bytes(0)), (4, S::literal(b"wide"))])),
    ]);
    const LAST: S = S::tagged(&[(5, S::bytes(0)), (6, S::literal(b"ending"))]);
    const FORMAT: S = S::complemented(Le16, &S::record(&[FIRST, S::literal(b":"), LAST]));
    let mut words = BTreeSet::new();
    for first in [&b"\x01-"[..], b"\x02\x03", b"\x02\x04wide"] {
        for last in [&b"\x05"[..], b"\x06ending"] {
            let body = [first, b":", last].concat();
            let len = body.len() as u16;
            words.insert([&len.to_le_bytes()[..], &(!len).to_le_bytes(), &body].concat());
        }
    }
    oracle(FORMAT, words);
}

#[test]
fn little_endian_low_bytes_do_not_fill_the_gaps_between_residues() {
    let range = S::uint(Le16, 250, 260);
    assert!(range.is_cut_short(&[255]) && range.is_cut_short(&[4]));
    assert!(!range.is_cut_short(&[5]));
    let body = S::slice(Le16, Content::Bytes, 250, 260);
    assert!(!body.is_cut_short(&[249]) && body.is_cut_short(&[0]));
    const FRAME: S = S::frame(Be32, &S::slice(Le16, Content::Bytes, 0, 1024));
    assert!(!FRAME.is_cut_short(&[0, 0, 1, 2, 1]));
    assert!(FRAME.is_cut_short(&[0, 0, 1, 2, 0]));
    let large = S::uint(Le64, u64::MAX - 1, u64::MAX);
    assert!(!large.is_cut_short(&[0]) && large.is_cut_short(&[254]));
    assert!(!S::flags(Le64, 1 << 56).is_cut_short(&[1]));
    assert!(S::flags(Be64, 1 << 56).is_cut_short(&[1]));
}

#[test]
fn empty_values_limits_and_invalid_schemas() {
    fn refused(f: impl FnOnce() -> S + UnwindSafe) {
        assert!(catch_unwind(f).is_err());
    }
    const EMPTY: S = S::record(&[]);
    const BIT: S = S::tagged(&[(0, S::bytes(0)), (1, S::bytes(0))]);
    assert!(EMPTY.is_whole(b"") && !EMPTY.is_cut_short(b""));
    assert!(!EMPTY.is_whole(b"x") && !EMPTY.is_cut_short(b"x"));
    assert!(S::record(&[BIT; 8]).is_whole(&[1; 8]));
    refused(|| S::record(&[BIT; 9]));
    refused(|| S::record(&[EMPTY; 1024]));
    refused(|| S::tagged(&[]));
    refused(|| S::tagged(&[(0, EMPTY), (0, BIT)]));
    refused(|| S::uint(U8, 1, 0));
    refused(|| S::uint(Le16, 1, 65536));
    refused(|| S::flags(U8, 256));
    refused(|| S::slice(U8, Content::Ascii, 0, 256));
    refused(|| S::slice(U8, Content::Alphabet(b""), 0, 1));
    refused(|| S::slice(Be64, Content::Bytes, 0, usize::MAX));
    refused(|| S::frame(U8, &const { S::bytes(256) }));
    refused(|| S::record(&[const { S::bytes(isize::MAX as usize) }, BIT]));
    let mut wrapped = BIT;
    for _ in 0..31 {
        wrapped = S::record(Box::leak(Box::new([wrapped])));
    }
    assert!(wrapped.is_whole(&[1]));
    refused(|| S::record(Box::leak(Box::new([wrapped]))));
    let mut frame = EMPTY;
    for _ in 0..16 {
        frame = S::frame(U8, Box::leak(Box::new(frame)));
    }
    assert!(frame.is_whole(&(0..16).rev().collect::<Vec<_>>()));
    refused(|| S::frame(U8, Box::leak(Box::new(frame))));
}

#[test]
fn a_frame_must_fit_both_its_length_word_and_the_target_slice() {
    const MAX: usize = isize::MAX as usize;
    const LAST: S = S::frame(Be64, &S::bytes(MAX - 8));
    const PAIR: S = S::complemented(Le64, &S::bytes(MAX - 16));
    const EDGE: S = S::complemented(U8, &S::slice(U8, Content::Bytes, 0, 254));
    assert_eq!((LAST.shortest(), LAST.longest()), (MAX, MAX));
    assert_eq!((PAIR.shortest(), PAIR.longest()), (MAX, MAX));
    assert_eq!((EDGE.shortest(), EDGE.longest()), (3, 257));
    assert!(catch_unwind(|| S::frame(Be64, &const { S::bytes(MAX - 7) })).is_err());
    assert!(catch_unwind(|| S::complemented(Le64, &const { S::bytes(MAX - 15) })).is_err());
    const LARGE: S = S::slice(U8, Content::Bytes, 0, 255);
    assert!(catch_unwind(|| S::complemented(U8, &LARGE)).is_err());
}

#[test]
fn a_shared_subtree_is_charged_on_each_use() {
    const EMPTY: S = S::bytes(0);
    const BLOCK: S = S::record(&[EMPTY; 510]);
    const EXACT: S = S::record(&[BLOCK, BLOCK, EMPTY]);
    const CHOICE: S = S::tagged(&[(3, BLOCK), (4, BLOCK), (5, EMPTY)]);
    const FRAME: S = S::frame(U8, &S::record(&[BLOCK, BLOCK]));
    assert!(EXACT.is_whole(b""));
    assert!(CHOICE.is_whole(&[4]));
    assert!(FRAME.is_whole(&[0]));
    assert!(catch_unwind(|| S::frame(U8, &EXACT)).is_err());
    assert!(catch_unwind(|| S::record(&[EXACT])).is_err());
    assert!(catch_unwind(|| S::tagged(&[(9, EXACT)])).is_err());
}

#[test]
fn both_sums_and_products_admit_exactly_256_paths() {
    const BIT: S = S::tagged(&[(0, S::bytes(0)), (1, S::bytes(0))]);
    const HALF: S = S::record(&[BIT; 7]);
    const PRODUCT: S = S::record(&[HALF, BIT]);
    const SUM: S = S::tagged(&[(0, HALF), (1, HALF)]);
    const LAST: [u8; 8] = [1; 8];
    for shape in [PRODUCT, SUM] {
        assert!(shape.is_whole(&LAST));
        assert!(shape.is_cut_short(&LAST[..7]));
        assert!(!shape.is_cut_short(&[1, 1, 1, 1, 1, 1, 1, 2]));
    }
    assert!(catch_unwind(|| S::record(&[PRODUCT, BIT])).is_err());
    assert!(catch_unwind(|| S::tagged(&[(0, SUM), (1, const { S::bytes(0) })])).is_err());
}

#[test]
fn record_extrema_and_path_products_ignore_empty_fields() {
    const EMPTY: S = S::record(&[]);
    const LEFT: S = S::tagged(&[(3, S::literal(b"abc")), (4, EMPTY)]);
    const RIGHT: S = S::tagged(&[(8, EMPTY), (9, S::literal(b"b")), (10, S::literal(b"cd"))]);
    const ROW: S = S::record(&[EMPTY, LEFT, EMPTY, RIGHT, EMPTY]);
    const { assert!(ROW.shortest() == 2 && ROW.longest() == 7) };
    let words = [
        b"\x03abc\x08".as_slice(),
        b"\x03abc\x09b",
        b"\x03abc\x0acd",
        b"\x04\x08",
        b"\x04\x09b",
        b"\x04\x0acd",
    ];
    oracle(ROW, words.into_iter().map(<[u8]>::to_vec).collect());
}

#[test]
fn a_variable_record_must_fit_at_its_longest() {
    const MAX: usize = isize::MAX as usize;
    const TAIL: S = S::slice(U8, Content::Bytes, 0, 2);
    const LAST: S = S::record(&[S::bytes(MAX - 3), TAIL]);
    const { assert!(LAST.shortest() == MAX - 2 && LAST.longest() == MAX) };
    assert!(catch_unwind(|| S::record(&[const { S::bytes(MAX - 2) }, TAIL])).is_err());
    assert!(catch_unwind(|| S::record(&[TAIL, const { S::bytes(MAX - 2) }])).is_err());
}

#[test]
fn a_shallow_sibling_cannot_hide_the_deepest_branch() {
    fn with_sibling(deep: S) -> [S; 2] {
        let empty = S::bytes(0);
        [
            S::record(Box::leak(Box::new([deep, empty]))),
            S::tagged(Box::leak(Box::new([(0, deep), (1, empty)]))),
        ]
    }

    let mut frames = S::bytes(0);
    for _ in 0..16 {
        frames = S::frame(U8, Box::leak(Box::new(frames)));
    }
    let [record, tagged] = with_sibling(frames);
    assert_eq!((record.longest(), tagged.longest()), (16, 17));
    for parent in [record, tagged] {
        assert!(catch_unwind(|| S::frame(U8, Box::leak(Box::new(parent)))).is_err());
    }

    let mut records = S::bytes(0);
    for _ in 0..31 {
        records = S::record(Box::leak(Box::new([records])));
    }
    for parent in with_sibling(records) {
        assert!(catch_unwind(|| S::record(Box::leak(Box::new([parent])))).is_err());
    }
}

#[test]
fn tags_charge_one_byte_outside_the_payload_extrema() {
    const SMALL: S = S::literal(b"ab");
    const WIDE: S = S::slice(U8, Content::Bytes, 2, 7);
    const OTHER: S = S::literal(b"abcd");
    const FIRST: S = S::tagged(&[(255, SMALL), (0, WIDE), (1, OTHER)]);
    const LAST: S = S::tagged(&[(1, OTHER), (0, WIDE), (255, SMALL)]);
    const ONLY: S = S::tagged(&[(0, WIDE)]);
    const { assert!(ONLY.shortest() == 4 && ONLY.longest() == 9) };
    for row in [FIRST, LAST] {
        assert_eq!((row.shortest(), row.longest()), (3, 9));
        assert!(row.is_whole(b"\xffab"));
        assert!(row.is_whole(b"\x00\x07abcdefg"));
        assert!(row.is_cut_short(b"\x01abc"));
        assert!(!row.is_cut_short(b"\x00\x08"));
        assert!(!row.is_cut_short(b"\xfe"));
    }
}

#[test]
fn every_tag_byte_is_usable_once() {
    const fn choices() -> [(u8, S); 256] {
        let mut cases = [(0, S::literal(b"x")); 256];
        let mut i = 0;
        while i < cases.len() {
            cases[i].0 = i as u8;
            i += 1;
        }
        cases
    }

    const ALL: S = S::tagged(&choices());
    for tag in 0..=255 {
        assert!(ALL.is_cut_short(&[tag]));
        assert!(ALL.is_whole(&[tag, b'x']));
        assert!(!ALL.is_whole(&[tag, b'y']));
    }
    let mut repeated = choices();
    repeated[0].0 = 255;
    assert!(catch_unwind(|| S::tagged(Box::leak(Box::new(repeated)))).is_err());
}

#[test]
fn a_tagged_leaf_needs_one_more_byte_than_its_payload() {
    const MAX: usize = isize::MAX as usize;
    const LAST: S = S::tagged(&[(255, S::bytes(MAX - 1))]);
    const TOO_BIG: [(u8, S); 1] = [(255, S::bytes(MAX))];
    const { assert!(LAST.shortest() == MAX && LAST.longest() == MAX) };
    assert!(LAST.is_cut_short(&[255]));
    assert!(catch_unwind(|| S::tagged(&TOO_BIG)).is_err());
}

#[test]
fn leaves_admit_exactly_the_word_and_alphabet_boundaries() {
    const ALL: S = S::uint(Le64, 0, u64::MAX);
    const FLAGS: S = S::flags(Be64, u64::MAX);
    const REPEATED: S = S::slice(U8, Content::Alphabet(&[255; 256]), 1, 255);
    for leaf in [ALL, FLAGS] {
        assert!(leaf.is_whole(&[255; 8]));
        assert!(leaf.is_cut_short(&[255; 7]));
    }
    assert!(REPEATED.is_whole(&[1, 255]));
    assert!(!REPEATED.is_cut_short(&[2, 254]));
    assert!(catch_unwind(|| S::slice(U8, Content::Alphabet(&[0; 257]), 0, 0)).is_err());
    assert!(catch_unwind(|| S::slice(U8, Content::Alphabet(b""), 0, 0)).is_err());
    assert!(catch_unwind(|| S::flags(Le32, 1 << 32)).is_err());
    assert!(catch_unwind(|| S::uint(Be32, 0, 1 << 32)).is_err());
}

#[test]
fn opaque_bytes_stop_at_the_target_slice_limit() {
    const MAX: usize = isize::MAX as usize;
    const LAST: S = S::bytes(MAX);
    const { assert!(LAST.shortest() == MAX && LAST.longest() == MAX) };
    assert!(LAST.is_cut_short(b"x"));
    assert!(catch_unwind(|| S::bytes(MAX + 1)).is_err());
}

const MIXED_FRAME: S = {
    const PART: S = S::tagged(&[(0, S::bytes(0)), (1, S::literal(b"v"))]);
    const BODY: S = S::record(&[
        S::record(&[PART; 8]),
        S::flags(U8, 1),
        S::uint(U8, 250, 251),
        S::slice(U8, Content::Alphabet(b"ab"), 0, 2),
    ]);
    S::complemented(U8, &BODY)
};

#[test]
fn first_bytes_cover_the_payload_lengths_across_all_256_paths() {
    use anna::discriminate::{Format::Binary, separate_at_first_byte};

    const {
        let frame = Binary(&MIXED_FRAME);
        assert!(MIXED_FRAME.shortest() == 13 && MIXED_FRAME.longest() == 23);
        assert!(separate_at_first_byte(frame, Binary(&S::uint(U8, 0, 10))));
        assert!(!separate_at_first_byte(frame, Binary(&S::uint(U8, 21, 21))));
        assert!(separate_at_first_byte(frame, Binary(&S::uint(U8, 22, 255))));
    };
    for byte in 0..=u8::MAX {
        let possible = (11..=21).contains(&byte);
        assert_eq!(Binary(&MIXED_FRAME).starts_with(byte), possible);
        assert_eq!(MIXED_FRAME.is_cut_short(&[byte]), possible);
    }
}

#[test]
fn every_cut_of_all_256_paths_agrees_with_a_mixed_frame_writer() {
    let mut lengths = BTreeSet::new();
    for path in 0..=u8::MAX {
        let mut body = Vec::new();
        for bit in 0..8 {
            let tag = (path >> bit) & 1;
            body.push(tag);
            if tag == 1 {
                body.push(b'v');
            }
        }
        let flags = body.len();
        body.extend([path & 1, 250 + (path & 1)]);
        for count in 0..=2u8 {
            let suffix = &b"ab"[..usize::from(count)];
            let len = u8::try_from(body.len() + 1 + suffix.len()).unwrap();
            lengths.insert(len);
            let mut wire = vec![len, !len];
            wire.extend_from_slice(&body);
            wire.push(count);
            wire.extend_from_slice(suffix);
            for end in 0..wire.len() {
                let cut = &wire[..end];
                assert!(MIXED_FRAME.is_cut_short(cut), "{path}/{count} at {end}");
                assert!(!MIXED_FRAME.is_whole(cut), "{path}/{count} at {end}");
            }
            assert!(MIXED_FRAME.is_whole(&wire));
            assert!(!MIXED_FRAME.is_cut_short(&wire));
            wire[2 + flags] = 2;
            assert!(!MIXED_FRAME.is_whole(&wire));
            assert!(!MIXED_FRAME.is_cut_short(&wire[..3 + flags]));
        }
    }
    assert_eq!(lengths, (11..=21).collect());
}

const EVENT: S = S::record(&[
    S::literal(b"ev"),
    S::complemented(
        Be32,
        &S::record(&[
            S::flags(Le16, 0x0103),
            S::slice(Le16, Content::Bytes, 0, 16),
            S::tagged(&[
                (1, S::slice(U8, Content::Utf8, 0, 32)),
                (2, S::uint(Be64, 1, 12345)),
            ]),
        ]),
    ),
    S::bytes(4),
]);
const LAYOUT: Layout = Layout::custom(10, 2, LengthWidth::U32, Endian::Big, 4, 64);

fn event() -> impl Strategy<Value = Vec<u8>> {
    let variant = prop_oneof![
        ".{0,8}".prop_map(|s| [&[1, s.len() as u8][..], s.as_bytes()].concat()),
        (1..=12345u64).prop_map(|n| [&[2][..], &n.to_be_bytes()].concat()),
    ];
    (
        any::<u16>(),
        prop::collection::vec(any::<u8>(), 0..=16),
        variant,
        any::<[u8; 4]>(),
    )
        .prop_map(|(flags, raw, value, digest)| {
            let n = (4 + raw.len() + value.len()) as u32;
            [
                &b"ev"[..],
                &n.to_be_bytes(),
                &(!n).to_be_bytes(),
                &(flags & 0x0103).to_le_bytes(),
                &(raw.len() as u16).to_le_bytes(),
                &raw,
                &value,
                &digest,
            ]
            .concat()
        })
}

fn recover(bytes: &[u8], splits: &[usize]) -> (usize, End) {
    let mut reader = Reader::new(LAYOUT);
    let mut count = 0;
    let mut rest = bytes;
    for &len in splits.iter().chain([&usize::MAX]) {
        let (mut piece, next) = rest.split_at(len.min(rest.len()));
        while reader
            .next_frame(&mut piece, |f| EVENT.is_whole(f.bytes()))
            .unwrap()
            .is_some()
        {
            count += 1;
        }
        rest = next;
    }
    (count, reader.finish_shape(&EVENT).unwrap())
}

#[test]
fn the_reader_and_shape_must_allow_the_same_completion() {
    const FOUR: S = S::bytes(4);
    let layout = Layout::u32_le(8, 0);
    let mut reader = Reader::new(layout);
    assert_eq!(reader.next_frame(&mut &[4][..], |_| true), Ok(None));
    let bad = Ok(End::Corrupt {
        number: 1,
        start: 0,
        interior: false,
    });
    const LONG: S = S::frame(Le32, &S::slice(U8, Content::Ascii, 8, 10));
    assert_eq!(reader.finish_shape(&LONG), bad);
    const EXACT: S = S::frame(Le32, &S::bytes(260));
    assert!(EXACT.is_cut_short(&[4]));
    assert_eq!(reader.finish_shape(&EXACT), bad);
    assert_eq!(
        reader.finish_shape(&S::frame(Le32, &FOUR)),
        Ok(End::Torn { keep: 0 })
    );
    assert_eq!(reader.finish_shape(&S::frame(Be32, &FOUR)), bad);
    assert_eq!(reader.finish_shape(&S::frame(Le64, &FOUR)), bad);
    assert_eq!(reader.finish_shape(&S::bytes(8)), bad);
    assert_eq!(reader.finish_shape(&S::complemented(Le32, &FOUR)), bad);

    // Both shapes accept this byte and fit under the ceiling, but
    // neither puts the reader's length and trailer at the right offsets.
    const OFFSET: S = S::record(&[S::literal(&[4]), S::frame(Le32, &S::bytes(3))]);
    const TRAILER: S = S::record(&[S::frame(Le32, &FOUR), S::bytes(1)]);
    for other in [OFFSET, TRAILER] {
        assert!(other.is_cut_short(&[4]));
        assert_eq!(reader.finish_shape(&other), bad);
    }
}

#[test]
fn corrupt_tail_corpus_is_piece_invariant() {
    for bad in [
        &b"ex"[..],
        b"ev\0\0\0\x05",                             // payload too short
        b"ev\0\0\0\x06\xff\xff\xff\xf8",             // wrong complement
        b"ev\0\0\0\x06\xff\xff\xff\xf9\x04",         // unknown flag
        b"ev\0\0\0\x06\xff\xff\xff\xf9\0\0\x01",     // no room for a byte
        b"ev\0\0\0\x06\xff\xff\xff\xf9\0\0\0\0\x02", // wrong variant
    ] {
        for split in 0..=bad.len() {
            assert_eq!(
                recover(bad, &[split]),
                (
                    0,
                    End::Corrupt {
                        number: 1,
                        start: 0,
                        interior: false
                    }
                ),
                "{bad:?} at {split}"
            );
        }
    }
}

#[test]
fn a_forbidden_flag_rejects_at_its_first_visible_byte() {
    for i in 0..8 {
        for bit in 0..8 {
            let mut mask = [0xff; 8];
            mask[i] ^= 1 << bit;
            for (word, allowed) in [
                (Be64, u64::from_be_bytes(mask)),
                (Le64, u64::from_le_bytes(mask)),
            ] {
                let shape = S::flags(word, allowed);
                let bytes = [0xff; 8];
                assert!(shape.is_cut_short(&bytes[..i]));
                assert!(!shape.is_cut_short(&bytes[..=i]));
                assert!(!shape.is_whole(&bytes));
            }
        }
    }
}

proptest! {
    #[test]
    fn counted_extrema_include_the_length_word(
        a in 0usize..=260, b in 0usize..=260, extra in 0usize..=16,
    ) {
        let small = catch_unwind(|| S::slice(U8, Content::Utf8, a, b));
        prop_assert_eq!(small.is_ok(), a <= b && b <= 255);
        if let Ok(s) = small {
            prop_assert_eq!((s.shortest(), s.longest()), (a + 1, b + 1));
        }
        let max = isize::MAX as usize - extra;
        let large = catch_unwind(|| S::slice(Le64, Content::Ascii, a, max));
        prop_assert_eq!(large.is_ok(), extra >= 8);
        if let Ok(s) = large {
            prop_assert_eq!((s.shortest(), s.longest()), (a + 8, max + 8));
        }
    }

    #[test]
    fn a_complement_must_match_up_to_the_last_visible_byte(
        n in 1u64..=256,
        offset in 0usize..8,
        bit in 0u32..8,
    ) {
        for (word, encode) in [(Be64, u64::to_be_bytes as fn(u64) -> [u8; 8]), (Le64, u64::to_le_bytes)] {
            const BODY: S = S::slice(U8, Content::Bytes, 0, 255);
            let shape = S::complemented(word, &BODY);
            let mut header = [0; 16];
            header[..8].copy_from_slice(&encode(n));
            header[8..].copy_from_slice(&encode(!n));
            for cut in 0..=header.len() {
                prop_assert!(shape.is_cut_short(&header[..cut]));
                prop_assert!(!shape.is_whole(&header[..cut]));
            }
            let mut whole = header.to_vec();
            whole.push((n - 1) as u8);
            whole.resize(16 + n as usize, 0xff);
            prop_assert!(shape.is_whole(&whole));
            whole.push(0);
            prop_assert!(!shape.is_whole(&whole));
            header[8 + offset] ^= 1 << bit;
            prop_assert!(shape.is_cut_short(&header[..8 + offset]));
            prop_assert!(!shape.is_cut_short(&header[..=8 + offset]));
            prop_assert!(!shape.is_cut_short(&header));
        }
    }

    #[test]
    fn following_fields_do_not_change_the_first_word_or_flag_mask(
        value in 240u16..=280, bits: u16, tail: [u8; 12],
    ) {
        const RECORD: S = S::record(&[
            S::uint(Le16, 250, 270),
            S::flags(Be16, 0x5af0),
            S::slice(Le16, Content::Bytes, 12, 12),
        ]);
        let mut bytes = value.to_le_bytes().to_vec();
        bytes.extend_from_slice(&bits.to_be_bytes());
        bytes.extend_from_slice(&12u16.to_le_bytes());
        bytes.extend_from_slice(&tail);
        let fits = (250..=270).contains(&value) && bits & !0x5af0 == 0;
        prop_assert_eq!(RECORD.is_whole(&bytes), fits);
        prop_assert_eq!(RECORD.is_cut_short(&bytes[..bytes.len() - 1]), fits);

        bytes[2..4].copy_from_slice(&(bits & 0x5af0).to_be_bytes());
        let in_range = (250..=270).contains(&value);
        prop_assert_eq!(RECORD.is_whole(&bytes), in_range);
        prop_assert_eq!(RECORD.is_cut_short(&bytes[..bytes.len() - 1]), in_range);

        bytes[..2].copy_from_slice(&256u16.to_le_bytes());
        prop_assert!(RECORD.is_whole(&bytes));
        prop_assert!(RECORD.is_cut_short(&bytes[..bytes.len() - 1]));
    }

    #[test]
    fn flags_require_exactly_the_visible_bits(mask: [u8; 8], bytes: [u8; 8]) {
        let mut good = bytes;
        for i in 0..8 {
            good[i] &= mask[i];
        }
        for (word, allowed) in [(Be64, u64::from_be_bytes(mask)), (Le64, u64::from_le_bytes(mask))] {
            let shape = S::flags(word, allowed);
            for n in 0..=8 {
                let fits = (0..n).all(|i| bytes[i] & !mask[i] == 0);
                prop_assert_eq!(shape.is_cut_short(&bytes[..n]), fits && n < 8);
                prop_assert_eq!(shape.is_whole(&bytes[..n]), fits && n == 8);

                prop_assert_eq!(shape.is_cut_short(&good[..n]), n < 8);
                prop_assert_eq!(shape.is_whole(&good[..n]), n == 8);
            }
        }
    }

    #[test]
    fn every_cut_and_arbitrary_pieces(first in event(), second in event(),
        splits in prop::collection::vec(0..17usize, 0..32), index: prop::sample::Index) {
        prop_assert!(EVENT.is_whole(&second) && !EVENT.is_cut_short(&second));
        for n in 0..second.len() {
            prop_assert!(EVENT.is_cut_short(&second[..n]) && !EVENT.is_whole(&second[..n]));
        }
        let n = index.index(second.len() + 1);
        let wire = [first.as_slice(), &second[..n]].concat();
        let expected = if n == 0 { (1, End::Clean) } else if n == second.len() {
            (2, End::Clean)
        } else { (1, End::Torn { keep: first.len() as u64 }) };
        prop_assert_eq!(recover(&wire, &[]), expected);
        prop_assert_eq!(recover(&wire, &splits), expected);
    }

    #[test]
    fn partial_u64_ranges_match_enumerated_completions(lo: u64, span: u8,
        candidate: u64, len in 1..8usize) {
        let hi = lo.saturating_add(u64::from(span));
        for (word, encode) in [(Be64, u64::to_be_bytes as fn(u64) -> _), (Le64, u64::to_le_bytes)] {
            let shape = S::uint(word, lo, hi);
            for value in [candidate, lo, hi, lo.wrapping_sub(1), hi.wrapping_add(1)] {
                let bytes = encode(value);
                let part = &bytes[..len];
                prop_assert_eq!(shape.is_cut_short(part), (lo..=hi).any(|n| encode(n).starts_with(part)));
                prop_assert_eq!(shape.is_whole(&bytes), (lo..=hi).contains(&value));
            }
        }
    }

    #[test]
    fn arbitrary_mutations_cannot_revive_an_impossible_prefix(
        mut word in event(), at: prop::sample::Index, byte: u8, extra: Vec<u8>
    ) {
        let i = at.index(word.len());
        word[i] = byte;
        word.extend(extra);
        let mut dead = false;
        for n in 0..=word.len() {
            let p = &word[..n];
            let (cut, whole) = (EVENT.is_cut_short(p), EVENT.is_whole(p));
            prop_assert!(!(cut && whole));
            prop_assert!(!dead || !(cut || whole));
            dead = !cut;
        }
    }
}

#[test]
fn a_partial_little_endian_length_must_reach_the_shared_interval() {
    const SHAPE: S = S::frame(Le32, &S::slice(Le16, Content::Bytes, 3, 258));
    // Payload sizes 5..=260. Low byte 4 can reach only 260, not 5..=8.
    for low in [4, 5] {
        assert!(SHAPE.is_cut_short(&[low]));
        let mut reader = Reader::new(Layout::u32_le(8, 0));
        assert_eq!(reader.next_frame(&mut &[low][..], |_| true), Ok(None));
        let expected = if low == 4 {
            End::Corrupt {
                number: 1,
                start: 0,
                interior: false,
            }
        } else {
            End::Torn { keep: 0 }
        };
        assert_eq!(reader.finish_shape(&SHAPE), Ok(expected));
    }
}

#[test]
fn a_late_tag_does_not_hide_bad_content_or_part_of_a_literal() {
    const FORMAT: S = S::record(&[
        S::literal(b"log"),
        S::slice(U8, Content::Alphabet(b"xy"), 1, 64),
        S::tagged(&[(0, S::bytes(0)), (1, S::bytes(1))]),
    ]);
    for bad in [&b"la"[..], b"log\x02z", b"log\x02xz\0", b"log\x02xz\x01!"] {
        assert!(!FORMAT.is_whole(bad) && !FORMAT.is_cut_short(bad));
    }
    assert!(FORMAT.is_cut_short(b"log\x02xy"));
    assert!(FORMAT.is_whole(b"log\x02xy\x01!"));
}
