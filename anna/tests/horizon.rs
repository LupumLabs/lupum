//! Static common-prefix lengths against concrete witnesses and exhaustive small formats.

use anna::binshape::{BinShape as S, Content::*, Word::*};
use anna::discriminate::{Format, Format::*, Horizon, WorkLimit, horizon, horizon_with_budget};
use anna::shape::{Field, Shape};
use proptest::prelude::*;

const N: usize = 1 << 27;
const BODY: S = S::slice(Le64, Utf8, 0, N);
const OLD: S = S::record(&[BODY, S::literal(b"old")]);
const TEXT: Format<'_> = Json(&Shape::text(usize::MAX));

fn check(a: Format<'_>, b: Format<'_>, expected: usize) {
    assert_eq!(horizon(a, b), Ok(Horizon::Finite(expected)), "{a:?} {b:?}");
    assert_eq!(horizon(b, a), Ok(Horizon::Finite(expected)), "{b:?} {a:?}");
}

fn binaries(a: S, b: S, expected: usize) {
    check(Binary(&a), Binary(&b), expected);
}

fn common(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

#[test]
fn exhausted_search_never_returns_a_partial_horizon() {
    const A: S = S::tagged(&[(b'f', S::literal(b"og")), (b't', S::literal(b"rue"))]);
    let word = S::literal(b"true");
    for b in [Json(&Shape::BOOL), Binary(&word)] {
        let retry = |units| horizon_with_budget(Binary(&A), b, units);
        assert_eq!(retry(8), Err(WorkLimit));
        assert_eq!(retry(256), Ok(Horizon::Finite(4)));
    }
}

#[test]
fn finite_binary_and_mixed_languages() {
    const TAG: S = S::tagged(&[(1, S::bytes(0)), (2, S::literal(b"XX"))]);
    const AB: S = S::slice(U8, Alphabet(b"ab"), 0, 1);
    const BC: S = S::slice(U8, Alphabet(b"bc"), 1, 1);
    const FRAME: S = S::complemented(Le16, &S::record(&[TAG, AB, TAG]));
    const SECOND: S = S::complemented(Le16, &S::record(&[TAG, BC, S::literal(b"\x02YY")]));
    let tags = [&b"\x01"[..], b"\x02XX"];
    let mut first = Vec::new();
    let mut second = Vec::new();
    let encode = |body: Vec<u8>| {
        let n = body.len() as u16;
        [&n.to_le_bytes()[..], &(!n).to_le_bytes(), &body].concat()
    };
    for a in tags {
        for b in [&b"\x00"[..], b"\x01a", b"\x01b"] {
            for c in tags {
                first.push(encode([a, b, c].concat()));
            }
        }
        for b in *b"bc" {
            second.push(encode([a, &[1, b], b"\x02YY"].concat()));
        }
    }
    const WORD: S = S::tagged(&[(b't', S::literal(b"rue!")), (b'f', S::literal(b"alse"))]);
    let languages = [
        (Binary(&FRAME), first),
        (Binary(&SECOND), second),
        (Binary(&WORD), vec![b"true!".to_vec(), b"false".to_vec()]),
        (
            Json(&Shape::BOOL),
            vec![b"true".to_vec(), b"false".to_vec()],
        ),
    ];
    for (a, xs) in &languages {
        for (b, ys) in &languages {
            let best = xs
                .iter()
                .flat_map(|x| ys.iter().map(move |y| common(x, y)))
                .max()
                .unwrap();
            check(*a, *b, best);
        }
    }
}

#[test]
fn utf8_and_masks_can_be_split_by_an_unrelated_field_boundary() {
    let utf = S::slice(U8, Utf8, 1, 4);
    binaries(utf, S::literal(b"\x03\xed\xa0"), 2);
    binaries(utf, S::literal(b"\x02\xe0"), 1);
    const HALF: S = S::record(&[S::literal(&[4]), S::bytes(3), S::literal(&[0x80])]);
    binaries(utf, HALF, 5);
    let high = S::uint(Be64, 0x0101_0000_0000_0001, u64::MAX);
    binaries(S::flags(Le64, 0x101), high, 7);
    binaries(S::uint(Le64, 250, 260), S::literal(&[5]), 0);
    let max = S::bytes(isize::MAX as usize);
    binaries(max, max, max.longest());
}

#[test]
fn compact_json_spelling_boundaries() {
    const RECORD: Shape = Shape::record(&[
        Field::sometimes("x", Shape::INT),
        Field::always("y", Shape::list_of(2, &Shape::text(1))),
    ]);
    let record = Json(&RECORD);
    const WIRES: &[&[u8]] = &[
        br#"{"y":["\u001f","\n"]}"#,
        "{\"x\":-9223372036854775808,\"y\":[\"é\"]}".as_bytes(),
        br#"{"y":["\u000a"]}"#,
        br#"{"x":-0,"y":[]}"#,
        br#"{"y":["","",]}"#,
        b"{\"y\":[\"\xf4\x90",
        b"{\"x\":9223372036854775808",
        b"{\"x\":0,\"y\":[\"\x1f",
    ];
    for &bytes in WIRES {
        let expected = (0..=bytes.len())
            .take_while(|&n| record.admits(&bytes[..n]))
            .last()
            .unwrap();
        check(Binary(&S::literal(bytes)), record, expected);
    }
}

proptest! {
    #[test]
    fn integer_lcp_agrees_with_all_complete_wire_pairs(
        x: u16, y: u16, a in 0u16..12, b in 0u16..12, little1: bool, little2: bool
    ) {
        let x2 = x.saturating_add(a);
        let y2 = y.saturating_add(b);
        let wire = |n: u16, le| if le { n.to_le_bytes() } else { n.to_be_bytes() };
        let mut best = 0;
        for i in x..=x2 {
            for j in y..=y2 {
                best = best.max(common(&wire(i, little1), &wire(j, little2)));
            }
        }
        let integer = |lo, hi, le| S::uint(if le { Le16 } else { Be16 }, lo as u64, hi as u64);
        binaries(integer(x, x2, little1), integer(y, y2, little2), best);
    }
}

#[test]
fn large_count_ranges_need_no_payload_or_iteration_per_length() {
    const B: S = S::record(&[BODY, S::literal(b"old!")]);
    const C: S = S::record(&[BODY, S::literal(b"owl")]);
    const FIRST: S = S::complemented(Le64, &S::record(&[S::literal(b"V1"), BODY]));
    const SECOND: S = S::complemented(Le64, &S::record(&[S::literal(b"V2"), BODY]));
    binaries(FIRST, SECOND, 17);
    binaries(OLD, B, OLD.longest());
    binaries(OLD, C, 8 + N + 1);
    let bytes = |min, max| S::slice(Le64, Bytes, min, max);
    binaries(bytes(0, N - 1), bytes(N, 2 * N), 3);
    check(Binary(&S::bytes(N)), TEXT, N);
    check(TEXT, TEXT, isize::MAX as usize);
}

#[test]
fn zero_common_length_can_still_continue_after_disjoint_alphabets() {
    const END: S = S::literal(b"end");
    const A: S = S::record(&[S::slice(U8, Alphabet(b"1"), 0, 3), END]);
    const B: S = S::record(&[S::slice(U8, Alphabet(b"2"), 0, 3), END]);
    binaries(A, B, 4);
    let utf = S::slice(U8, Utf8, 1, 3);
    binaries(utf, S::slice(U8, Alphabet(&[0xc2, 0x80]), 1, 3), 3);
}

#[test]
fn restricted_utf8_can_agree_up_to_the_last_scalar_of_a_large_run() {
    const N: usize = (1 << 27) - 1;
    let text = S::slice(Le32, Utf8, N, N);
    let pairs = S::slice(Le32, Alphabet(&[0xc2, 0x80]), N, N);
    check(Binary(&text), Binary(&pairs), 4 + N - 1);
}

#[test]
fn opaque_tails_can_cover_large_json_lists_and_nested_fields() {
    const N: usize = 10_000_000;
    const LIST: Shape = Shape::list_of(N, &Shape::BOOL);
    const PARTIAL: S = S::record(&[S::literal(b"[true,"), S::bytes(7 * N)]);
    check(Binary(&PARTIAL), Json(&LIST), LIST.longest() - 1);
    const RECORD: Shape = Shape::record(&[
        Field::sometimes("a", Shape::text(2)),
        Field::always("b", LIST),
    ]);
    const START: S = S::record(&[S::literal(b"{"), S::bytes(8 * N)]);
    check(Binary(&START), Json(&RECORD), RECORD.longest());
}

proptest! {
    #[test]
    fn a_concrete_word_and_every_admitted_prefix_agree(
        start in prop::sample::select(b"\"{[nft-01239".to_vec()),
        tail in prop::array::uniform7(prop_oneof![any::<u8>(), b'0'..=b'9', Just(b'\\'), Just(b'"')])
    ) {
        const A: Shape = Shape::any_of(&[
            Shape::COUNT, Shape::INT, Shape::text(3), Shape::nullable(&Shape::BOOL)
        ]);
        const B: S = S::slice(U8, Utf8, 0, 127);
        const C: S = S::complemented(Le16, &S::slice(U8, Ascii, 1, 127));
        let mut bytes = [start; 8];
        bytes[1..].copy_from_slice(&tail);
        let word = u64::from_be_bytes(bytes);
        let concrete = S::uint(Be64, word, word);
        for shape in [Json(&A), Binary(&B), Binary(&C)] {
            let expected = (0..=bytes.len()).rev().find(|&n| shape.admits(&bytes[..n])).unwrap();
            check(Binary(&concrete), shape, expected);
        }
    }
}

#[test]
fn equivalent_spellings_rejoin_before_a_binary_trailer() {
    const END: S = S::record(&[S::bytes(64), S::literal(b"\0")]);
    const LIST: Shape = Shape::list_of(64, &Shape::text(64));
    check(Binary(&END), Json(&Shape::text(64)), 64);
    check(Binary(&END), Json(&LIST), 64);
    const CLEAR: S = S::record(&[S::bytes(64), S::literal(b"\"")]);
    check(Binary(&CLEAR), Json(&Shape::text(64)), 65);
    const CONTINUATIONS: S = S::record(&[S::bytes(64), S::literal(&[0x80; 4])]);
    check(Binary(&CONTINUATIONS), Json(&LIST), 67);
}

#[test]
fn unequal_divergent_trailers_keep_the_common_length_boundary() {
    const B: S = S::record(&[BODY, S::literal(b"owl!")]);
    const C: S = S::record(&[BODY, S::literal(b"o"), S::literal(b"wl!")]);
    binaries(OLD, B, 8 + N + 1);
    binaries(OLD, C, 8 + N + 1);
}

#[test]
fn splitting_an_opaque_tail_does_not_expand_the_json_language() {
    const SPLIT: S = S::record(&[S::bytes(N), S::bytes(1)]);
    const NESTED: S = S::record(&[S::literal(b"\""), SPLIT, S::bytes(1)]);
    check(Binary(&SPLIT), TEXT, N + 1);
    check(Binary(&NESTED), TEXT, N + 3);
    check(Binary(&S::bytes(N + 1)), TEXT, N + 1);
}

#[test]
fn every_subset_of_utf8_widths_agrees_with_a_small_tiling_oracle() {
    const LEADS: [&[u8]; 8] = [
        &[0x80],
        &[0x80, 0xc2],
        &[0x80, 0xe1],
        &[0x80, 0xc2, 0xe1],
        &[0x80, 0xf1],
        &[0x80, 0xc2, 0xf1],
        &[0x80, 0xe1, 0xf1],
        &[0x80, 0xc2, 0xe1, 0xf1],
    ];
    for (mask, &alphabet) in LEADS.iter().enumerate() {
        let mut reachable = [false; 40];
        reachable[0] = true;
        let mut longest = 0;
        for n in 1..reachable.len() {
            reachable[n] =
                (2..=4).any(|w| n >= w && mask & (1 << (w - 2)) != 0 && reachable[n - w]);
            if reachable[n] {
                longest = n;
            }
            let utf = S::slice(U8, Utf8, n, n);
            let word = S::slice(U8, Alphabet(alphabet), n, n);
            check(Binary(&utf), Binary(&word), 1 + longest);
        }
    }
}

#[test]
fn nested_unequal_widths_never_retry_child_alignment() {
    let (mut a, mut b) = (S::literal(b"a"), S::literal(b"bb"));
    for _ in 0..32 {
        let wrap = |x| S::record(Box::leak(Box::new([S::literal(b"x"), x])));
        (a, b) = (wrap(a), wrap(b));
    }
    check(Binary(&a), Binary(&b), 32);
}

#[test]
fn a_large_fixed_item_list_can_end_after_an_opaque_run() {
    const B: S = S::record(&[S::bytes(3 * N), S::literal(b"]")]);
    const ITEM: Shape = Shape::hex(0);
    for n in [N, 2 * N] {
        check(Binary(&B), Json(&Shape::list_of(n, &ITEM)), 3 * N + 1);
    }
}

#[test]
fn common_frame_length_preserves_a_late_payload_conflict() {
    const BODY: S = S::slice(Le64, Bytes, 0, N);
    const A: S = S::frame(Le64, &S::record(&[BODY, S::literal(b"a")]));
    const B: S = S::frame(Le64, &S::record(&[BODY, S::literal(b"b")]));
    check(Binary(&A), Binary(&B), 16 + N);
}

#[test]
fn many_names_disagree_with_the_same_binary_trailer() {
    const B: S = S::record(&[S::bytes(1), S::literal(b"z")]);
    let names: Vec<_> = (0..50_000)
        .map(|i| format!("a{i}").leak() as &str)
        .collect();
    check(Binary(&B), Json(&Shape::one_of(names.leak())), 1);
}

#[test]
fn skipping_full_items_still_allows_one_shorter_spelling() {
    const B: S = S::record(&[S::bytes(29), S::literal(b"]")]);
    check(Binary(&B), Json(&Shape::list_of(5, &Shape::BOOL)), 30);
}

#[test]
fn saturated_record_keeps_both_the_long_field_and_the_short_tail() {
    const J: Shape = Shape::record(&[
        Field::always("a", Shape::text(usize::MAX)),
        Field::always("b", Shape::BOOL),
    ]);
    const A: S = S::record(&[S::literal(br#"{"a":""#), S::bytes(65536)]);
    const B: S = S::record(&[S::literal(br#"{"a":"","b":"#), S::bytes(65536)]);
    check(Binary(&A), Json(&J), 65542);
    check(Binary(&B), Json(&J), br#"{"a":"","b":false}"#.len());
}

#[test]
fn larger_budgets_preserve_the_first_complete_answer() {
    const TAG: S = S::tagged(&[(b't', S::literal(b"rue!")), (b'f', S::literal(b"alse"))]);
    const WORD: S = S::literal(b"true");
    for (a, b, length) in [
        (Binary(&TAG), Json(&Shape::BOOL), 5),
        (Binary(&TAG), Binary(&WORD), 4),
        (Binary(&WORD), Binary(&TAG), 4),
        (Json(&Shape::BOOL), Json(&Shape::BOOL), 5),
    ] {
        let mut complete = false;
        for budget in (0..=128).chain([usize::MAX]) {
            match horizon_with_budget(a, b, budget) {
                Ok(answer) => {
                    assert_eq!(answer, Horizon::Finite(length));
                    complete = true;
                }
                Err(WorkLimit) => assert!(!complete),
            }
        }
        assert!(complete);
    }
}

#[test]
fn a_four_byte_scalar_can_cross_the_alphabet_boundary_after_a_bulk_skip() {
    const FOUR: S = S::slice(U8, Alphabet(&[0xf1, 0x80]), 17, 17);
    // The run's one-byte length is an ASCII character inside the text.
    const FULL: S = S::record(&[S::literal(&[21]), FOUR, S::literal(&[0x80; 3])]);
    const SHORT: S = S::record(&[S::literal(&[20]), FOUR, S::literal(&[0x80; 2])]);
    binaries(S::slice(U8, Utf8, 21, 21), FULL, 22);
    binaries(S::slice(U8, Utf8, 20, 20), SHORT, 18);
}

#[test]
fn mixed_alphabets_can_leave_three_scalar_bytes_before_the_next_field() {
    const RUN: S = S::slice(U8, Alphabet(&[b'a', 0xf1, 0x80]), 17, 17);
    const FULL: S = S::record(&[S::literal(&[19]), RUN, S::literal(&[0x80])]);
    const ASCII: S = S::record(&[
        S::literal(&[19]),
        S::slice(U8, Ascii, 17, 17),
        S::literal(&[0x80]),
    ]);
    const TEXT: S = S::slice(U8, Utf8, 19, 19);
    let witness = [&[19, 17][..], &[b'a'; 14], &[0xf1, 0x80, 0x80, 0x80]].concat();
    assert!(FULL.is_whole(&witness) && TEXT.is_whole(&witness));
    binaries(TEXT, FULL, witness.len());
    binaries(TEXT, ASCII, witness.len() - 1);
}

#[test]
fn one_byte_text_and_ascii_share_exactly_the_same_wire_values() {
    for byte in u8::MIN..=u8::MAX {
        let wire = [1, byte];
        let value = u64::from(u16::from_be_bytes(wire));
        let exact = S::uint(Be16, value, value);
        for content in [Ascii, Utf8] {
            let field = S::slice(U8, content, 1, 1);
            assert_eq!(field.is_whole(&wire), byte.is_ascii());
            binaries(field, exact, 1 + usize::from(byte.is_ascii()));
        }
    }
}

#[test]
fn integer_boxes_cross_the_last_byte_and_end_at_u64_max() {
    for order in [Be64, Le64] {
        for (lo, hi) in [
            (0, u64::MAX),
            (1 << 56, u64::MAX),
            (1, u64::MAX - 1),
            (u64::MAX - 256, u64::MAX),
        ] {
            let range = S::uint(order, lo, hi);
            for n in [lo, lo + 1, hi - 1, hi] {
                binaries(range, S::uint(order, n, n), 8);
            }
        }
    }
}

proptest! {
    #[test]
    fn integer_boxes_match_the_reader_at_every_word_prefix(
        a: u64, b: u64, word: u64, little: bool,
    ) {
        let shape = S::uint(if little { Le64 } else { Be64 }, a.min(b), a.max(b));
        let input = word.to_be_bytes();
        let expected = (0..=8).rev().find(|&n| Binary(&shape).admits(&input[..n])).unwrap();
        binaries(shape, S::uint(Be64, word, word), expected);
    }
}

#[test]
fn opaque_text_can_end_inside_an_escape_but_not_one_byte_below_maximum() {
    const TEXT: Shape = Shape::text(4);
    const GAP: S = S::record(&[S::literal(b"\""), S::bytes(23), S::literal(b"\"")]);
    const LAST: S = S::record(&[S::literal(b"\""), S::bytes(23), S::literal(b"0\"")]);
    check(Binary(&GAP), Json(&TEXT), 24);
    check(Binary(&LAST), Json(&TEXT), 26);
}

#[test]
fn every_opaque_list_cut_preserves_the_closing_bracket() {
    const fn layouts() -> [[S; 3]; 32] {
        let mut fields = [[S::literal(b"["), S::bytes(0), S::literal(b"]")]; 32];
        let mut n = 0;
        while n < fields.len() {
            fields[n][1] = S::bytes(n);
            n += 1;
        }
        fields
    }
    static FIELDS: [[S; 3]; 32] = layouts();
    const HEX: Shape = Shape::hex(3);
    for (item, min, max) in [(&Shape::BOOL, 4, 5), (&HEX, 5, 5)] {
        let list = Shape::list_of(5, item);
        for (n, fields) in FIELDS.iter().enumerate() {
            let closes =
                n == 0 || (1..=5).any(|k| (k * (min + 1)..=k * (max + 1)).contains(&(n + 1)));
            let expected = (1 + n + usize::from(closes)).min(list.longest());
            check(Binary(&S::record(fields)), Json(&list), expected);
        }
    }
}
