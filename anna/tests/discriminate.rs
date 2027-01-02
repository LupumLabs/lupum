//! Format version clues in whole records and torn writes.

use anna::binshape::{BinShape as S, Content, Word::*};
use anna::discriminate::{Format::*, Verdict::*, classify, survivors};
use anna::shape::Shape;
use proptest::prelude::*;

// Polis serve log, first Enrol frame after the file header. The digest is
// structurally 32 bytes. Cryptographic verification belongs to the host.
const NAME: Content = Content::Alphabet(b"abcdefghijklmnopqrstuvwxyz0123456789._:-");
const ENROL: S = S::record(&[S::literal(&[1, 1]), S::slice(Be16, NAME, 1, 64)]);
const TIME: S = S::record(&[S::literal(&[1]), S::uint(Be64, 0, u64::MAX)]);
const OLD: S = S::record(&[
    S::complemented(Be32, &S::record(&[TIME, ENROL])),
    S::bytes(32),
]);
const KAIROS: S = S::record(&[
    S::complemented(Be32, &S::record(&[TIME, S::flags(Be16, 1), ENROL])),
    S::bytes(32),
]);

fn enrol(name: &[u8], flags: Option<u16>) -> Vec<u8> {
    let mut payload = vec![1];
    payload.extend(1_800_000_000_007u64.to_be_bytes());
    if let Some(bits) = flags {
        payload.extend(bits.to_be_bytes());
    }
    payload.extend([1, 1]);
    payload.extend((name.len() as u16).to_be_bytes());
    payload.extend(name);
    let n = payload.len() as u32;
    [
        &n.to_be_bytes()[..],
        &(!n).to_be_bytes(),
        &payload,
        &[0; 32],
    ]
    .concat()
}

#[test]
fn polis_short_names_exclude_kairos_from_the_length_alone() {
    for name in [&b"x"[..], b"xy"] {
        let old = enrol(name, None);
        assert_eq!(old[3], 13 + name.len() as u8);
        assert_eq!(
            classify(Binary(&OLD), Binary(&KAIROS), &old[..3]),
            Ambiguous
        );
        assert_eq!(
            classify(Binary(&OLD), Binary(&KAIROS), &old[..4]),
            OnlyFirst
        );
    }
}

#[test]
fn polis_exact_ambiguous_lengths_and_first_decisive_byte() {
    use anna::discriminate::{Horizon, horizon};
    assert_eq!(
        horizon(Binary(&OLD), Binary(&KAIROS)),
        Ok(Horizon::Finite(17))
    );
    for n in 1..=64 {
        for flags in [None, Some(0), Some(1)] {
            let record = enrol(&vec![b'a'; n], flags);
            let (shape, unique) = if flags.is_some() {
                (KAIROS, OnlySecond)
            } else {
                (OLD, OnlyFirst)
            };
            assert!(shape.is_whole(&record));
            // Old payloads span 14..=77, new ones 16..=79. Within their intersection
            // both share the header, version and time. Then entry version 1 meets 0.
            let last = if (16..=77).contains(&record[3]) {
                17
            } else {
                3
            };
            for i in 0..=record.len() {
                let verdict = classify(Binary(&OLD), Binary(&KAIROS), &record[..i]);
                assert_eq!(
                    verdict,
                    if i <= last { Ambiguous } else { unique },
                    "{flags:?} {n} {i}"
                );
            }
        }
    }
}

#[test]
fn neither_version_admits_a_damaged_length_unknown_bits_or_bad_principal() {
    for (mut frame, at, byte) in [
        (enrol(b"owner", None), 4, 0),
        (enrol(b"owner", Some(0)), 18, 2),
        (enrol(b"owner", Some(1)), 22, 6),
        (enrol(b"owner", Some(0)), 23, b'A'),
    ] {
        frame[at] = byte;
        assert_ne!(
            classify(Binary(&OLD), Binary(&KAIROS), &frame[..at]),
            Neither
        );
        assert_eq!(
            classify(Binary(&OLD), Binary(&KAIROS), &frame[..=at]),
            Neither
        );
    }
}

#[test]
fn whole_values_remain_candidates_even_if_another_format_can_continue() {
    const RAW: S = S::literal(b"123");
    let formats = [
        Json(&Shape::COUNT),
        Binary(&RAW),
        Json(&Shape::INT),
        Binary(&RAW),
    ];
    let indices = |p: &[u8]| survivors(&formats, p).collect::<Vec<_>>();
    assert_eq!(indices(b""), [0, 1, 2, 3]);
    assert_eq!(indices(b"12"), [0, 1, 2, 3]);
    assert_eq!(indices(b"1234"), [0, 2]);
    assert_eq!(indices(b"-"), [2]);
    assert!(indices(b"123x").is_empty());
    assert!(survivors(&[], b"").next().is_none());
    assert_eq!(classify(formats[0], formats[1], b"12"), Ambiguous);
    assert_eq!(classify(formats[0], formats[2], b"-"), OnlySecond);
}

#[test]
fn json_classification_validates_whole_and_torn_text_across_blocks() {
    let shape = Shape::text(400);
    let json = Json(&shape);
    for n in [0, 1, 125, 126, 127, 128, 129, 255, 256, 257] {
        let mut bytes = vec![b'"'];
        bytes.resize(n + 1, b'a');
        bytes.extend_from_slice(b"\xf4\x8f");
        assert!(json.admits(&bytes) && shape.is_cut_short(&bytes));
        assert!(!shape.is_whole(&bytes));
        let mut bad = bytes.clone();
        bad[n + 2] = 0x90;
        assert!(!json.admits(&bad));
        bytes.extend_from_slice(b"\xbf\xbf\"");
        assert!(json.admits(&bytes) && shape.is_whole(&bytes));
        assert!(!shape.is_cut_short(&bytes));
        bytes[n + 2] = 0x90;
        assert!(!json.admits(&bytes));
    }
}

proptest! {
    #[test]
    fn projected_intervals_match_all_initial_bytes(
        lo: u64, span in 0u64..=280,
        other in prop_oneof![any::<u64>(), (1u64..=255, 1u64..=140)
            .prop_map(|(msb, gap)| (msb << 56) - gap)],
        extra in 0u64..=280
    ) {
        use anna::discriminate::separate_at_first_byte;

        let hi = lo.saturating_add(span);
        let end = other.saturating_add(extra);
        let left = S::uint(Le64, lo, hi);
        let right = S::uint(Be64, other, end);
        let mut low = [false; 256];
        let mut high = [false; 256];
        for x in lo..=hi {
            low[x.to_le_bytes()[0] as usize] = true;
        }
        for x in other..=end {
            high[x.to_be_bytes()[0] as usize] = true;
        }
        for byte in 0..=255 {
            prop_assert_eq!(Binary(&left).starts_with(byte), low[byte as usize]);
            prop_assert_eq!(Binary(&right).starts_with(byte), high[byte as usize]);
        }
        let shared = (0..256).any(|i| low[i] && high[i]);
        prop_assert_eq!(separate_at_first_byte(Binary(&left), Binary(&right)), !shared);
    }

    #[test]
    fn flag_tables_cover_all_mask_subsets(mask: u64, byte: u8) {
        use anna::discriminate::separate_at_first_byte;

        let little = S::flags(Le64, mask);
        let big = S::flags(Be64, mask);
        let singleton = S::uint(U8, u64::from(byte), u64::from(byte));
        for (shape, allowed) in [(&little, mask.to_le_bytes()[0]), (&big, mask.to_be_bytes()[0])] {
            let possible = byte & !allowed == 0;
            prop_assert_eq!(Binary(shape).starts_with(byte), possible);
            prop_assert_eq!(Binary(shape).admits(&[byte]), possible);
            prop_assert_eq!(separate_at_first_byte(Binary(shape), Binary(&singleton)), !possible);
        }
    }

    #[test]
    fn mixed_candidates_agree_with_independent_finite_languages(
        mut p in prop::sample::select(vec![b"true".to_vec(), b"tree".to_vec(), b"false".to_vec(), b"null".to_vec()]),
        cut: prop::sample::Index, next: Option<u8>
    ) {
        const RAW: S = S::tagged(&[(b't', S::literal(b"ree")), (b'f', S::literal(b"alse"))]);
        const JSON: Shape = Shape::nullable(&Shape::BOOL);
        p.truncate(cut.index(p.len() + 1));
        p.extend(next);
        let formats = [Binary(&RAW), Json(&JSON), Json(&Shape::BOOL)];
        let languages: [&[&[u8]]; 3] = [&[b"tree", b"false"], &[b"true", b"false", b"null"], &[b"true", b"false"]];
        let expected: Vec<_> = (0..3).filter(|&i| languages[i].iter().any(|w| w.starts_with(&p))).collect();
        prop_assert_eq!(survivors(&formats, &p).collect::<Vec<_>>(), &expected[..]);
        for i in 0..3 {
            for j in 0..3 {
                let v = classify(formats[i], formats[j], &p);
                prop_assert_eq!(matches!(v, OnlyFirst | Ambiguous), expected.contains(&i));
                prop_assert_eq!(matches!(v, OnlySecond | Ambiguous), expected.contains(&j));
            }
        }
    }
}

#[test]
fn empty_fields_preserve_wrapping_length_sets_with_gaps() {
    use anna::discriminate::separate_at_first_byte;

    const BODY: S = S::tagged(&[
        (3, S::slice(U8, Content::Bytes, 252, 255)),
        (4, S::bytes(261)),
    ]);
    const RECORD: S = S::record(&[
        S::record(&[S::literal(b""), S::bytes(0)]),
        S::complemented(Le16, &BODY),
        S::bytes(1),
    ]);
    const FORMAT: anna::discriminate::Format<'static> = Binary(&RECORD);
    const { assert!(separate_at_first_byte(FORMAT, Binary(&S::uint(U8, 2, 5)))) };
    for byte in 0..=255 {
        // The payload lengths are 254 through 257 and 262.
        let possible = matches!(byte, 254 | 255 | 0 | 1 | 6);
        assert_eq!(FORMAT.starts_with(byte), possible);
        assert_eq!(FORMAT.admits(&[byte]), possible);
    }
}

#[test]
fn first_byte_certificates_agree_with_every_concrete_byte() {
    use anna::discriminate::separate_at_first_byte;

    const SPARSE: S = S::complemented(
        Le16,
        &S::record(&[
            S::bytes(256),
            S::tagged(&[(0, S::bytes(0)), (1, S::bytes(2))]),
        ]),
    );
    const TWO: S = S::literal(&[2]);
    const { assert!(separate_at_first_byte(Binary(&SPARSE), Binary(&TWO))) };
    const { assert!(!separate_at_first_byte(Binary(&OLD), Binary(&KAIROS))) };
    const JSON: Shape = Shape::any_of(&[
        Shape::nullable(&Shape::INT),
        Shape::one_of(&[""]),
        Shape::record(&[]),
        Shape::list_of(0, &Shape::BOOL),
    ]);
    const BINARY: &[S] = &[
        OLD,
        KAIROS,
        SPARSE,
        TWO,
        S::bytes(0),
        S::bytes(1),
        S::record(&[]),
        S::flags(Be16, 0x11ff),
        S::flags(Le64, 0xf0),
        S::uint(U8, 1, 253),
        S::uint(Be64, 200, u64::MAX - 1),
        S::uint(Le16, 250, 260),
        S::slice(Be16, Content::Utf8, 300, 520),
        S::slice(Le16, Content::Ascii, 200, 260),
        S::frame(Be16, &S::tagged(&[(1, S::bytes(0)), (2, S::bytes(512))])),
        S::record(&[S::literal(b""), S::tagged(&[(1, TWO), (3, SPARSE)])]),
        S::frame(
            Le16,
            &S::record(&[
                S::tagged(&[(1, S::bytes(0)), (2, S::bytes(20))]),
                S::tagged(&[(1, SPARSE), (2, S::slice(U8, Content::Ascii, 30, 34))]),
                SPARSE,
            ]),
        ),
    ];
    const VALUES: &[Shape] = &[
        JSON,
        Shape::BOOL,
        Shape::COUNT,
        Shape::INT,
        Shape::text(1),
        Shape::hex(4),
        Shape::one_of(&["", "α"]),
        Shape::nullable(&Shape::BOOL),
        Shape::list_of(0, &Shape::BOOL),
        Shape::record(&[]),
    ];
    for format in BINARY.iter().map(Binary).chain(VALUES.iter().map(Json)) {
        for byte in 0..=255 {
            // Consult the recognizer independently of any cached opener.
            let input = &[byte];
            let possible = match format {
                Binary(shape) => shape.is_cut_short(input) || shape.is_whole(input),
                Json(shape) => shape.is_cut_short(input) || shape.is_whole(input),
            };
            assert_eq!(format.admits(input), possible, "{format:?} {byte}");
            assert_eq!(format.starts_with(byte), possible, "{format:?} {byte}");
            let singleton = S::uint(U8, u64::from(byte), u64::from(byte));
            assert_eq!(
                separate_at_first_byte(format, Binary(&singleton)),
                !possible,
                "{format:?} {byte}"
            );
        }
    }
}

#[test]
fn all_256_paths_keep_their_length_gaps_at_the_slice_limit() {
    const LIMIT: usize = isize::MAX as usize;
    const PEAK: usize = LIMIT - 8;
    macro_rules! bit {
        ($step:expr) => {
            S::tagged(&[(0, S::bytes(0)), (1, S::bytes($step))])
        };
    }
    // Eight tags and a complemented U8 header cost ten bytes.
    // Their payloads add every even count from zero through 510.
    const BODY: S = S::record(&[
        S::bytes(PEAK - 10 - 510),
        S::complemented(U8, &bit!(2)),
        bit!(4),
        bit!(8),
        bit!(16),
        bit!(32),
        bit!(64),
        bit!(128),
        bit!(256),
    ]);
    const FRAME: S = S::frame(Le64, &BODY);
    const { assert!(FRAME.longest() == LIMIT && FRAME.shortest() == LIMIT - 510) };
    for byte in 0u8..=255 {
        let possible = byte % 2 == 1;
        assert_eq!(Binary(&FRAME).starts_with(byte), possible);
        assert_eq!(Binary(&FRAME).admits(&[byte]), possible);
    }
    for length in PEAK - 512..=PEAK + 2 {
        let possible = (PEAK - 510..=PEAK).contains(&length) && length % 2 == 1;
        assert_eq!(FRAME.is_cut_short(&(length as u64).to_le_bytes()), possible);
    }
}

#[test]
fn const_certificates_cover_both_construction_limits() {
    use anna::discriminate::separate_at_first_byte;

    const TAG: S = S::tagged(&[(1, S::bytes(0)), (2, S::bytes(1))]);
    const FRAME: S = S::frame(U8, &S::record(&[TAG; 8]));
    const { assert!(separate_at_first_byte(Binary(&FRAME), Json(&Shape::BOOL))) };

    // Two 1024-node, 256-path operands must fit the default const work budget.
    static FIELDS: [S; 1006] = {
        let mut fields = [S::bytes(0); 1006];
        let mut i = 0;
        while i < 8 {
            fields[i] = TAG;
            i += 1;
        }
        fields[500] = S::slice(Le16, Content::Bytes, 0, 254);
        fields
    };
    static PAYLOAD: S = S::record(&FIELDS);
    static LARGE: S = S::frame(Le32, &PAYLOAD);
    const { assert!(!separate_at_first_byte(Binary(&LARGE), Binary(&LARGE))) };

    macro_rules! five {
        ($inner:expr) => {
            Shape::nullable(&Shape::nullable(&Shape::nullable(&Shape::nullable(
                &Shape::nullable(&$inner),
            ))))
        };
    }
    macro_rules! layer {
        ($name:ident, $inner:expr) => {
            static $name: Shape = five!(five!(five!(five!(five!($inner)))));
        };
    }
    layer!(D25, Shape::BOOL);
    layer!(D50, D25);
    layer!(D75, D50);
    layer!(D100, D75);
    layer!(D125, D100);
    layer!(D150, D125);
    layer!(D175, D150);
    layer!(D200, D175);
    layer!(D225, D200);
    layer!(D250, D225);
    static DEEP: Shape = five!(D250);
    const { assert!(Json(&DEEP).starts_with(b't')) };
    const { assert!(separate_at_first_byte(Binary(&FRAME), Json(&DEEP))) };
}
