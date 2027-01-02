//! Common JSON prefixes measured against independent finite languages.

use anna::shape::{Field, Shape as S};

fn lcp(a: &str, b: &str) -> usize {
    a.bytes().zip(b.bytes()).take_while(|(a, b)| a == b).count()
}

#[test]
fn max_over_independently_written_whole_json_values() {
    const NAMES: S = S::one_of(&["a", "é", "é9", "x"]);
    const XS: S = S::record(&[
        Field::sometimes("a", S::BOOL),
        Field::sometimes("ab", S::BOOL),
        Field::always("b", NAMES),
        Field::sometimes("d", S::one_of(&["f"])),
    ]);
    const YS: S = S::record(&[
        Field::sometimes("ab", S::BOOL),
        Field::sometimes("a", S::BOOL),
        Field::always("b", S::one_of(&["ê", "é", "y"])),
        Field::always("de", S::BOOL),
    ]);
    let names: Vec<String> = ["a", "é", "é9", "x"].map(|v| format!("\"{v}\"")).into();
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let part = |key: &str| {
        [
            String::new(),
            format!("\"{key}\":true,"),
            format!("\"{key}\":false,"),
        ]
    };
    for a in part("a") {
        for ab in part("ab") {
            for n in &names {
                for d in ["", ",\"d\":\"f\""] {
                    xs.push(format!("{{{a}{ab}\"b\":{n}{d}}}"));
                }
            }
            for n in ["ê", "é", "y"] {
                for d in ["true", "false"] {
                    ys.push(format!("{{{ab}{a}\"b\":\"{n}\",\"de\":{d}}}"));
                }
            }
        }
    }
    let mut lists = vec![String::from("[]")];
    for x in &names {
        lists.push(format!("[{x}]"));
        for y in &names {
            lists.push(format!("[{x},{y}]"));
        }
    }
    let formats = [
        (NAMES, names),
        (S::list_of(2, &NAMES), lists),
        (XS, xs),
        (YS, ys),
        (
            S::nullable(&S::BOOL),
            vec!["null".into(), "false".into(), "true".into()],
        ),
        (S::hex(1), (0..=15).map(|d| format!("\"{d:x}\"")).collect()),
        (S::record(&[]), vec!["{}".into()]),
    ];
    for (a, first) in &formats {
        for (b, second) in &formats {
            let expected = first
                .iter()
                .flat_map(|x| second.iter().map(move |y| lcp(x, y)))
                .max();
            assert_eq!(Some(a.shared_prefix(b)), expected, "{a:?} {b:?}");
        }
    }
}

#[test]
fn integers_lists_and_strings_have_distinct_prefix_and_whole_lengths() {
    assert_eq!(S::INT.shared_prefix(&S::COUNT), 19);
    assert_eq!(S::text(2).shared_prefix(&S::text(3)), 14);
    assert_eq!(S::text(2).shared_prefix(&S::hex(3)), 3);
    assert_eq!(S::one_of(&["éa"]).shared_prefix(&S::text(1)), 3);
    assert_eq!(S::one_of(&["é"]).shared_prefix(&S::one_of(&["ê"])), 2);
    assert_eq!(
        S::list_of(1_000_000, &S::INT).shared_prefix(&S::list_of(2_000_000, &S::COUNT)),
        20_000_001
    );
    const A: S = S::any_of(&[S::BOOL, S::hex(20)]);
    const B: S = S::any_of(&[S::nullable(&S::BOOL), S::hex(21)]);
    assert_eq!(
        S::list_of(4, &A).shared_prefix(&S::list_of(4, &B)),
        1 + 3 * 6 + 21
    );
}

#[test]
fn sharing_and_wrapper_limits_do_not_expand_a_record_tree() {
    let mut record = S::BOOL;
    for _ in 0..127 {
        record = S::record(Box::leak(Box::new([
            Field::always("a", record),
            Field::always("b", record),
        ])));
    }
    for _ in 127..255 {
        record = S::nullable(Box::leak(Box::new(record)));
    }
    assert_eq!(record.shared_prefix(&record), isize::MAX as usize);
    assert_eq!(record.shared_prefix(&S::nullable(&S::COUNT)), 4);
}

#[test]
fn a_greater_divergence_can_follow_a_shorter_equal_optional_value() {
    const EITHER: S = S::any_of(&[S::BOOL, S::hex(10)]);
    const FIRST: S = S::record(&[
        Field::sometimes("x", EITHER),
        Field::always("y", S::one_of(&["shared0"])),
    ]);
    const SECOND: S = S::record(&[
        Field::always("x", S::any_of(&[S::BOOL, S::hex(11)])),
        Field::sometimes("y", S::one_of(&["shared1"])),
    ]);
    assert_eq!(
        FIRST.shared_prefix(&SECOND),
        br#"{"x":false,"y":"shared"#.len()
    );
}

#[test]
fn the_extreme_decimal_and_boolean_witnesses_are_whole_for_both_writers() {
    for (left, right, shared) in [
        (S::BOOL, S::BOOL, "false"),
        (S::COUNT, S::COUNT, "18446744073709551615"),
        (S::INT, S::INT, "-9223372036854775808"),
        (S::INT, S::COUNT, "9223372036854775807"),
    ] {
        assert!(left.is_whole(shared.as_bytes()));
        assert!(right.is_whole(shared.as_bytes()));
        assert_eq!(left.shared_prefix(&right), shared.len());
        assert_eq!(right.shared_prefix(&left), shared.len());
    }
    assert!(!S::INT.is_whole(b"9223372036854775808"));
    assert!(!S::COUNT.is_whole(b"-1"));
    assert_eq!(S::BOOL.shared_prefix(&S::INT), 0);
    assert_eq!(S::COUNT.shared_prefix(&S::BOOL), 0);
}

#[test]
fn quoted_maxima_saturate_before_the_slice_limit_is_applied() {
    let first_overflow = usize::MAX / 6 + 1;
    let cap = isize::MAX as usize;
    for (a, b) in [
        (S::text(usize::MAX), S::text(usize::MAX)),
        (S::text(first_overflow), S::text(first_overflow)),
        (S::hex(usize::MAX), S::hex(usize::MAX)),
        (S::text(cap), S::hex(usize::MAX)),
        (S::hex(usize::MAX - 1), S::hex(usize::MAX)),
    ] {
        assert_eq!(a.shared_prefix(&b), cap);
        assert_eq!(b.shared_prefix(&a), cap);
    }
    assert_eq!(S::text(0).shared_prefix(&S::hex(usize::MAX)), 1);
}

proptest::proptest! {
    #[test]
    fn the_bounds_for_text_and_hex_have_concrete_witnesses(m in 0usize..80, n in 0usize..80) {
        let zeros = |count| serde_json::to_string(&"0".repeat(count)).unwrap();
        let control = serde_json::to_string(&"\0".repeat(m.min(n))).unwrap();
        for (a, b, x, y) in [
            (S::text(m), S::text(n), control.clone(), control),
            (S::hex(m), S::hex(n), zeros(m), zeros(n)),
            (S::text(m), S::hex(n), zeros(m.min(n)), zeros(n)),
        ] {
            proptest::prop_assert!(a.is_whole(x.as_bytes()));
            proptest::prop_assert!(b.is_whole(y.as_bytes()));
            proptest::prop_assert_eq!(a.shared_prefix(&b), lcp(&x, &y));
            proptest::prop_assert_eq!(b.shared_prefix(&a), lcp(&x, &y));
        }
    }
}

#[test]
fn names_share_bytes_even_inside_a_scalar_but_hex_is_lowercase_ascii() {
    const NAMES: &[&[&str]] = &[
        &[""],
        &["0"],
        &["9"],
        &["a"],
        &["f"],
        &["F"],
        &["g"],
        &["00"],
        &["00a"],
        &["00A"],
        &["00ag"],
        &["ab/"],
        &["é"],
        &["ê"],
        &["猫"],
        &["狼"],
        &["🐺"],
        &["🐻"],
        &["a9", "aé", "🐺", "fff"],
    ];
    let write = |names: &[&str]| -> Vec<String> {
        names
            .iter()
            .map(|x| serde_json::to_string(x).unwrap())
            .collect()
    };
    for &names in NAMES {
        let a = S::one_of(names);
        let xs = write(names);
        let compare = |b: S, ys: &[String]| {
            let best = xs
                .iter()
                .flat_map(|x| ys.iter().map(move |y| lcp(x, y)))
                .max()
                .unwrap();
            assert_eq!(a.shared_prefix(&b), best, "{xs:?}");
            assert_eq!(b.shared_prefix(&a), best, "{xs:?}");
        };
        for &others in NAMES {
            compare(S::one_of(others), &write(others));
        }
        compare(S::hex(0), &write(&[""]));
        for width in 1..=3 {
            let ys: Vec<_> = (0..(1usize << (4 * width)))
                .map(|n| format!("\"{n:0width$x}\""))
                .collect();
            compare(S::hex(width), &ys);
        }
    }
}

#[test]
fn a_text_limit_cuts_a_plain_name_before_the_next_leading_byte() {
    let name = S::one_of(&["aé猫🐺b"]);
    for (limit, bytes) in [
        (0, 1),
        (1, 2),
        (2, 4),
        (3, 7),
        (4, 11),
        (5, 13),
        (usize::MAX, 13),
    ] {
        let text = S::text(limit);
        assert_eq!(text.shared_prefix(&name), bytes);
        assert_eq!(name.shared_prefix(&text), bytes);
    }
}

#[test]
fn only_whole_items_can_contribute_a_list_stride() {
    const HUGE: S = S::list_of(usize::MAX, &S::BOOL);
    assert_eq!(HUGE.shared_prefix(&HUGE), isize::MAX as usize);
    assert_eq!(HUGE.shared_prefix(&S::list_of(usize::MAX, &S::INT)), 2);
    assert_eq!(HUGE.shared_prefix(&S::list_of(1, &S::BOOL)), 7);
    const A: S = S::list_of(usize::MAX, &S::hex(10));
    const B: S = S::list_of(usize::MAX, &S::hex(11));
    assert_eq!(A.shared_prefix(&B), 12);
}

#[test]
fn duplicate_name_alternatives_keep_distinct_whole_and_divergent_maxima() {
    const LEFT: S = S::one_of(&["z", "a", "a", "prefix猫-1"]);
    const RIGHT: S = S::one_of(&["prefix猫-2", "a", "b", "a"]);
    for (a, b) in [(&LEFT, &RIGHT), (&RIGHT, &LEFT)] {
        assert_eq!(a.shared_prefix(b), "\"prefix猫-".len());
        // Only "a" can match as a complete item. The last pair can share more.
        assert_eq!(
            S::list_of(3, a).shared_prefix(&S::list_of(4, b)),
            "[\"a\",\"a\",\"prefix猫-".len()
        );
    }
}

#[test]
fn skipping_an_early_key_does_not_spend_the_next_comma() {
    const XS: S = S::record(&[
        Field::always("x", S::BOOL),
        Field::sometimes("skip", S::BOOL),
        Field::always("é", S::BOOL),
    ]);
    const YS: S = S::record(&[
        Field::sometimes("before", S::BOOL),
        Field::always("x", S::BOOL),
        Field::always("ê", S::BOOL),
    ]);
    let between = lcp(r#"{"x":false,"é":false}"#, r#"{"x":false,"ê":false}"#);
    assert_eq!(XS.shared_prefix(&YS), between);
    assert_eq!(YS.shared_prefix(&XS), between);
}

fn layout(mask: usize, count: usize) -> (S, Vec<String>) {
    // The low four bits mark required keys. The last bit changes their order.
    const fn fields() -> [[Field; 4]; 32] {
        let value = S::one_of(&["v"]);
        let mut layouts = [[Field::always("", value); 4]; 32];
        let mut m = 0;
        while m < layouts.len() {
            let names = if m < 16 {
                ["a", "ab", "é", "ê"]
            } else {
                ["ê", "ab", "a", "é"]
            };
            let mut i = 0;
            while i < names.len() {
                layouts[m][i] = if m & (1 << i) == 0 {
                    Field::sometimes(names[i], value)
                } else {
                    Field::always(names[i], value)
                };
                i += 1;
            }
            m += 1;
        }
        layouts
    }
    static LAYOUTS: [[Field; 4]; 32] = fields();
    let keys = &LAYOUTS[mask][..count];
    let required = mask & ((1 << count) - 1);
    let words = (0..1usize << count)
        .filter(|bits| bits & required == required)
        .map(|bits| {
            let members: Vec<_> = keys
                .iter()
                .enumerate()
                .filter(|(i, _)| bits & (1 << i) != 0)
                .map(|(_, f)| format!(r#""{}":"v""#, f.name()))
                .collect();
            format!("{{{}}}", members.join(","))
        })
        .collect();
    (S::record(keys), words)
}

proptest::proptest! {
    #[test]
    fn record_overlap_matches_all_permitted_subsets(
        x in 0..32usize, y in 0..32usize, n in 0..=4usize, m in 0..=4usize,
    ) {
        let (a, left) = layout(x, n);
        let (b, right) = layout(y, m);
        let expected = left.iter()
            .flat_map(|u| right.iter().map(move |v| lcp(u, v)))
            .max().unwrap();
        proptest::prop_assert_eq!(a.shared_prefix(&b), expected);
        proptest::prop_assert_eq!(b.shared_prefix(&a), expected);
    }
}

#[test]
fn nested_alternatives_have_a_tight_json_horizon_even_with_no_budget() {
    use anna::discriminate::{Format::Json, Horizon, horizon_with_budget};

    const A: S = S::any_of(&[S::INT, S::nullable(&S::nullable(&S::BOOL))]);
    const B: S = S::nullable(&S::any_of(&[S::one_of(&["null"]), S::record(&[])]));
    const C: S = S::any_of(&[B, S::BOOL]);
    for (left, right, common) in [
        (&A, &B, b"null".as_slice()),
        (&A, &C, b"false"),
        (&A, &S::one_of(&["null"]), b""),
    ] {
        for (x, y) in [(left, right), (right, left)] {
            assert!(Json(x).admits(common) && Json(y).admits(common));
            assert_eq!(x.shared_prefix(y), common.len());
            assert_eq!(
                horizon_with_budget(Json(x), Json(y), 0),
                Ok(Horizon::Finite(common.len()))
            );
        }
    }
}
