//! Sequence syntax: elaboration against an independent oracle, and its refusals.

use proptest::prelude::*;
use vav::{
    owned::{Operation, Pure, sequence},
    surface::{JoinError, Phase, Sequence},
};

const OWNER: &str = "::vav::owned::Owner";
const BOOL: &str = "::core::primitive::bool";

fn function(inputs: usize, body: &str) -> String {
    let parameters = (0..inputs)
        .map(|index| format!(", p{index}: {BOOL}"))
        .collect::<String>();
    format!("fn run(input: {OWNER}{parameters}) -> {OWNER} {{ {body} }}")
}

fn parse(text: &str) -> syn::Result<Sequence> {
    Sequence::parse(text.parse().expect("test text tokenizes"))
}

fn refusal(text: &str) -> String {
    match parse(text) {
        Ok(_) => panic!("admitted: {text}"),
        Err(error) => error.to_string(),
    }
}

fn captured(text: &str, values: &[bool]) -> sequence::Captured {
    let sequence = parse(text).unwrap_or_else(|error| panic!("{error}: {text}"));
    let invocations = sequence.source().tails.len() + 1;
    sequence
        .admit(invocations)
        .expect("elaborated sources share one context")
        .capture(values.to_vec())
        .expect("capture count matches the inputs")
}

fn select(source: &sequence::Captured, tail: usize, readout: bool) -> bool {
    source.tail(tail).expect("tail exists").select(&(), readout)
}

/// Every capture of `inputs` Boolean inputs; input `j` is bit `j` of the row.
fn captures(inputs: usize) -> impl Iterator<Item = Vec<bool>> {
    (0..1usize << inputs).map(move |row| (0..inputs).map(|input| (row >> input) & 1 == 1).collect())
}

/// The first call and, per tail, the operation and its selection at every capture and readout.
fn meaning(text: &str) -> (sequence::First, Vec<(Operation, Vec<bool>)>) {
    let sequence = parse(text).unwrap_or_else(|error| panic!("{error}: {text}"));
    let rows: Vec<sequence::Captured> = captures(sequence.inputs().len())
        .map(|values| captured(text, &values))
        .collect();
    let tails = sequence
        .source()
        .tails
        .iter()
        .enumerate()
        .map(|(index, tail)| {
            let table = rows
                .iter()
                .flat_map(|source| [false, true].map(|readout| select(source, index, readout)))
                .collect();
            (tail.operation(), table)
        })
        .collect();
    (sequence.source().first, tails)
}

#[test]
fn documented_program_elaborates_to_its_meaning() {
    let text =
        "fn run(input: ::vav::owned::Owner, a: ::core::primitive::bool) -> ::vav::owned::Owner {
        let x = input.append(a);
        let y = x.append(x.cursor_is_odd() && a);
        let z = y.refuse_after_append({
            let label = y.cursor_is_odd() || a;
            match [if is_first() { label } else { a }; if label { 3 } else { 0 }] {
                [] => false,
                [first, .., last] => first && !last,
            }
        });
        z
    }";
    let sequence = parse(text).unwrap();
    assert_eq!(sequence.input().as_str(), "input");
    assert_eq!(sequence.inputs().len(), 1);
    assert_eq!(sequence.inputs()[0].as_str(), "a");
    let bound: Vec<_> = (0..4)
        .map(|index| sequence.bound(index).map(|name| name.as_str().to_owned()))
        .collect();
    assert_eq!(
        bound,
        [Some("x".into()), Some("y".into()), Some("z".into()), None]
    );
    assert_eq!(sequence.bound(usize::MAX), None);

    let source = sequence.source();
    assert_eq!(source.parameters, 1);
    assert_eq!(source.first.operation, Operation::Append);
    assert_eq!(source.first.argument, Pure::Parameter(0));
    assert_eq!(source.tails[0].operation(), Operation::Append);
    assert_eq!(source.tails[1].operation(), Operation::RefuseAfterAppend);
    let lengths = |tail: usize| {
        let lengths = source.tails[tail]
            .template()
            .assignment()
            .declaration()
            .lengths();
        (lengths.when_false, lengths.when_true)
    };
    assert_eq!(lengths(0), (1, 1));
    assert_eq!(lengths(1), (0, 3));

    for a in [false, true] {
        let source = captured(text, &[a]);
        assert_eq!(source.first(), (Operation::Append, a));
        for odd in [false, true] {
            assert_eq!(select(&source, 0, odd), odd && a);
            // Three entries: `label` first, `a` last.
            let label = odd || a;
            assert_eq!(select(&source, 1, odd), label && !a);
        }
    }
}

#[test]
fn admission_keeps_the_callers_invocation_bound() {
    let text = function(0, "let x = input.append(true); let y = x.append(false); y");
    let Err(failure) = parse(&text).unwrap().admit(1) else {
        panic!("one invocation cannot hold two");
    };
    assert_eq!(
        failure.error(),
        sequence::AdmissionError::InvocationLimit {
            required: 2,
            limit: 1
        }
    );
    let (_, source) = failure.into_parts();
    assert_eq!(source.tails.len(), 1);
    assert!(parse(&text).unwrap().admit(2).is_ok());
    assert_eq!(parse(&text).unwrap().into_source().tails.len(), 1);
}

#[test]
fn named_admission_and_join_refusals_retain_the_original_phases() {
    let first = function(2, "let x = input.append(p0); let y = x.append(p1); y");
    let second = function(2, "let x = input.append(p1); let y = x.append(p0); y");
    let failure = parse(&first).unwrap().admit_named(1).unwrap_err();
    let (admission, first) = failure.into_parts();
    assert_eq!(
        admission,
        sequence::AdmissionError::InvocationLimit {
            required: 2,
            limit: 1
        }
    );
    assert_eq!(first.bound(1).unwrap().as_str(), "y");

    let first = first.admit_named(2).unwrap();
    let second = parse(&second).unwrap().admit_named(2).unwrap();
    let retained_bytes = |tail: &sequence::Tail| {
        tail.template()
            .assignment()
            .condition()
            .checked_bytes()
            .as_bytes()
            .as_ptr()
    };
    let first_tail = retained_bytes(&first.program().source().tails[0]);
    let second_tail = retained_bytes(&second.program().source().tails[0]);
    let failure = first.then(second, 3).unwrap_err();
    let (error, [first, second]) = failure.into_parts();
    assert!(matches!(
        error,
        JoinError::InvocationLimit {
            required: 4,
            limit: 3
        }
    ));
    let joined = first.then(second, 4).unwrap();
    let tails = &joined.program().source().tails;
    assert_eq!(tails.len(), 3);
    assert_eq!(retained_bytes(&tails[0]), first_tail);
    assert_eq!(retained_bytes(&tails[2]), second_tail);
    assert_eq!(joined.names().join(), 2);

    // The same function name, owner name and local index resolve in two scopes.
    let left = joined.names().stage(0).unwrap();
    let right = joined.names().stage(2).unwrap();
    assert_eq!(left.function(), right.function());
    assert_eq!(left.owner(), right.owner());
    assert_eq!(left.invocation(), right.invocation());
    assert_eq!((left.phase(), right.phase()), (Phase::First, Phase::Second));
    assert_eq!(joined.names().stage(4), None);
    assert_eq!(joined.names().stage(usize::MAX), None);

    let supplied = vec![true];
    let backing = supplied.as_ptr();
    let (error, joined, supplied) = joined.capture(supplied).unwrap_err().into_parts();
    assert_eq!(
        error,
        sequence::CaptureError {
            expected: 2,
            actual: 1
        }
    );
    assert_eq!(supplied.as_ptr(), backing);
    assert_eq!(joined.names().stage(2).unwrap().phase(), Phase::Second);
    assert!(joined.capture(vec![true, false]).is_ok());
}

// The join tail's condition is a literal or an input projection over a phase's
// inputs, at most seven. Every such condition must form a tail, which is why
// `JoinError` has no tail refusal.
#[test]
fn every_admitted_join_argument_forms_a_tail() {
    for inputs in 0..=7 {
        let arguments = ["true".to_owned(), "false".to_owned()]
            .into_iter()
            .chain((0..inputs).map(|index| format!("p{index}")));
        for argument in arguments {
            let first = function(inputs, "let x = input.append(true); x");
            let second = function(inputs, &format!("let x = input.append({argument}); x"));
            let first = parse(&first).unwrap().admit_named(1).unwrap();
            let second = parse(&second).unwrap().admit_named(1).unwrap();
            let joined = first
                .then(second, 2)
                .unwrap_or_else(|failure| panic!("{inputs} inputs, {argument}: {failure}"));
            assert_eq!(joined.program().source().tails.len(), 1);
            assert_eq!(joined.program().parameters(), inputs);
        }
    }
    assert_eq!(
        parse(&function(8, "let x = input.append(p0); x"))
            .err()
            .map(|error| error.to_string()),
        Some("at most eight parameters are admitted".to_owned()),
    );
}

#[test]
fn named_phases_require_the_same_boolean_declaration_in_order() {
    let first = function(2, "let x = input.append(p0); x");
    let second = function(2, "let x = input.append(p1); x");
    let reordered = second.replace(
        &format!("p0: {BOOL}, p1: {BOOL}"),
        &format!("p1: {BOOL}, p0: {BOOL}"),
    );
    let missing = function(1, "let x = input.append(p0); x");
    let rename = second.replace("p1", "other");
    for (text, index) in [(&reordered, 0), (&missing, 1), (&rename, 1)] {
        let first = parse(&first).unwrap().admit_named(1).unwrap();
        let second = parse(text).unwrap().admit_named(1).unwrap();
        let failure = first.then(second, 2).unwrap_err();
        assert!(
            matches!(failure.error(), JoinError::CaptureContext { index: mismatch } if *mismatch == index)
        );
        let (_, [first, second]) = failure.into_parts();
        assert_eq!(first.inputs().len(), 2);
        assert_eq!(second.inputs().len(), parse(text).unwrap().inputs().len());
    }

    let text = function(2, "let x = input.append(p1); x");
    let raw = text.replace("p1", "r#p1").replace("input", "prior");
    let first = parse(&text).unwrap().admit_named(1).unwrap();
    let second = parse(&raw).unwrap().admit_named(1).unwrap();
    let joined = first.then(second, 2).unwrap();
    assert_eq!(joined.names().inputs()[1].as_str(), "p1");
    assert_eq!(joined.names().input(Phase::First).as_str(), "input");
    assert_eq!(joined.names().input(Phase::Second).as_str(), "prior");
}

#[test]
fn named_phases_still_check_unreachable_tails_and_the_initial_pure_argument() {
    let unreachable = function(
        1,
        "let x = input.fault_after_append(false); let y = x.append(missing); y",
    );
    assert!(refusal(&unreachable).contains("`missing` is not in scope"));
    let first_argument = function(1, "let x = input.append(input.cursor_is_odd()); x");
    assert!(refusal(&first_argument).contains("no return exists to observe"));
}

#[test]
fn the_join_projects_the_last_of_seven_input_coordinates_without_readout() {
    let text = function(7, "let x = input.append(p6); x");
    for (second, expected) in [
        (text.clone(), true),
        (function(7, "let x = input.append(false); x"), false),
    ] {
        let first = parse(&text).unwrap().admit_named(1).unwrap();
        let second = parse(&second).unwrap().admit_named(1).unwrap();
        let joined = first.then(second, 2).unwrap();
        let (captured, _) = joined
            .capture(vec![false, false, false, false, false, false, true])
            .unwrap()
            .into_parts();
        assert_eq!(select(&captured, 0, false), expected);
        assert_eq!(select(&captured, 0, true), expected);
    }
    assert!(parse(&function(8, "let x = input.append(p7); x")).is_err());
    let pure = sequence::Program::admit(
        sequence::Source {
            parameters: 8,
            first: sequence::First {
                operation: Operation::Append,
                argument: Pure::Parameter(7),
            },
            tails: vec![],
        },
        1,
    )
    .unwrap();
    assert_eq!(pure.parameters(), 8);
}

#[test]
fn seven_inputs_and_first_literals_are_admitted() {
    let text = function(7, "let x = input.fault_after_append((false)); x");
    let sequence = parse(&text).unwrap();
    assert_eq!(sequence.source().parameters, 7);
    assert_eq!(
        sequence.source().first.operation,
        Operation::FaultAfterAppend
    );
    assert_eq!(sequence.source().first.argument, Pure::Constant(false));
    let text = function(7, "let x = input.append(p6); let y = x.append(p6 || p0); y");
    let source = captured(&text, &[false; 7]);
    assert_eq!(source.first(), (Operation::Append, false));
    assert!(!select(&source, 0, true));
}

#[test]
fn binders_are_normalized_identities() {
    // Raw and plain spellings name one binder.
    let text = format!(
        "fn run(r#input: {OWNER}, r#a: {BOOL}) -> {OWNER} {{ let r#x = input.append(a); x }}"
    );
    let sequence = parse(&text).unwrap();
    assert_eq!(sequence.input().as_str(), "input");
    assert_eq!(sequence.bound(0).unwrap().as_str(), "x");
    assert_eq!(sequence.source().first.argument, Pure::Parameter(0));
}

#[test]
fn raw_method_names_are_refused_while_raw_binders_normalize() {
    // Pinned as found: operations, the readout and position tests compare spellings.
    let tail = |argument: &str| {
        function(
            1,
            &format!("let x = input.append(p0); let y = x.append({argument}); y"),
        )
    };
    let record = |entry: &str| {
        tail(&format!(
            "match [{entry}; 2] {{ [] => false, [first, .., _] => first }}"
        ))
    };
    for (plain, raw, expected) in [
        (
            function(0, "let x = input.append(true); x"),
            function(0, "let x = input.r#append(true); x"),
            "expected append, refuse_after_append or fault_after_append",
        ),
        (
            tail("x.cursor_is_odd()"),
            tail("x.r#cursor_is_odd()"),
            "unsupported Boolean expression",
        ),
        (
            record("is_first()"),
            record("r#is_first()"),
            "unsupported Boolean expression",
        ),
    ] {
        assert!(parse(&plain).is_ok(), "{plain}");
        let actual = refusal(&raw);
        assert!(
            actual.contains(expected),
            "{raw}\n  refused with `{actual}`, expected `{expected}`"
        );
    }
}

#[test]
fn visibility_and_const_are_accepted_and_ignored() {
    // Pinned as found: neither the item's visibility nor its constness is read.
    let plain = function(
        2,
        "let x = input.append(p1); let y = x.refuse_after_append(x.cursor_is_odd() || !p0); y",
    );
    let names = |text: &str| {
        let sequence = parse(text).unwrap_or_else(|error| panic!("{error}: {text}"));
        let owners: Vec<_> = (0..3).map(|index| sequence.bound(index).cloned()).collect();
        (sequence.input().clone(), sequence.inputs().to_vec(), owners)
    };
    for qualifier in ["pub", "pub(crate)", "const", "pub const"] {
        let text = format!("{qualifier} {plain}");
        assert_eq!(names(&text), names(&plain), "{text}");
        assert_eq!(meaning(&text), meaning(&plain), "{text}");
    }
}

#[test]
fn record_forms_share_one_meaning() {
    // Unlabeled constant length: the label is unobserved and false.
    let constant = function(
        1,
        "let x = input.append(true);
         let y = x.append(match [if is_last() { p0 } else { !p0 }; 2] {
             [first, .., last] => first || last,
             [] => true,
         });
         y",
    );
    // Unlabeled branch: the condition is the label, unnamed.
    let branch = function(
        1,
        "let x = input.append(true);
         let y = x.append(match [p0; if x.cursor_is_odd() { 1 } else { 0usize }] {
             [] => true,
             [_, .., last] => !last,
         });
         y",
    );
    // Labeled constant length: the label stays observable by the entry.
    let labeled = function(
        1,
        "let x = input.append(true);
         let y = x.append({ let odd = x.cursor_is_odd(); match [odd && is_first(); 2] {
             [] => false,
             [first, .., last] => first && !last,
         } });
         y",
    );
    for p0 in [false, true] {
        for odd in [false, true] {
            // Entries `[!p0, p0]`.
            assert!(select(&captured(&constant, &[p0]), 0, odd));
            let expected = if odd { !p0 } else { true };
            assert_eq!(select(&captured(&branch, &[p0]), 0, odd), expected);
            // Entries `[odd, false]`.
            assert_eq!(select(&captured(&labeled, &[p0]), 0, odd), odd);
        }
    }
}

#[test]
fn length_literals_are_read_by_value_in_any_radix() {
    // Pinned as found: syn reads the value, so prefixes, separators and the suffix agree.
    let text = |length: &str| {
        function(
            0,
            &format!(
                "let x = input.append(true);
                 let y = x.append({{ let label = x.cursor_is_odd(); match [is_last(); {length}] {{
                     [] => false,
                     [first, .., last] => !first && last,
                 }} }});
                 y"
            ),
        )
    };
    for (length, when_false, when_true) in [
        ("0x2", 2, 2),
        ("1_0", 10, 10),
        ("0b1_1", 3, 3),
        ("0o7usize", 7, 7),
        ("if label { 1_0 } else { 0x0 }", 0, 10),
    ] {
        let text = text(length);
        let sequence = parse(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
        let lengths = sequence.source().tails[0]
            .template()
            .assignment()
            .declaration()
            .lengths();
        assert_eq!(
            (lengths.when_false, lengths.when_true),
            (when_false, when_true)
        );
        // Only a record of two or more entries has a last entry that is not its first.
        let source = captured(&text, &[]);
        for (readout, entries) in [(false, when_false), (true, when_true)] {
            assert_eq!(select(&source, 0, readout), entries >= 2, "{length}");
        }
    }
}

#[test]
fn lexical_rules_are_refused_at_elaboration() {
    let tails = |argument: &str| {
        function(
            1,
            &format!(
                "let x = input.append(p0); let y = x.append(p0); let z = y.append({argument}); z"
            ),
        )
    };
    let record = |entry: &str, length: &str, arms: &str| {
        tails(&format!("match [{entry}; {length}] {{ {arms} }}"))
    };
    let arms = "[] => false, [first, .., last] => first";
    for (text, expected) in [
        // Signature.
        (
            format!("fn run(a: {BOOL}) -> {OWNER} {{ a }}"),
            "first parameter is the exclusive",
        ),
        (
            format!("fn run(mut input: {OWNER}) -> {OWNER} {{ let x = input.append(true); x }}"),
            "first parameter is the exclusive",
        ),
        (
            format!("fn run(input: Owner) -> {OWNER} {{ let x = input.append(true); x }}"),
            "first parameter is the exclusive",
        ),
        (
            format!("fn run(input: {OWNER}) {{ let x = input.append(true); x }}"),
            "expected the return type",
        ),
        (
            format!("fn run(input: {OWNER}, a: bool) -> {OWNER} {{ let x = input.append(a); x }}"),
            "::core::primitive::bool",
        ),
        (
            format!(
                "fn run(input: {OWNER}, other: {OWNER}) -> {OWNER} {{ let x = input.append(true); x }}"
            ),
            "::core::primitive::bool",
        ),
        (
            format!("#[inline] {}", function(0, "let x = input.append(true); x")),
            "only documentation attributes",
        ),
        (
            function(8, "let x = input.append(true); x"),
            "at most eight",
        ),
        // Statements and owners.
        (function(0, ""), "invocations followed by the final owner"),
        (function(0, "input"), "at least one invocation"),
        (
            function(0, "let x = input.append(true);"),
            "returns its final owner `x`",
        ),
        (
            function(0, "let x = input.append(true); input"),
            "returns its final owner `x`",
        ),
        (
            function(
                0,
                "let x = input.append(true); let y = input.append(true); y",
            ),
            "`input` was consumed by an earlier invocation; the live owner is `x`",
        ),
        (
            function(1, "let x = p0.append(true); x"),
            "`p0` is not an owner; the live owner is `input`",
        ),
        (
            function(0, "let x = input.append(true); let x = x.append(true); x"),
            "`x` is already bound",
        ),
        (
            function(1, "let p0 = input.append(true); p0"),
            "`p0` is already bound",
        ),
        (
            function(0, "let mut x = input.append(true); x"),
            "plain immutable binder",
        ),
        (
            function(0, "let x: T = input.append(true); x"),
            "plain immutable binder",
        ),
        (
            function(0, "let x = input.write(true); x"),
            "expected append, refuse_after_append or fault_after_append",
        ),
        (
            function(0, "let x = input.append(); x"),
            "exactly one Boolean argument",
        ),
        (
            function(0, "let x = input.append(true, false); x"),
            "exactly one Boolean argument",
        ),
        (
            function(0, "let x = append(input, true); x"),
            "expected `let owner = owner.operation(argument);`",
        ),
        (
            function(0, "input.append(true); input"),
            "expected `let owner = owner.operation(argument);`",
        ),
        // The first argument is Cartesian.
        (
            function(1, "let x = input.append(p0 && p0); x"),
            "first argument is a Boolean literal or input",
        ),
        (
            function(0, "let x = input.append(input.cursor_is_odd()); x"),
            "first argument is a Boolean literal or input",
        ),
        // A tail observes only the return it consumes; the refusal names the equal readout.
        (
            tails("x.cursor_is_odd()"),
            "`x` is not the consumed owner `y`",
        ),
        (
            tails("x.cursor_is_odd()"),
            "here `x.cursor_is_odd()` equals `!y.cursor_is_odd()`",
        ),
        (
            tails("input.cursor_is_odd()"),
            "`input` is not the consumed owner `y`",
        ),
        (
            tails("input.cursor_is_odd()"),
            "here `input.cursor_is_odd()` equals `y.cursor_is_odd()`",
        ),
        (tails("z.cursor_is_odd()"), "`z` is not in scope"),
        (tails("y"), "owner `y` is not a Boolean value"),
        (tails("q"), "`q` is not in scope"),
        (
            tails("y.cursor_is_odd(p0)"),
            "unsupported Boolean expression",
        ),
        (tails("y.length()"), "unsupported Boolean expression"),
        (
            tails("is_first()"),
            "position tests belong to a record entry",
        ),
        (tails("p0 & p0"), "only && and || are admitted"),
        (
            tails("{ let l = p0; l }"),
            "labeled block ends in a record match",
        ),
        (
            tails("{ let a = p0; let b = p0; a }"),
            "expected a Boolean argument, a record match",
        ),
        // Records.
        (
            tails("match p0 { [] => false, [first, .., last] => first }"),
            "expected the record `[entry; length]`",
        ),
        (
            record("y.cursor_is_odd()", "1", arms),
            "the readout is observed once, by the record label",
        ),
        (record("p0", "p0", arms), "expected a length literal"),
        (record("p0", "1u8", arms), "expected a length literal"),
        (
            record("p0", "if p0 { 1 } else if p0 { 2 } else { 3 }", arms),
            "expected a length literal",
        ),
        (
            record("p0", "if p0 { 1 }", arms),
            "expected a length literal",
        ),
        (
            record("p0", "99999999999999999999999999", arms),
            "number too large",
        ),
        (
            record("is_first(p0)", "1", arms),
            "unsupported Boolean expression",
        ),
        (record("p0", "1", "[] => false"), "expected the arms"),
        (
            record("p0", "1", "[] => false, [] => true"),
            "expected the arms",
        ),
        (
            record("p0", "1", "[] => false, [first, last] => first"),
            "expected the arms",
        ),
        (
            record("p0", "1", "[] => false, _ => true"),
            "expected the arms",
        ),
        (
            record("p0", "1", "[] => p0, [first, .., last] => first"),
            "the empty case is a Boolean literal",
        ),
        (
            record("p0", "1", "[] => false, [first, .., last] if first => last"),
            "guards are not admitted",
        ),
        (
            record("p0", "1", "[] => false, [first, .., last] => first && p0"),
            "a consumer reads only its two entries; use `p0` in the entry",
        ),
        (
            record(
                "p0",
                "1",
                "[] => false, [first, .., last] => y.cursor_is_odd()",
            ),
            "a consumer reads only its two entries",
        ),
        (
            record("p0", "1", "[] => false, [first, .., last] => first || y"),
            "a consumer reads only its two entries",
        ),
        (
            record("p0", "1", "[] => false, [first, .., last] => is_last()"),
            "a consumer reads only its two entries",
        ),
        (
            record("p0", "1", "[] => false, [first, .., last] => q"),
            "`q` is not in scope",
        ),
        (
            record("p0", "1", "[] => false, [first, .., first] => first"),
            "`first` is already bound",
        ),
        (
            record("p0", "1", "[] => false, [p0, .., last] => last"),
            "`p0` is already bound",
        ),
        (
            record("p0", "1", "[] => false, [ref first, .., last] => last"),
            "plain immutable binder",
        ),
        (
            tails(&format!(
                "{{ let l = p0; match [l; if p0 {{ 1 }} else {{ 0 }}] {{ {arms} }} }}"
            )),
            "the record length branches on its label `l`",
        ),
        (
            tails(&format!("{{ let y = p0; match [y; 1] {{ {arms} }} }}")),
            "`y` is already bound",
        ),
        (
            tails("{ let l = p0; match [l; 1] { [] => false, [l, .., last] => last } }"),
            "`l` is already bound",
        ),
        (
            tails("{ let l = p0; match [l; 1] { [] => false, [first, .., last] => l } }"),
            "a consumer reads only its two entries; use `l` in the entry",
        ),
        (
            tails(&format!("{{ let l; match [p0; 1] {{ {arms} }} }}")),
            "expected `let label = condition;`",
        ),
        (
            tails(&format!("match #[cold] [p0; 1] {{ {arms} }}")),
            "expression attributes are not admitted",
        ),
        (
            record("#[cold] is_first()", "1", arms),
            "expression attributes are not admitted",
        ),
    ] {
        let actual = refusal(&text);
        assert!(
            actual.contains(expected),
            "{text}\n  refused with `{actual}`, expected `{expected}`"
        );
    }
}

#[test]
fn the_refused_readout_is_the_one_the_refusal_names() {
    // Three appends after the first; the last tail may name only `o2`.
    let text = |argument: &str| {
        function(
            0,
            &format!(
                "let o0 = input.append(true); let o1 = o0.append(true);
                 let o2 = o1.append(true); let o3 = o2.append({argument}); o3"
            ),
        )
    };
    // The cursor `o2` returned is three past the start; `o1` two, `o0` one, `input` none.
    for (earlier, equal) in [
        ("o1", "!o2.cursor_is_odd()"),
        ("o0", "o2.cursor_is_odd()"),
        ("input", "!o2.cursor_is_odd()"),
    ] {
        let message = refusal(&text(&format!("{earlier}.cursor_is_odd()")));
        assert!(
            message.contains(&format!(
                "here `{earlier}.cursor_is_odd()` equals `{equal}`"
            )),
            "{message}"
        );
        // The named expression is admitted and selects the earlier parity.
        let source = captured(&text(equal), &[]);
        let distance = match earlier {
            "o1" => 1,
            "o0" => 2,
            _ => 3,
        };
        for odd in [false, true] {
            // `odd` is the parity `o2` returned; the earlier cursor is `distance` behind.
            assert_eq!(select(&source, 2, odd), odd ^ (distance % 2 == 1));
        }
    }
}

#[test]
fn entry_budgets_are_the_record_budgets() {
    // Each `!` over a position test adds one branch level; 31 fit under the leaf.
    let entry = |negations: usize| format!("{}is_first()", "!".repeat(negations));
    let text = |negations: usize| {
        function(
            0,
            &format!(
                "let x = input.append(true);
                 let y = x.append(match [{}; 1] {{ [] => false, [first, .., _] => first }});
                 y",
                entry(negations)
            ),
        )
    };
    let source = captured(&text(31), &[]);
    // An odd number of negations at the only position.
    assert!(!select(&source, 0, false));
    assert!(refusal(&text(32)).contains("exceeds depth 32"));
}

/// Independent reading of the statement token budget.
#[derive(Default)]
struct Measure {
    tokens: usize,
    depth: usize,
    operators: usize,
    worst: usize,
}

/// Where a token list lies: the item's own list or an invisible group in it,
/// directly in a brace group there with the count at its brace, or elsewhere.
#[derive(Clone, Copy)]
enum Scope {
    Item,
    Block(usize),
    Nested,
}

impl Measure {
    fn of(text: &str) -> Self {
        let mut measure = Self::default();
        measure.visit(
            text.parse().expect("test text tokenizes"),
            0,
            false,
            Scope::Item,
        );
        measure
    }

    /// A keyword other than a path segment or literal: syn refuses it as an
    /// identifier, or the Reference lists it as weak or as reserved in 2024.
    fn keyword(word: &str) -> bool {
        let leaf = matches!(
            word,
            "_" | "self" | "Self" | "crate" | "super" | "true" | "false"
        );
        let unlisted = matches!(word, "gen" | "macro_rules" | "raw" | "safe" | "union");
        !leaf && (unlisted || syn::parse_str::<syn::Ident>(word).is_err())
    }

    fn visit(
        &mut self,
        stream: proc_macro2::TokenStream,
        depth: usize,
        mut in_use: bool,
        scope: Scope,
    ) {
        use proc_macro2::{Delimiter, TokenTree};
        let (mut after_group, mut after_use) = (false, false);
        for token in stream {
            // A parenthesis or bracket group after a group links a call or index chain.
            let link = after_group
                && matches!(&token, TokenTree::Group(group)
                    if matches!(group.delimiter(), Delimiter::Parenthesis | Delimiter::Bracket));
            after_group = matches!(token, TokenTree::Group(_));
            // `use<..>` is a capture bound, not a `use` declaration.
            match &token {
                TokenTree::Ident(ident) if ident == "use" => in_use = true,
                TokenTree::Punct(punct)
                    if punct.as_char() == ';' || punct.as_char() == '<' && after_use =>
                {
                    in_use = false;
                }
                _ => {}
            }
            after_use = matches!(&token, TokenTree::Ident(ident) if ident == "use");
            self.tokens += 1;
            self.depth = self.depth.max(depth);
            self.operators += usize::from(match &token {
                // A `use` path parses once per segment.
                TokenTree::Punct(punct) => match punct.as_char() {
                    ':' => in_use,
                    ',' | '#' => false,
                    _ => true,
                },
                TokenTree::Ident(ident) => Self::keyword(&ident.to_string()),
                TokenTree::Group(_) => link,
                TokenTree::Literal(_) => false,
            });
            self.worst = self.worst.max(self.operators);
            match token {
                // A statement's `;` returns the count to its value at the block's brace.
                TokenTree::Punct(punct) if punct.as_char() == ';' => {
                    if let Scope::Block(floor) = scope {
                        self.operators = floor;
                    }
                }
                TokenTree::Group(group) => {
                    let inner = match (scope, group.delimiter()) {
                        (Scope::Item, Delimiter::None) => Scope::Item,
                        (Scope::Item, Delimiter::Brace) => Scope::Block(self.operators),
                        _ => Scope::Nested,
                    };
                    self.visit(group.stream(), depth + 1, in_use, inner);
                }
                _ => {}
            }
        }
    }

    fn fits(&self) -> bool {
        self.tokens <= 1024 && self.depth <= 32 && self.worst <= 64
    }
}

/// A conjunction of `operators + 1` inputs with logarithmic nesting.
fn balanced(operators: usize) -> String {
    if operators == 0 {
        return "p0".into();
    }
    let left = (operators - 1) / 2;
    format!("({} && {})", balanced(left), balanced(operators - 1 - left))
}

#[test]
fn operator_allowance_is_per_statement() {
    // `fn` and `->` precede the body; `let`, `=`, `.`, `!`, `;` and twenty-eight
    // `&&` are the other 61 of 64 operator tokens.
    let statement = |index: usize, extra: &str| {
        format!(
            "let o{} = o{index}.append({extra}!{});",
            index + 1,
            balanced(28)
        )
    };
    let text = |tails: usize, extra: &str| {
        let mut body = String::from("let o0 = input.append(p0);");
        for index in 0..tails {
            body.push_str(&statement(
                index,
                if index + 1 == tails { extra } else { "" },
            ));
        }
        body.push_str(&format!("o{tails}"));
        function(1, &body)
    };
    let full = text(6, "");
    let measure = Measure::of(&full);
    assert_eq!(measure.worst, 64);
    assert!(measure.fits() && measure.tokens > 700);
    let source = captured(&full, &[false]);
    assert!((0..6).all(|tail| select(&source, tail, false)));

    let excess = text(6, "!");
    assert_eq!(Measure::of(&excess).worst, 65);
    assert!(refusal(&excess).contains("64 operator/branch tokens"));
    // A single Boolean function has no operator allowance, only its depth.
    let whole = format!("fn value(p0: {BOOL}) -> {BOOL} {{ {} }}", balanced(32));
    assert!(vav::boolean::Program::parse(whole.parse().unwrap()).is_ok());
    assert!(refusal(&text(9, "")).contains("1024 tokens"));
}

#[test]
fn a_forwarded_body_keeps_the_per_statement_allowance() {
    use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
    // Each statement is four operator tokens: `let`, `=`, `.` and `;`.
    let mut body = String::from("let o0 = input.append(p0);");
    for index in 0..15 {
        body.push_str(&format!("let o{} = o{index}.append(p0);", index + 1));
    }
    body.push_str("o15");
    let text = function(1, &body);
    assert!(Measure::of(&text).fits());
    let direct = text.parse::<TokenStream>().unwrap();
    // A forwarding macro wraps the body in an invisible group.
    let forwarded = direct
        .clone()
        .into_iter()
        .map(|token| match token {
            TokenTree::Group(body) if body.delimiter() == Delimiter::Brace => {
                TokenTree::Group(Group::new(Delimiter::None, TokenTree::Group(body).into()))
            }
            token => token,
        })
        .collect::<TokenStream>();
    assert!(Sequence::parse(direct).is_ok());
    assert!(Sequence::parse(forwarded).is_ok());
}

#[test]
fn a_label_statement_shares_its_record_arguments_allowance() {
    // A p0 formula of `operators` tokens: each `&&` is two, an odd count adds one `!`.
    let side =
        |operators: usize| format!("{}{}", "!".repeat(operators % 2), balanced(operators / 2));
    // The label's `;` lies three groups deep, so the count runs on to the statement's `;`.
    let text = |label: usize, entry: usize| {
        function(
            1,
            &format!(
                "let x = input.append(p0);
                 let y = x.append({{ let label = {}; match [{}; 1] {{
                     [] => false,
                     [first, .., last] => first,
                 }} }});
                 y",
                side(label),
                side(entry)
            ),
        )
    };
    // Nine tokens precede the label's (`fn`, `->`, `let`, `=`, `.`, `let`, `=`, its `;`);
    // `match` precedes the entry and eight follow it (`;`, `=>`, `..`, `=>`, the
    // statement's `;`).
    for total in [63, 64, 65] {
        for before in [9, 30, 54] {
            let entry = total - before - 9;
            let text = text(before - 9, entry);
            assert_eq!(Measure::of(&text).worst, total, "{text}");
            if total > 64 {
                // Either side alone fits; only a restart at the label would admit it.
                let actual = refusal(&text);
                assert!(
                    actual.contains("64 operator/branch tokens"),
                    "{actual}: {text}"
                );
                continue;
            }
            for p0 in [false, true] {
                let source = captured(&text, &[p0]);
                for readout in [false, true] {
                    assert_eq!(select(&source, 0, readout), p0 ^ (entry % 2 == 1), "{text}");
                }
            }
        }
    }
}

/// Independent Boolean syntax over numbered slots.
#[derive(Clone, Debug)]
enum Formula {
    Literal(bool),
    Slot(usize),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    If(Box<Formula>, Box<Formula>, Box<Formula>),
    /// Entry-only position tests.
    First,
    Last,
}

/// The position of an entry within its record.
#[derive(Clone, Copy)]
struct At {
    index: usize,
    length: usize,
}

/// How a formula is parenthesized; both spellings denote the same tree.
#[derive(Clone, Copy, Debug)]
enum Parens {
    /// Every `!` operand and every `&&` and `||` is parenthesized.
    Full,
    /// Only where Rust precedence requires it.
    Minimal,
}

fn parens() -> impl Strategy<Value = Parens> {
    prop_oneof![Just(Parens::Full), Just(Parens::Minimal)]
}

impl Formula {
    fn render(&self, slots: &[String], parens: Parens) -> String {
        match parens {
            Parens::Full => self.full(slots),
            Parens::Minimal => self.minimal(slots),
        }
    }

    fn full(&self, slots: &[String]) -> String {
        match self {
            Self::Literal(value) => value.to_string(),
            Self::Slot(slot) => slots[*slot].clone(),
            Self::Not(inner) => format!("!({})", inner.full(slots)),
            Self::And(left, right) => format!("({} && {})", left.full(slots), right.full(slots)),
            Self::Or(left, right) => format!("({} || {})", left.full(slots), right.full(slots)),
            Self::If(condition, yes, no) => format!(
                "if {} {{ {} }} else {{ {} }}",
                condition.full(slots),
                yes.full(slots),
                no.full(slots)
            ),
            Self::First => "is_first()".into(),
            Self::Last => "is_last()".into(),
        }
    }

    /// Rust binds `!` tighter than `&&`, and `&&` tighter than `||`.
    fn precedence(&self) -> u8 {
        match self {
            Self::Or(..) => 1,
            Self::And(..) => 2,
            Self::Not(_) => 3,
            _ => 4,
        }
    }

    fn minimal(&self, slots: &[String]) -> String {
        match self {
            Self::Not(inner) => format!("!{}", inner.operand(slots, 3)),
            // Both operators associate to the left: an equal right operand is grouped.
            Self::And(left, right) => {
                format!("{} && {}", left.leading(slots, 2), right.operand(slots, 3))
            }
            Self::Or(left, right) => {
                format!("{} || {}", left.leading(slots, 1), right.operand(slots, 2))
            }
            Self::If(condition, yes, no) => format!(
                "if {} {{ {} }} else {{ {} }}",
                condition.minimal(slots),
                yes.minimal(slots),
                no.minimal(slots)
            ),
            leaf => leaf.full(slots),
        }
    }

    /// An operand, grouped only when it binds looser than its position requires.
    fn operand(&self, slots: &[String], required: u8) -> String {
        if self.precedence() < required {
            format!("({})", self.minimal(slots))
        } else {
            self.minimal(slots)
        }
    }

    /// A left operand. A leading `if` would end an arm body or a block statement.
    fn leading(&self, slots: &[String], required: u8) -> String {
        match self {
            Self::If(..) => format!("({})", self.minimal(slots)),
            _ => self.operand(slots, required),
        }
    }

    fn evaluate(&self, slots: &[bool], at: At) -> bool {
        match self {
            Self::Literal(value) => *value,
            Self::Slot(slot) => slots[*slot],
            Self::Not(inner) => !inner.evaluate(slots, at),
            Self::And(left, right) => left.evaluate(slots, at) && right.evaluate(slots, at),
            Self::Or(left, right) => left.evaluate(slots, at) || right.evaluate(slots, at),
            Self::If(condition, yes, no) => {
                if condition.evaluate(slots, at) {
                    yes.evaluate(slots, at)
                } else {
                    no.evaluate(slots, at)
                }
            }
            Self::First => at.index == 0,
            Self::Last => at.index + 1 == at.length,
        }
    }
}

const NOWHERE: At = At {
    index: 0,
    length: 0,
};

fn formula(slots: usize, positions: bool) -> BoxedStrategy<Formula> {
    let mut leaves = vec![any::<bool>().prop_map(Formula::Literal).boxed()];
    if slots > 0 {
        leaves.push((0..slots).prop_map(Formula::Slot).boxed());
    }
    if positions {
        leaves.push(Just(Formula::First).boxed());
        leaves.push(Just(Formula::Last).boxed());
    }
    proptest::strategy::Union::new(leaves)
        .prop_recursive(3, 12, 3, |inner| {
            prop_oneof![
                inner
                    .clone()
                    .prop_map(|formula| Formula::Not(Box::new(formula))),
                (inner.clone(), inner.clone())
                    .prop_map(|(left, right)| Formula::And(Box::new(left), Box::new(right))),
                (inner.clone(), inner.clone())
                    .prop_map(|(left, right)| Formula::Or(Box::new(left), Box::new(right))),
                (inner.clone(), inner.clone(), inner).prop_map(|(condition, yes, no)| {
                    Formula::If(Box::new(condition), Box::new(yes), Box::new(no))
                }),
            ]
        })
        .boxed()
}

/// One tail in each surface form, with slot conventions fixed by the form.
#[derive(Clone, Debug)]
enum Argument {
    /// Slots: readout, then inputs.
    Direct(Formula),
    Record {
        /// Slots: readout, then inputs. Absent with a constant length only.
        condition: Option<Formula>,
        /// Whether the entry can name the label.
        labeled: bool,
        /// Slots: label when labeled, then inputs.
        entry: Formula,
        when_false: usize,
        when_true: usize,
        empty: bool,
        /// Slots: first, last.
        consumer: Formula,
        /// Arm order in the text.
        empty_first: bool,
    },
}

fn argument(inputs: usize) -> BoxedStrategy<Argument> {
    let record = (any::<bool>(), any::<bool>()).prop_flat_map(move |(labeled, conditional)| {
        (
            formula(inputs + 1, false),
            formula(inputs + usize::from(labeled), true),
            0usize..4,
            0usize..4,
            any::<bool>(),
            formula(2, false),
            any::<bool>(),
        )
            .prop_map(
                move |(condition, entry, when_false, when_true, empty, consumer, empty_first)| {
                    // An unlabeled condition appears only as the length's branch.
                    let conditional = conditional && when_false != when_true;
                    Argument::Record {
                        condition: (labeled || conditional).then_some(condition),
                        labeled,
                        entry,
                        when_false,
                        when_true: if conditional { when_true } else { when_false },
                        empty,
                        consumer,
                        empty_first,
                    }
                },
            )
    });
    prop_oneof![
        formula(inputs + 1, false).prop_map(Argument::Direct),
        record
    ]
    .boxed()
}

impl Argument {
    fn render(&self, owner: &str, inputs: &[String], parens: Parens) -> String {
        let observed: Vec<String> = core::iter::once(format!("{owner}.cursor_is_odd()"))
            .chain(inputs.iter().cloned())
            .collect();
        match self {
            Self::Direct(formula) => formula.render(&observed, parens),
            Self::Record {
                condition,
                labeled,
                entry,
                when_false,
                when_true,
                empty,
                consumer,
                empty_first,
            } => {
                let entry_slots: Vec<String> = labeled
                    .then(|| "label".to_owned())
                    .into_iter()
                    .chain(inputs.iter().cloned())
                    .collect();
                let condition = condition
                    .as_ref()
                    .map(|formula| formula.render(&observed, parens));
                let length = match (&condition, when_false == when_true) {
                    (_, true) | (None, _) => when_false.to_string(),
                    (Some(_), false) if *labeled => {
                        format!("if label {{ {when_true} }} else {{ {when_false} }}")
                    }
                    (Some(condition), false) => {
                        format!("if {condition} {{ {when_true} }} else {{ {when_false} }}")
                    }
                };
                let nonempty = format!(
                    "[head, .., last] => {}",
                    consumer.render(&["head".into(), "last".into()], parens)
                );
                let arms = if *empty_first {
                    format!("[] => {empty}, {nonempty}")
                } else {
                    format!("{nonempty}, [] => {empty}")
                };
                let matched = format!(
                    "match [{}; {length}] {{ {arms} }}",
                    entry.render(&entry_slots, parens)
                );
                match (labeled, condition) {
                    (true, Some(condition)) => format!("{{ let label = {condition}; {matched} }}"),
                    _ => matched,
                }
            }
        }
    }

    /// The Boolean this tail supplies to its operation.
    fn select(&self, readout: bool, inputs: &[bool]) -> bool {
        let observed: Vec<bool> = core::iter::once(readout)
            .chain(inputs.iter().copied())
            .collect();
        match self {
            Self::Direct(formula) => formula.evaluate(&observed, NOWHERE),
            Self::Record {
                condition,
                labeled,
                entry,
                when_false,
                when_true,
                empty,
                consumer,
                ..
            } => {
                let label = condition
                    .as_ref()
                    .is_some_and(|formula| formula.evaluate(&observed, NOWHERE));
                let length = if label { *when_true } else { *when_false };
                if length == 0 {
                    return *empty;
                }
                let slots: Vec<bool> = labeled
                    .then_some(label)
                    .into_iter()
                    .chain(inputs.iter().copied())
                    .collect();
                let at = |index| entry.evaluate(&slots, At { index, length });
                consumer.evaluate(&[at(0), at(length - 1)], NOWHERE)
            }
        }
    }
}

fn program() -> impl Strategy<Value = (usize, Vec<(Argument, Parens)>)> {
    (0usize..=3).prop_flat_map(|inputs| {
        (
            Just(inputs),
            proptest::collection::vec((argument(inputs), parens()), 0..4),
        )
    })
}

#[test]
fn minimal_parentheses_follow_rust_precedence() {
    use Formula::{And, First, If, Last, Not, Or, Slot};
    let slot = |index| Box::new(Slot(index));
    let slots = ["a", "b", "c"].map(String::from);
    for (formula, full, minimal) in [
        (
            Or(Box::new(And(slot(0), slot(1))), slot(2)),
            "((a && b) || c)",
            "a && b || c",
        ),
        (
            And(slot(0), Box::new(Or(slot(1), slot(2)))),
            "(a && (b || c))",
            "a && (b || c)",
        ),
        (
            And(Box::new(Or(slot(0), slot(1))), slot(2)),
            "((a || b) && c)",
            "(a || b) && c",
        ),
        (
            Or(slot(0), Box::new(Or(slot(1), slot(2)))),
            "(a || (b || c))",
            "a || (b || c)",
        ),
        (
            And(Box::new(And(slot(0), slot(1))), slot(2)),
            "((a && b) && c)",
            "a && b && c",
        ),
        (
            And(Box::new(Not(slot(0))), slot(1)),
            "(!(a) && b)",
            "!a && b",
        ),
        (
            Not(Box::new(And(slot(0), slot(1)))),
            "!((a && b))",
            "!(a && b)",
        ),
        (
            Or(Box::new(Not(Box::new(First))), Box::new(Last)),
            "(!(is_first()) || is_last())",
            "!is_first() || is_last()",
        ),
        (
            And(Box::new(If(slot(0), slot(1), slot(2))), slot(0)),
            "(if a { b } else { c } && a)",
            "(if a { b } else { c }) && a",
        ),
    ] {
        assert_eq!(formula.render(&slots, Parens::Full), full);
        assert_eq!(formula.render(&slots, Parens::Minimal), minimal);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(192))]

    #[test]
    fn elaboration_agrees_with_the_surface_meaning((inputs, arguments) in program()) {
        let names: Vec<String> = (0..inputs).map(|index| format!("p{index}")).collect();
        let mut body = String::from("let o0 = input.append(true);\n");
        for (index, (argument, parens)) in arguments.iter().enumerate() {
            let owner = format!("o{index}");
            body.push_str(&format!(
                "let o{} = {owner}.append({});\n",
                index + 1,
                argument.render(&owner, &names, *parens)
            ));
        }
        body.push_str(&format!("o{}", arguments.len()));
        let text = function(inputs, &body);

        if !Measure::of(&text).fits() {
            prop_assert!(refusal(&text).contains("syntax exceeds"), "{}", text);
            return Ok(());
        }
        let sequence = parse(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
        prop_assert_eq!(sequence.source().tails.len(), arguments.len());
        for index in 0..=arguments.len() {
            let expected = format!("o{index}");
            prop_assert_eq!(sequence.bound(index).map(|name| name.as_str()), Some(expected.as_str()));
        }
        // A misresolved name can agree with the meaning at one capture and differ at another.
        for values in captures(inputs) {
            let source = captured(&text, &values);
            for (index, (argument, _)) in arguments.iter().enumerate() {
                for readout in [false, true] {
                    prop_assert_eq!(
                        select(&source, index, readout),
                        argument.select(readout, &values),
                        "tail {} at readout {} and capture {:?}: {}", index, readout, values, text
                    );
                }
            }
        }
    }

    #[test]
    fn arbitrary_token_trees_are_refused_or_admitted_without_panic(
        tokens in proptest::collection::vec(
            prop_oneof![
                Just("let"), Just("x"), Just("input"), Just("="), Just("."), Just("append"),
                Just("("), Just(")"), Just("{"), Just("}"), Just("["), Just("]"), Just(";"),
                Just("match"), Just("=>"), Just(","), Just(".."), Just("if"), Just("else"),
                Just("true"), Just("1"), Just("&&"), Just("!"), Just("is_first"),
                Just("cursor_is_odd"), Just("p0"), Just("_"),
            ],
            0..24,
        )
    ) {
        let text = function(1, &tokens.join(" "));
        // Unbalanced delimiters fail tokenization, outside this boundary.
        if let Ok(stream) = text.parse::<proc_macro2::TokenStream>()
            && let Ok(sequence) = Sequence::parse(stream)
        {
            let invocations = sequence.source().tails.len() + 1;
            prop_assert!(sequence.admit(invocations).is_ok());
        }
    }
}
