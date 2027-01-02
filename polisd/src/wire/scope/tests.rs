use alloc::{format, string::ToString, vec};
use proptest::prelude::*;

use super::*;

fn name(number: usize) -> Principal {
    Principal::new(&format!("p{number}")).unwrap()
}

#[test]
fn all_forty_priorities_round_trip_without_loss_or_saturation() {
    assert_eq!(Nice::default().get(), 0);
    assert_eq!(Nice::MIN.get(), -20);
    assert_eq!(Nice::MAX.get(), 19);
    for byte in i8::MIN..=i8::MAX {
        let parsed = Nice::try_from(byte);
        if (-20..=19).contains(&byte) {
            let nice = parsed.unwrap();
            assert_eq!(nice.get(), byte);
            assert_eq!(nice.to_string(), byte.to_string());
            assert_eq!(nice.to_string().parse(), Ok(nice));
        } else {
            assert_eq!(parsed, Err(NiceError));
        }
    }
    for invalid in ["", " ", "0 ", "- 1", "2.0", "1e0", "０", "--2", "0x01"] {
        assert_eq!(invalid.parse::<Nice>(), Err(NiceError));
    }
}

#[test]
fn handles_preserve_issuer_bytes_and_redact_debug_output() {
    for text in ["hub:bX-1.2_a", "0017", &"A".repeat(MAX_HANDLE_BYTES)] {
        let thread = ThreadRef::new(text).unwrap();
        let cursor = Cursor::new(text).unwrap();
        assert_eq!(thread.as_str(), text);
        assert_eq!(cursor.as_str(), text);
        assert!(!format!("{thread:?}").contains(text));
        assert!(!format!("{cursor:?}").contains(text));
    }
    assert_ne!(ThreadRef::new("1"), ThreadRef::new("01"));
    assert_ne!(Cursor::new("abc"), Cursor::new("ABC"));
    for text in [
        "",
        "a/b",
        "a=b",
        "a b",
        "a\n",
        "£",
        &"x".repeat(MAX_HANDLE_BYTES + 1),
    ] {
        assert_eq!(ThreadRef::new(text), Err(HandleError));
        assert_eq!(Cursor::new(text), Err(HandleError));
    }
}

#[test]
fn an_empty_or_invalid_scope_never_becomes_a_broadcast_to_everyone() {
    assert_eq!(Recipients::new([]), Err(RecipientError::Empty));
    assert_eq!("".parse::<Recipients>(), Err(RecipientError::Empty));
    for malformed in [",", "a,", ",b", "a,,b", "a, b", "b,C", "a,\0"] {
        assert_eq!(
            malformed.parse::<Recipients>(),
            Err(RecipientError::Name(PrincipalError))
        );
    }
    assert_eq!(
        "a,b,a".parse::<Recipients>(),
        Err(RecipientError::Duplicate)
    );
    let scope = Audience::Scoped("p2,p1".parse().unwrap());
    assert!(scope.includes(&name(1)));
    assert!(scope.includes(&name(2)));
    assert!(!scope.includes(&name(3)));
    assert!(Audience::All.includes(&name(3)));
}

#[test]
fn scope_stops_consuming_input_at_the_first_excess_name() {
    let largest = Recipients::new((0..MAX_PRINCIPALS).map(name)).unwrap();
    assert_eq!(largest.as_slice().len(), MAX_PRINCIPALS);
    let too_many = (0..=MAX_PRINCIPALS)
        .map(name)
        .chain(core::iter::once_with(|| panic!("past cap")));
    assert_eq!(Recipients::new(too_many), Err(RecipientError::TooMany));
    let repeated = vec![name(1), name(1)]
        .into_iter()
        .chain(core::iter::once_with(|| panic!("past duplicate")));
    assert_eq!(Recipients::new(repeated), Err(RecipientError::Duplicate));
}

#[test]
fn recipient_error_chains_principal_error_as_source() {
    use core::error::Error as _;
    let name_err = RecipientError::Name(PrincipalError);
    assert!(name_err.source().is_some());
    assert_eq!(
        name_err.source().unwrap().to_string(),
        PrincipalError.to_string()
    );
    for other in [
        RecipientError::Empty,
        RecipientError::Duplicate,
        RecipientError::TooMany,
    ] {
        assert!(other.source().is_none());
    }
}

proptest! {
    #[test]
    fn decimal_input_checks_range_before_narrowing(value in any::<i64>()) {
        let input = value.to_string();
        let parsed = input.parse::<Nice>();
        prop_assert_eq!(parsed.is_ok(), (-20..=19).contains(&value));
        if let Ok(valid) = parsed {
            prop_assert_eq!(i64::from(valid.get()), value);
        }
    }

    #[test]
    fn handles_have_one_bounded_alphabet(input in ".{0,160}|[a-zA-Z0-9._:-]{0,160}") {
        let valid = (1..=128).contains(&input.len()) &&
            input.chars().all(|c| c.is_ascii_alphanumeric() || "._:-".contains(c));
        prop_assert_eq!(ThreadRef::new(&input).is_ok(), valid);
        prop_assert_eq!(Cursor::new(&input).is_ok(), valid);
    }

    #[test]
    fn permutation_cannot_change_an_audience(values in prop::collection::vec(0usize..128, 0..32)) {
        let mut expected: Vec<_> = values.iter().copied().map(name).collect();
        let first = Recipients::new(expected.clone());
        expected.reverse();
        prop_assert_eq!(&first, &Recipients::new(expected.clone()));
        expected.sort_unstable();
        expected.dedup();
        if values.is_empty() {
            prop_assert_eq!(first, Err(RecipientError::Empty));
        } else if values.len() != expected.len() {
            prop_assert_eq!(first, Err(RecipientError::Duplicate));
        } else {
            let scope = first.unwrap();
            let spelling = expected.iter().map(Principal::as_str).collect::<Vec<_>>().join(",");
            prop_assert_eq!(spelling.parse::<Recipients>(), Ok(scope.clone()));
            prop_assert_eq!(scope.into_vec(), expected);
        }
    }
}
