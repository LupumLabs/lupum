use super::*;
use proptest::prelude::*;

proptest! {
    #[test]
    fn names_round_trip_without_flattening(parts in prop::collection::vec(".{0,20}", 1..20)) {
        let encoded: Vec<_> = parts.iter().map(|part| format!("s{part}")).collect();
        let json = name(&encoded).unwrap();
        prop_assert_eq!(serde_json::from_str::<Vec<String>>(&json).unwrap(), encoded);
    }

    #[test]
    fn qualified_leaf_renaming_preserves_suffix(suffix in prop::collection::vec(".{0,20}", 0..12)) {
        for (path, leaf) in NOMINAL {
            let mut source = parts(path);
            let suffix: Vec<_> = suffix.iter().map(|part| format!("s{part}")).collect();
            source.extend_from_slice(&suffix);
            let target: Vec<String> = serde_json::from_str(&renamed(&source).unwrap()).unwrap();
            prop_assert_eq!(&target[..2], &["sRepair", "sReaderBefore"]);
            let prefix = parts(path);
            prop_assert_eq!(&target[2..prefix.len()+1], &prefix[..prefix.len()-1]);
            prop_assert_eq!(&target[prefix.len()+1], &format!("s{leaf}"));
            prop_assert_eq!(&target[prefix.len()+2..], &suffix);
        }
    }
}

#[test]
fn name_components_cannot_alias() {
    assert_ne!(
        name(&parts("a.b")).unwrap(),
        name(&["sa.b".into()]).unwrap()
    );
    assert_ne!(name(&["s1".into()]).unwrap(), name(&["n1".into()]).unwrap());
    for bad in ["n", "n00", "n01", "n-1", "x1"] {
        assert_eq!(name(&[bad.into()]), Err(BindingRefusal::Encoding));
    }
    assert!(name(&["n0".into()]).is_ok());
}

#[test]
fn similar_spellings_do_not_trigger_nominal_renaming() {
    let source = parts("minerva.kairos.stamp.wire.DecodeErrorExtra.DecodeError");
    let target: Vec<String> = serde_json::from_str(&renamed(&source).unwrap()).unwrap();
    assert_eq!(&target[2..], &source);
    assert_eq!(
        renamed(&parts("outside.minerva")),
        Err(BindingRefusal::Scope)
    );
}

#[test]
fn schema_is_strict_and_roles_are_distinct() {
    let valid =
        r#"{"schema":1,"role":"raw","declarations":[{"name":["sa"],"atoms":[["value","x"]]}]}"#;
    assert!(decode(valid, "raw").is_ok());
    assert!(matches!(
        decode(valid, "baseline"),
        Err(BindingRefusal::Protocol)
    ));
    for invalid in [
        valid.replace("\"schema\":1", "\"schema\":1,\"schema\":1"),
        valid.replace("\"schema\":1", "\"schema\":1,\"checked\":true"),
        valid.replace("\"name\":[\"sa\"]", "\"name\":[\"sa\"],\"name\":[\"sa\"]"),
        valid.replace("\"name\":[\"sa\"]", "\"name\":[\"sa\"],\"extra\":0"),
        format!("{valid} false"),
    ] {
        assert!(matches!(
            decode(&invalid, "raw"),
            Err(BindingRefusal::Encoding)
        ));
    }
    for invalid in [
        valid.replace("value", "unknown"),
        valid.replace("value", "reference"),
    ] {
        assert!(matches!(
            records(decode(&invalid, "raw").unwrap()),
            Err(BindingRefusal::Encoding)
        ));
    }
    assert!(matches!(
        ReaderBindingProposal::parse(valid, &valid.replace("raw", "baseline")),
        Err(BindingRefusal::Scope)
    ));
}
