use super::{ArtifactError, MAX_AGDA_BYTES, MAX_SOURCE_BYTES, Source, SourceError};
use sha2::{Digest, Sha256};

const SOURCE: &str = include_str!("../../../../tests/fixtures/meet.rs");

#[test]
fn source_identity_covers_every_byte() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let artifact = source.emit().unwrap();
    let digest = Sha256::digest(SOURCE.as_bytes());
    assert!(
        artifact
            .as_str()
            .contains(&format!("source-sha256: {digest:x}"))
    );
    let changed = Source::parse(format!("{SOURCE}\n")).unwrap();
    let changed_artifact = changed.emit().unwrap();
    assert_ne!(
        artifact.as_str().lines().next(),
        changed_artifact.as_str().lines().next()
    );
    assert_eq!(
        artifact.as_str().lines().skip(1).collect::<Vec<_>>(),
        changed_artifact
            .as_str()
            .lines()
            .skip(1)
            .collect::<Vec<_>>()
    );
}

#[test]
fn source_identity_and_structural_binding_are_independent_checks() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let artifact = source.emit().unwrap();
    assert!(source.check(artifact.as_str()).is_ok());
    let respelled = Source::parse(format!("{SOURCE}\n")).unwrap();
    assert!(matches!(
        respelled.check(artifact.as_str()),
        Err(ArtifactError::SourceIdentity)
    ));
    let changed = Source::parse(SOURCE.replace("x && y", "x || y")).unwrap();
    let (_, body) = artifact.as_str().split_once('\n').unwrap();
    let spoofed = format!("{}{body}", changed.header());
    assert!(matches!(
        changed.check(&spoofed),
        Err(ArtifactError::Encoding(_))
    ));
}

#[test]
fn checking_an_encoding_does_not_check_the_named_proof() {
    let source = Source::parse(SOURCE.replace("meet-contract", "absent")).unwrap();
    let artifact = source.emit().unwrap();
    assert!(source.check(artifact.as_str()).is_ok());
}

#[test]
fn saved_artifacts_retain_exact_source_and_candidate() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let emitted = source.emit().unwrap();
    let candidate = emitted.as_str().replace("(lit false)", "( lit\tfalse )");
    let checked = source.check(&candidate).unwrap();
    assert_eq!(checked.as_str(), candidate);
    assert!(std::ptr::eq(checked.source(), &source));
    assert!(std::ptr::eq(emitted.source(), &source));
}

#[test]
fn artifact_limits_and_trailing_syntax_fail_closed() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let artifact = source.emit().unwrap();
    let trailing = format!("{}postulate secret : Set\n", artifact.as_str());
    assert!(source.check(&trailing).is_err());
    assert!(matches!(
        source.check(&" ".repeat(MAX_AGDA_BYTES + 1)),
        Err(ArtifactError::ByteLimit)
    ));
    assert!(matches!(
        source.check("wrong identity and layout"),
        Err(ArtifactError::SourceIdentity)
    ));
}

#[test]
fn complete_artifact_limit_includes_header_and_accepts_its_endpoint() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let emitted = source.emit().unwrap();
    let padding = " ".repeat(MAX_AGDA_BYTES - emitted.as_str().len());
    let candidate = emitted
        .as_str()
        .replacen("term = ", &format!("term = {padding}"), 1);
    assert_eq!(candidate.len(), MAX_AGDA_BYTES);
    assert_eq!(source.check(&candidate).unwrap().as_str(), candidate);
    let oversized = candidate.replacen("term = ", "term =  ", 1);
    assert_eq!(oversized.len(), MAX_AGDA_BYTES + 1);
    assert!(matches!(
        source.check(&oversized),
        Err(ArtifactError::ByteLimit)
    ));
}

#[test]
fn large_admitted_contacts_still_fit_with_the_source_header() {
    let parameters = (0..8)
        .map(|slot| format!("a{slot}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    for body in [
        format!("{}a7", "!".repeat(31)),
        format!("{}a7{}", "if a7 { a7 } else { ".repeat(15), " }".repeat(15)),
    ] {
        let text = format!(
            "#[issy::settle(module = \"{}\", predicate = \"{}\", proof = \"{}\")]\n\
             fn f({parameters}) -> ::core::primitive::bool {{ {body} }}",
            "M".repeat(128),
            "P".repeat(128),
            "p".repeat(128),
        );
        let source = Source::parse(text).unwrap();
        let emitted = source.emit().unwrap();
        assert!(emitted.as_str().len() < MAX_AGDA_BYTES);
        assert_eq!(
            source.check(emitted.as_str()).unwrap().as_str(),
            emitted.as_str()
        );
    }
}

#[test]
fn source_bytes_are_bounded_before_syntax_admission() {
    assert!(matches!(
        Source::parse("x".repeat(MAX_SOURCE_BYTES + 1)),
        Err(SourceError::ByteLimit)
    ));
}

#[test]
fn rejects_incomplete_or_ambiguous_source_selection() {
    for source in [
        SOURCE.replace("issy::settle", "settle"),
        SOURCE.replace("issy::settle", "::issy::settle"),
        SOURCE.replace("issy::settle", "affectio::issy::settle"),
        SOURCE.replace("issy::settle", "other::settle"),
        SOURCE.replace("issy::settle", "issy::contract"),
        // The retired pilot path.
        SOURCE.replace("issy::settle", concat!("cubical", "::", "contract")),
        SOURCE.replace("#[issy::settle(", "#[issy::settle()]\n#[issy::settle("),
        SOURCE.replace("#[issy::settle(", "#[issy::settle = \"\"]\n#[other("),
        format!("use std::io;\n{SOURCE}"),
        format!("mod nested {{ {SOURCE} }}"),
        inner_marker(),
    ] {
        assert!(
            matches!(
                Source::parse(source.clone()),
                Err(SourceError::Admission(_))
            ),
            "{source}"
        );
    }
}

// The marker moved into the body as an inner attribute.
fn inner_marker() -> String {
    let (marker, function) = SOURCE.split_once('\n').unwrap();
    let inner = marker.replacen("#[", "#![", 1);
    function.replacen("{\n", &format!("{{\n    {inner}\n"), 1)
}

#[test]
fn contract_refusals_come_from_belle_after_selection() {
    for source in [
        format!("#[cfg(any())]\n{SOURCE}"),
        SOURCE.replace("meet-contract", "meet contract"),
        SOURCE.replace("proof = ", "receipt = \"r\", proof = "),
        SOURCE.replace("x && y", "x + y"),
        // Vav's parser, not selection, reads past the function.
        format!("{SOURCE}\nfn extra() {{}}"),
    ] {
        assert!(
            matches!(Source::parse(source.clone()), Err(SourceError::Contract(_))),
            "{source}"
        );
    }
}
