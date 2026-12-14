use super::*;

const SOURCE: &str = "fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool { x && y }";

#[test]
fn exact_source_bytes_and_checked_target_are_bound_together() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let artifact = source.emit().unwrap();
    source.check(artifact.as_str()).unwrap();
    let edited = Source::parse(format!("{SOURCE}\n")).unwrap();
    assert!(matches!(
        edited.check(artifact.as_str()),
        Err(ArtifactError::SourceIdentity)
    ));
    let changed = artifact.as_str().replace(
        "(vav-choose (a0) (a1) (vav-false))",
        "(vav-choose (a1) (a0) (vav-false))",
    );
    assert!(
        matches!(source.check(&changed), Err(ArtifactError::Module(error)) if error.kind() == rzk::ErrorKind::Parameter)
    );
}

#[test]
fn checker_identity_header_cannot_authorize_extra_code() {
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    let artifact = source.emit().unwrap();
    let extra = format!("{}\n#postulate unrelated : VavBool\n", artifact.as_str());
    assert!(
        matches!(source.check(&extra), Err(ArtifactError::Module(error)) if error.kind() == rzk::ErrorKind::TrailingInput)
    );
}

#[test]
fn source_and_artifact_size_limits_precede_parsing() {
    assert!(matches!(
        Source::parse(" ".repeat(MAX_SOURCE_BYTES + 1)),
        Err(SourceError::ByteLimit)
    ));
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    assert!(matches!(
        source.check(&" ".repeat(MAX_RZK_BYTES + 1)),
        Err(ArtifactError::ByteLimit)
    ));
}

#[test]
fn an_agda_contract_annotation_is_not_silently_reinterpreted() {
    let text = format!("#[issy::settle(module = Spec, predicate = Meet, proof = meet)]\n{SOURCE}");
    assert!(matches!(
        Source::parse(text),
        Err(SourceError::Admission(_))
    ));
}
