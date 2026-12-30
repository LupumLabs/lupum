//! Receipt checks through the same admission path as a native host.
#![cfg(feature = "attest")]

mod support;

use lupum::view::Layer;
use lupum::{Component, RolloutError};
use maximum::attest::*;
use proptest::prelude::*;
use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use support::rollout;

fn invoke<C>(input: Value) -> Result<Value, RolloutError<AttestError>>
where
    C: Component<State = (), Error = AttestError>,
    C::Input: DeserializeOwned,
    C::Output: DeserializeOwned + Serialize,
{
    let mut run = rollout::<C>(());
    let receipt = run.prepare(&input.to_string())?.commit();
    Ok(serde_json::from_str(receipt.json()).unwrap())
}

#[test]
fn hashes_decoded_utf8_and_never_accepts_signing_authority() {
    let mut run = rollout::<Hash>(());
    let hash = run.prepare(r#"{"payload":"\u0061bc"}"#).unwrap().commit();
    let receipt: DigestReceipt = serde_json::from_str(hash.json()).unwrap();
    assert_eq!(
        receipt.sha256,
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(receipt.bytes, 3);
    let revision = hash.revision().clone();
    assert_eq!(run.scene().layers(), &[Layer::Metric("Bytes hashed", 3.0)]);
    drop(run.prepare(r#"{"payload":"different"}"#).unwrap());
    for rejected in [
        r#"["abc"]"#,
        r#"{"payload":"abc","signing_key":"x"}"#,
        r#"{"payload":"abc","archive_to_plethos":true}"#,
        r#"{"payload":"abc","payload":"def"}"#,
    ] {
        assert!(run.prepare(rejected).is_err());
    }
    assert_eq!(run.receipt().unwrap().revision(), &revision);
    assert_eq!(run.scene().layers(), &[Layer::Metric("Bytes hashed", 3.0)]);
    let utf8 = invoke::<Hash>(json!({"payload":" ü🔬 "})).unwrap();
    assert_eq!(utf8["bytes"], 8);
    assert_eq!(utf8["sha256"], sha256_hex(" ü🔬 ".as_bytes()));
}

#[test]
fn a_redacted_value_never_reaches_an_exact_input_handler() {
    let mut run = rollout::<Hash>(());
    for raw in [
        r#"{"payload":"4111 1111 1111 1111"}"#,
        r#"{"payload":"\u0034111 1111 1111 1111"}"#,
    ] {
        assert!(matches!(run.prepare(raw), Err(RolloutError::RedactedInput)));
    }
    assert!(run.receipt().is_none());
    // The literal marker, unlike a replacement, is exact input.
    invoke::<Hash>(json!({"payload":"[REDACTED:CARD]"})).unwrap();
}

#[test]
fn malformed_receipts_are_rejected_before_comparing_provenance() {
    let subject = json!({"subject_payload":"demo","materials":["source"]});
    let receipt = invoke::<Commit>(subject.clone()).unwrap();
    let mut positional = receipt.clone();
    let sibling = &receipt["subject_merkle_proof"][0];
    positional["subject_merkle_proof"][0] =
        json!([sibling["sibling_sha256"], sibling["sibling_on_right"]]);
    assert!(
        invoke::<VerifyProvenance>(json!({
            "subject_payload":"demo","materials":["source"],"expected":positional
        }))
        .is_err()
    );
    for (path, invalid) in [
        ("/leaf_count", json!(0)),
        ("/leaf_count", json!(130)),
        ("/subject_sha256", json!("g".repeat(64))),
        ("/materials_merkle_root", json!("é".repeat(32))),
        (
            "/subject_merkle_proof/0/sibling_sha256",
            json!("A".repeat(64)),
        ),
    ] {
        let mut expected = receipt.clone();
        *expected.pointer_mut(path).unwrap() = invalid;
        let mut input = subject.clone();
        input["expected"] = expected;
        assert!(matches!(
            invoke::<VerifyProvenance>(input),
            Err(RolloutError::Compute(AttestError::Receipt))
        ));
    }
    let mut input = subject;
    input["expected"] = receipt;
    input["expected"]["subject_merkle_proof"][0]["extra"] = json!(true);
    assert!(invoke::<VerifyProvenance>(input).is_err());
}

#[test]
fn matching_a_root_alone_does_not_prove_the_material_count() {
    let expected = invoke::<Commit>(json!({"subject_payload":"a","materials":["b","c"]})).unwrap();
    let padded =
        invoke::<Commit>(json!({"subject_payload":"a","materials":["b","c","c"]})).unwrap();
    assert_eq!(
        expected["materials_merkle_root"],
        padded["materials_merkle_root"]
    );
    for (materials, matches) in [
        (vec!["b", "c"], true),
        (vec!["b", "c", "c"], false),
        (vec!["c", "b"], false),
    ] {
        let result = invoke::<VerifyProvenance>(
            json!({"subject_payload":"a","materials":materials,"expected":expected}),
        )
        .unwrap();
        assert_eq!(result, json!({"matches":matches}));
    }
    let mut changed = expected;
    changed["subject_merkle_proof"][0]["sibling_on_right"] = json!(false);
    let result = invoke::<VerifyProvenance>(
        json!({"subject_payload":"a","materials":["b","c"],"expected":changed}),
    )
    .unwrap();
    assert_eq!(result, json!({"matches":false}));
}

fn document() -> Value {
    json!({
        "bomFormat":"CycloneDX", "specVersion":"1.5", "source_manifest":"Cargo.toml",
        "root_package":"demo", "root_license":"MIT", "components":[],
        "sbom_sha256":sbom_sha256("demo", &[])
    })
}

#[test]
fn pinning_the_document_detects_changes_outside_the_legacy_digest() {
    let mut doc = document();
    let hash = invoke::<SbomReceipt>(doc.clone()).unwrap()["sha256"].clone();
    assert_eq!(
        hash,
        "cdf3dc8bd410754566ce9a7fc647467a9a4f6a3c2e5a3d7a31598fe6156e9a9b"
    );
    let mut input = json!({"document":doc,"expected_sha256":hash});
    assert_eq!(
        invoke::<VerifySbom>(input.clone()).unwrap(),
        json!({"matches":true})
    );
    input["document"]["root_license"] = json!("Apache-2.0");
    assert_eq!(
        invoke::<VerifySbom>(input.clone()).unwrap(),
        json!({"matches":false})
    );
    input["document"]["extra"] = json!("ignored?");
    assert!(invoke::<VerifySbom>(input).is_err());
    let component = SbomComponent {
        name: "example".into(),
        version: "2".into(),
        scope: "required".into(),
        purl: "pkg:cargo/example@2".into(),
    };
    doc["components"] = json!([component]);
    doc["sbom_sha256"] = json!(sbom_sha256("demo", core::slice::from_ref(&component)));
    let hash = invoke::<SbomReceipt>(doc.clone()).unwrap()["sha256"].clone();
    doc["components"][0]["scope"] = json!("dev");
    assert_eq!(
        invoke::<VerifySbom>(json!({"document":doc,"expected_sha256":hash})).unwrap(),
        json!({"matches":false})
    );
    let mut positional = doc.clone();
    positional["components"][0] = json!(["example", "2", "pkg:cargo/example@2", "dev"]);
    assert!(invoke::<SbomReceipt>(positional).is_err());
    doc["components"][0]["name"] = json!("changed");
    assert!(invoke::<SbomReceipt>(doc).is_err());
}

#[test]
fn bounded_collections_reject_amplification_and_bad_digests() {
    let mut input = json!({"subject_payload":"abc", "materials":vec!["source";128]});
    let receipt = invoke::<Commit>(input.clone()).unwrap();
    assert_eq!(receipt["subject_merkle_proof"].as_array().unwrap().len(), 8);
    for count in [129, 15_000] {
        input["materials"] = json!(vec!["a"; count]);
        assert!(invoke::<Commit>(input.clone()).is_err());
    }
    let mut doc = document();
    doc["components"] = json!(vec![
        json!({"name":"a","scope":"dev","version":"1","purl":"pkg:cargo/a@1"});
        129
    ]);
    assert!(serde_json::from_value::<SbomDocument>(doc.clone()).is_err());
    assert!(invoke::<SbomReceipt>(doc).is_err());
    let mut verify = json!({"subject_payload":"abc","materials":[],"expected":receipt});
    verify["expected"]["subject_merkle_proof"] =
        json!(vec![receipt["subject_merkle_proof"][0].clone(); 9]);
    assert!(invoke::<VerifyProvenance>(verify).is_err());
    let verify = json!({"document":document(),"expected_sha256":"é".repeat(32)});
    assert!(invoke::<VerifySbom>(verify).is_err());
    assert!(matches!(
        invoke::<Hash>(json!({"payload":"a".repeat(65536)})),
        Err(RolloutError::Size)
    ));
}

proptest! {
    #[test]
    fn subject_receipts_round_trip_and_verify(
        subject in ".{1,64}",
        materials in prop::collection::vec(".{0,64}", 0..=128)
    ) {
        let public = Provenance::new(&subject, &materials).unwrap();
        let encoded = serde_json::to_string(&public).unwrap();
        let decoded:Provenance = serde_json::from_str(&encoded).unwrap();
        prop_assert_eq!(decoded.leaf_count, 1+materials.len());
        prop_assert!(verify_subject_proof(&decoded.subject_sha256,&decoded.subject_merkle_proof,&decoded.materials_merkle_root));
        prop_assert_eq!(public, decoded);
    }

    #[test]
    fn arbitrary_utf8_receipts_never_panic(s in ".{0,128}") {
        let proof=[MerkleProofStep {sibling_sha256:s.clone(),sibling_on_right:true}];
        let root="0".repeat(64);
        prop_assert!(!verify_subject_proof(&root, &proof, &root));
        let mut run=rollout::<Commit>(());
        let _=run.prepare(&s);
    }
}
