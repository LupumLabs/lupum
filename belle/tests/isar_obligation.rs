//! Source envelopes retain native proof text without interpreting it.

use belle::isar::{MAX_SOURCE_BYTES, parse_obligation, parse_statement};
use proptest::prelude::*;

#[test]
fn proof_text_is_opaque_and_header_parsing_stays_strict() {
    let header = r#"lemma replacement: "returned = entry_cell""#;
    for proof in [
        " by simp",
        "\n(* context *) proof -\n  show ?thesis by (cases entry_cell; simp_all)\nqed",
        " proof this is deliberately incomplete",
    ] {
        let source = format!("{header}{proof}");
        let parsed = parse_obligation(&source).unwrap();
        assert_eq!(parsed.statement().source(), header);
        assert_eq!(parsed.proof(), Some(proof));
        assert!(parse_statement(&source).is_err());
    }
    for suffix in ["", "  (* comment *)\n"] {
        assert!(
            parse_obligation(&format!("{header}{suffix}"))
                .unwrap()
                .proof()
                .is_none()
        );
    }
    for suffix in [" ML_prf x", " theorem other: \"True\"", " sorry", " oops"] {
        assert!(parse_obligation(&format!("{header}{suffix}")).is_err());
    }
    assert!(parse_obligation(&format!("{header} proof\0")).is_err());
    assert!(parse_obligation(&format!("{header} by {}", "x".repeat(MAX_SOURCE_BYTES))).is_err());
}

proptest! {
    #[test]
    fn proof_source_is_never_rewritten(body in "[ -~]{0,400}") {
        let proof = format!("\nproof {body}");
        let source = format!("lemma source: \"True\"{proof}");
        let parsed = parse_obligation(&source).unwrap();
        prop_assert_eq!(parsed.proof(), Some(proof.as_str()));
    }
}
