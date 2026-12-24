//! Masks the texts that every Lupum masker shares as `engine/conformance/masking.json` has them.

use beowulf::mask_sensitive_text;
use serde_json::Value;

/// The text as it was, as it is shown, and the placeholder, offset and length of each masked piece.
fn read<'a>(
    pieces: &Value,
    placeholders: &'a Value,
) -> (String, String, Vec<(&'a str, usize, usize)>) {
    let (mut text, mut shown, mut masked) = (String::new(), String::new(), Vec::new());
    for piece in pieces.as_array().unwrap() {
        if let Some(plain) = piece.as_str() {
            text += plain;
            shown += plain;
        } else {
            let (kind, secret) = piece.as_object().unwrap().iter().next().unwrap();
            let secret = secret.as_str().unwrap();
            let placeholder = placeholders[kind].as_str().unwrap();
            masked.push((placeholder, text.len(), secret.len()));
            text += secret;
            shown += placeholder;
        }
    }
    (text, shown, masked)
}

#[test]
fn every_shared_text_is_masked_as_agreed() {
    let shared = concat!(env!("CARGO_MANIFEST_DIR"), "/../conformance/masking.json");
    let shared: Value = serde_json::from_str(&std::fs::read_to_string(shared).unwrap()).unwrap();
    let mut masks = 0;
    for group in shared["groups"].as_array().unwrap() {
        let emails = group["mask_emails"].as_bool().unwrap_or(false);
        for case in group["cases"].as_array().unwrap() {
            let (text, shown, masked) = read(&case["text"], &shared["placeholders"]);
            let report = mask_sensitive_text(&text, emails);
            assert_eq!(report.redacted_text, shown, "{text}");
            let found: Vec<_> = report
                .redactions
                .iter()
                .map(|r| (r.kind.placeholder(), r.byte_offset, r.original_len))
                .collect();
            assert_eq!(found, masked, "{text}");
            let again = mask_sensitive_text(&shown, emails);
            assert_eq!(again.redacted_text, shown, "masked twice: {text}");
            masks += masked.len();
        }
    }
    assert!(masks > 0);
}
