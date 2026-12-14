//! The shared observation profile table, read against the `issy::post` frontend.
//!
//! `proofs/Issy/profiles.json` is one table for three readers: belle, Horatio, and the
//! Python checker. Belle has no public spelling API. This reader gets the offered
//! spellings from the refusal of an Isar reference that no target offers.
#![cfg(feature = "frontend")]

use belle::frontend::expand_post;
use proc_macro2::{Span, TokenStream};
use syn::LitStr;

const TABLE: &str = include_str!("../../proofs/Issy/profiles.json");
const OFFERS: &str = "is not an observation of this target, which offers ";

fn statement(proposition: &str) -> TokenStream {
    let text = format!("lemma sample: \"{proposition}\"");
    let literal = LitStr::new(&text, Span::call_site());
    quote::quote!(#literal)
}

fn item(signature: &str) -> TokenStream {
    format!("{signature} {{ loop {{}} }}").parse().unwrap()
}

/// String fields of one JSON row, without a JSON dependency.
///
/// The table is a fixed file, so a local scan with exact shape checks suffices.
fn field<'a>(row: &'a str, key: &str) -> &'a str {
    let marker = format!("\"{key}\": ");
    let start = row.find(&marker).expect("table field") + marker.len();
    let rest = &row[start..];
    let end = rest.find(",\n").unwrap_or(rest.len());
    rest[..end].trim()
}

fn string(value: &str) -> &str {
    value
        .strip_prefix('"')
        .and_then(|value| value.strip_suffix('"'))
        .expect("table string")
}

fn strings(value: &str) -> Vec<&str> {
    value
        .strip_prefix('[')
        .and_then(|value| value.strip_suffix(']'))
        .expect("table string list")
        .split(", ")
        .map(string)
        .collect()
}

#[test]
fn belle_offers_each_table_rows_spellings_in_order() {
    assert!(TABLE.contains("\"schema\": \"issy-observation-profiles-v1\""));
    let rows: Vec<_> = TABLE.split("\n    {\n").skip(1).collect();
    assert!(rows.len() >= 5);
    for row in rows {
        let id = string(field(row, "profile"));
        let signature = string(field(row, "signature"));
        // A row names the readers that do not admit it yet; they must refuse it.
        if row.contains("\"pending\": ") && strings(field(row, "pending")).contains(&"belle") {
            let refusal = expand_post(statement("returned = returned"), item(signature))
                .expect_err(id)
                .to_string();
            assert!(!refusal.contains(OFFERS), "{id}: {refusal}");
            continue;
        }
        let expected = strings(field(row, "spellings"));
        // `entry_absent` has the reserved shape and names no table parameter.
        let refusal = expand_post(statement("entry_absent"), item(signature))
            .expect_err(id)
            .to_string();
        let offered = refusal
            .split_once(OFFERS)
            .unwrap_or_else(|| panic!("{id}: {refusal}"))
            .1;
        assert_eq!(offered.split(", ").collect::<Vec<_>>(), expected, "{id}");
        for spelling in &expected {
            let proposition = format!("P {spelling}");
            expand_post(statement(&proposition), item(signature))
                .unwrap_or_else(|error| panic!("{id}: {spelling}: {error}"));
        }
    }
}
