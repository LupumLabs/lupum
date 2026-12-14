//! The two-cell word profile of `issy::post`: two `&mut u32` cells, observed by Isar only.
#![cfg(feature = "frontend")]

use belle::frontend::expand_post;
use proc_macro2::{Span, TokenStream};
use syn::LitStr;

const EXCHANGE: &str = "fn try_exchange(left: &mut u32, right: &mut u32, allowed: bool) -> Result<u32, u32> { loop {} }";
const OFFERS: &str = "which offers ";

fn statement(proposition: &str) -> TokenStream {
    let literal = LitStr::new(
        &format!("lemma exchange: \"{proposition}\""),
        Span::call_site(),
    );
    quote::quote!(#literal)
}

fn expand(attribute: TokenStream, item: &str) -> Result<String, String> {
    expand_post(attribute, item.parse().unwrap())
        .map(|tokens| tokens.to_string())
        .map_err(|error| error.to_string())
}

#[test]
fn two_u32_cells_offer_both_finals_in_parameter_order() {
    let refusal = expand(statement("entry_absent"), EXCHANGE).unwrap_err();
    assert_eq!(
        refusal.split_once(OFFERS).unwrap().1,
        "entry_left, entry_right, entry_allowed, returned, final_left, final_right"
    );
    let text = expand(statement("final_left = entry_right"), EXCHANGE).unwrap();
    // The first cell keeps the one-cell binding; the second is named by its position.
    assert!(
        text.contains("__issy_final : u32 , __issy_final_1 : u32 ,)"),
        "{text}"
    );
    let spaced = "fn f(flag: bool, left: &mut u32, words: u32, right: &mut u32) -> Result<u32, u32> { loop {} }";
    let text = expand(statement("final_right = entry_words"), spaced).unwrap();
    assert!(
        text.contains("__issy_final : u32 , __issy_final_3 :"),
        "{text}"
    );
}

#[test]
fn only_two_isar_u32_cells_are_offered() {
    for (label, attribute, item, expected) in [
        (
            "final of an entry",
            statement("final_allowed = entry_allowed"),
            EXCHANGE,
            "is not an observation of this target",
        ),
        (
            "third cell",
            statement("True"),
            "fn f(a: &mut u32, b: &mut u32, c: &mut u32) -> Result<u32, u32> { loop {} }",
            "one of at most two mutable scalar inputs",
        ),
        (
            "Boolean second cell",
            statement("True"),
            "fn f(a: &mut u32, b: &mut bool) -> Result<u32, u32> { loop {} }",
            "a second mutable input requires",
        ),
        (
            "Boolean cells",
            statement("True"),
            "fn f(a: &mut bool, b: &mut bool) -> bool { loop {} }",
            "a second mutable input requires",
        ),
        (
            "closure form",
            "|returned| true".parse().unwrap(),
            EXCHANGE,
            "u32 observations require an Isar statement",
        ),
    ] {
        let refusal = expand(attribute, item).unwrap_err();
        assert!(refusal.contains(expected), "{label}: {refusal}");
    }
}
