#[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
pub fn names(
    r#left: ::core::primitive::bool,
    café: ::core::primitive::bool,
) -> ::core::primitive::bool {
    left && r#café
}
