#[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
pub const fn meet(
    x: ::core::primitive::bool,
    y: ::core::primitive::bool,
) -> ::core::primitive::bool {
    x && y
}
