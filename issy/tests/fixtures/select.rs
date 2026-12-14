#[issy::settle(
    module = "VavBoolSpec",
    predicate = "Select",
    proof = "select-contract"
)]
pub fn select(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {
    if !x { y || x } else { x && y }
}
