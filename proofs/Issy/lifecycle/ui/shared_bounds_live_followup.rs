#![allow(dead_code, unused_imports)]
#[path = "../bounds.rs"]
mod bounds;
#[path = "../../contract/try_bounds_u32.rs"]
mod bounds_contract;
#[path = "../protocol.rs"]
mod protocol;
#[path = "../release.rs"]
mod release;
#[path = "../shared_bounds.rs"]
mod shared_bounds;
#[path = "../shared_bounds_client.rs"]
mod shared_bounds_client;
use shared_bounds::{HistoricalClass, Request, SharedBounds, Side};
fn fixture() -> SharedBounds {
    match shared_bounds_client::issue(1, 2, 1, 2, 2) {
        Ok(owner) => owner,
        Err(_) => panic!("ordered fixture refused"),
    }
}
fn request() -> Request {
    Request {
        side: Side::Left,
        lower: 0,
        upper: u32::MAX,
        payload: 101,
    }
}
fn main() {
    let owner = fixture();
    let view = owner.observe();
    let _reply = owner.invoke_with_followup(request());
    assert!(matches!(view.historical_class(), HistoricalClass::Z2));
}
