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
#[path = "../shared_bounds_intuit.rs"]
mod shared_bounds_intuit;

use intuit::{LimitKind, Refusal};
use shared_bounds::HistoricalClass;
use shared_bounds_intuit::{ObserverError, SharedBoundsAnswer};

fn main() {
    let owner = match shared_bounds_client::issue(1, 2, 1, 2, 1) {
        Ok(owner) => owner,
        Err(_) => panic!("ordered fixture refused"),
    };
    let _ = SharedBoundsAnswer {
        view: owner.observe(),
        class: HistoricalClass::Z1,
        outcome: Err(ObserverError::Evaluation(Refusal::Budget(LimitKind::Work))),
    };
}
