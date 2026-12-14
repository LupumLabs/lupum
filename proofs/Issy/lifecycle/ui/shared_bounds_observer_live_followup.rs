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

use intuit::{Limits, Node};
use shared_bounds::{Request, Side};
use shared_bounds_intuit::observe_evaluate;

fn main() {
    let owner = match shared_bounds_client::issue(1, 2, 1, 2, 1) {
        Ok(owner) => owner,
        Err(_) => panic!("ordered fixture refused"),
    };
    let mut access = [false; 64];
    let mut values = [true; 16];
    let nodes = [Node::Atom(0)];
    let mut scratch = [false; 8];
    let limits = Limits {
        worlds: 8,
        atoms: 2,
        nodes: 1,
        cells: 64,
        work: 1024,
    };
    let answer = observe_evaluate(
        &owner,
        &mut access,
        &mut values,
        &nodes,
        &mut scratch,
        limits,
        limits,
    );
    let _ = owner.invoke_with_followup(Request {
        side: Side::Left,
        lower: 0,
        upper: u32::MAX,
        payload: 17,
    });
    assert!(!answer.view().left_membership());
}
