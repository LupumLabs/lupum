extern crate alloc;

use super::super::super::support::dot;
use crate::metis::DotSet;
use alloc::vec::Vec;

mod framing;
mod layout;
mod runs;
mod stations;

/// Builds a have-set by inserting every `(station, dot)` in order.
fn have(dots: &[(u32, u64)]) -> DotSet {
    let mut set = DotSet::new();
    for &(station, counter) in dots {
        let _ = set.insert(dot(station, counter));
    }
    set
}

fn frame(set: &DotSet) -> Vec<u8> {
    set.encode_v1()
        .expect("the bounded fixture is v1-encodable")
        .into_bytes()
}
