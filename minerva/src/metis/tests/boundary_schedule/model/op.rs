//! Schedule operation alphabet and weighted generation.

use proptest::prelude::*;

use super::{MEMBERS, STATIONS, Vec};

#[derive(Clone, Copy, Debug)]
pub(super) enum Op {
    Grow {
        member: usize,
        station: u32,
    },
    Gossip {
        member: usize,
        of: usize,
    },
    Advertise {
        member: usize,
    },
    Declare {
        member: usize,
    },
    Deliver {
        to: usize,
        from: usize,
    },
    DeliverSkewed {
        to: usize,
        from: usize,
    },
    Seal {
        member: usize,
    },
    Crash {
        member: usize,
    },
    Replay {
        to: usize,
        from: usize,
        index: usize,
    },
}

/// Weights delivery, seal, and replay paths so hazard states stay reachable.
pub(super) fn arb_ops() -> impl Strategy<Value = Vec<Op>> {
    let op = prop_oneof![
        2 => (0..MEMBERS, 0..STATIONS).prop_map(|(member, station)| Op::Grow { member, station }),
        2 => (0..MEMBERS, 0..MEMBERS).prop_map(|(member, of)| Op::Gossip { member, of }),
        3 => (0..MEMBERS).prop_map(|member| Op::Advertise { member }),
        2 => (0..MEMBERS).prop_map(|member| Op::Declare { member }),
        6 => (0..MEMBERS, 0..MEMBERS).prop_map(|(to, from)| Op::Deliver { to, from }),
        2 => (0..MEMBERS, 0..MEMBERS).prop_map(|(to, from)| Op::DeliverSkewed { to, from }),
        2 => (0..MEMBERS).prop_map(|member| Op::Seal { member }),
        1 => (0..MEMBERS).prop_map(|member| Op::Crash { member }),
        2 => (0..MEMBERS, 0..MEMBERS, 0..64usize).prop_map(|(to, from, index)| Op::Replay {
            to,
            from,
            index
        }),
    ];
    prop::collection::vec(op, 0..160)
}
