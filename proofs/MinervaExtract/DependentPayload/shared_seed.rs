//! Concrete logical bootstrap shared by the checked source and native adapter.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tri {
    Zero,
    One,
    Two,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ordinal {
    pub descriptor: Tri,
    pub child: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seed {
    pub root: Tri,
    pub ordinal: Ordinal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitsData {
    One(bool),
    Two(bool, bool),
    Three(bool, bool, bool),
    Four(bool, bool, bool, bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Packet {
    Ordinal(Ordinal),
    Bits { origin: Ordinal, data: BitsData },
}

pub fn width(root: Tri) -> usize {
    match root {
        Tri::Zero => 2,
        Tri::One => 3,
        Tri::Two => 4,
    }
}

pub fn tri_equal(left: Tri, right: Tri) -> bool {
    matches!(
        (left, right),
        (Tri::Zero, Tri::Zero) | (Tri::One, Tri::One) | (Tri::Two, Tri::Two)
    )
}

pub fn seed_valid(seed: Seed) -> bool {
    tri_equal(seed.root, seed.ordinal.descriptor) && seed.ordinal.child < width(seed.root)
}

/// A valid ordinal determines the exact bit width; invalid raw inputs refuse.
pub fn bits(origin: Ordinal, head: bool, rest: bool) -> Option<Packet> {
    if origin.child >= width(origin.descriptor) {
        return None;
    }
    let data = match origin.child {
        0 => BitsData::One(head),
        1 => BitsData::Two(head, rest),
        2 => BitsData::Three(head, rest, rest),
        3 => BitsData::Four(head, rest, rest, rest),
        _ => return None,
    };
    Some(Packet::Bits { origin, data })
}
