#![allow(dead_code)]

pub struct Gate<'a> {
    pub table: &'a [u32],
}

pub struct StaticOwner {
    pub gate: Gate<'static>,
    pub state: u32,
}

pub fn replace_static(owner: &mut StaticOwner, state: u32) {
    owner.state = state;
}
