//! Restoration composes later writes through an owner with its current sibling frame.

use super::{Attempt, Borrowed, Finish, ReleaseResource, Slot, finish};

pub struct Pair {
    pub left: u32,
    pub right: u32,
}

pub enum WriteOnce {
    Pending(u32),
    Ready,
}

impl ReleaseResource<u32> for WriteOnce {
    fn try_release(self, resource: &mut u32) -> Attempt<Self> {
        match self {
            Self::Pending(value) => {
                *resource = value;
                Attempt::Retryable(Self::Ready)
            }
            Self::Ready => Attempt::Released,
        }
    }
}

pub fn finish_left(
    pair: &mut Pair,
    slot: &mut Slot,
    owner: u32,
    first: u32,
    later: u32,
    sibling: u32,
) -> bool {
    let resource = Borrowed::new(&mut pair.left, WriteOnce::Pending(first));
    match finish(slot, owner, (), resource) {
        Finish::Retryable((), remaining) => {
            pair.right = sibling;
            *remaining.resource = later;
            matches!(finish(slot, owner, (), remaining), Finish::Released(()))
        }
        _ => false,
    }
}
