//! Ordered bounds protected by a whole-resource borrow.

use super::bounds_contract::try_bounds;
use super::release::borrowed::{Borrowed, field::Pair};

/// Private fields preserve `lower <= upper` through checked construction and updates.
pub struct Bounds {
    pair: Pair,
}

pub struct UnorderedBounds {
    pub lower: u32,
    pub upper: u32,
}

pub struct BoundsRefusal {
    pub previous_lower: u32,
}

impl Bounds {
    pub fn new(lower: u32, upper: u32) -> Result<Self, UnorderedBounds> {
        let mut pair = Pair {
            left: lower,
            right: upper,
        };
        match try_bounds(&mut pair.left, &mut pair.right, lower, upper, true) {
            Ok(_) => Ok(Self { pair }),
            Err(previous_lower) => Err(UnorderedBounds {
                lower: previous_lower,
                upper: pair.right,
            }),
        }
    }

    pub fn try_update(
        &mut self,
        lower: u32,
        upper: u32,
        policy: bool,
    ) -> Result<u32, BoundsRefusal> {
        match try_bounds(
            &mut self.pair.left,
            &mut self.pair.right,
            lower,
            upper,
            policy,
        ) {
            Ok(previous_lower) => Ok(previous_lower),
            Err(previous_lower) => Err(BoundsRefusal { previous_lower }),
        }
    }

    pub fn lower(&self) -> u32 {
        self.pair.left
    }

    pub fn upper(&self) -> u32 {
        self.pair.right
    }

    /// A copied membership bit is historical after this whole-resource borrow ends.
    pub(super) fn contains_index(&self, index: u32) -> bool {
        self.lower() <= index && index <= self.upper()
    }
}

/// The retained capability must admit the requested resource update.
pub fn update<X>(
    owner: &mut Borrowed<'_, Bounds, X>,
    lower: u32,
    upper: u32,
    policy: bool,
) -> Result<u32, BoundsRefusal> {
    owner.resource_mut().try_update(lower, upper, policy)
}

/// The view protects the complete resource; copied getters are historical values.
pub fn observe<'view, 'resource, X>(
    owner: &'view mut Borrowed<'resource, Bounds, X>,
) -> &'view Bounds {
    owner.resource_mut()
}

/// Historical values carry no current-resource association.
pub struct BoundsSnapshot {
    pub lower: u32,
    pub upper: u32,
}

pub struct BoundsRenewal {
    pub before: BoundsSnapshot,
    pub outcome: Result<u32, BoundsRefusal>,
    pub after: BoundsSnapshot,
}

pub fn observe_update_observe<X>(
    owner: &mut Borrowed<'_, Bounds, X>,
    lower: u32,
    upper: u32,
    policy: bool,
) -> BoundsRenewal {
    let before = {
        let view = observe(owner);
        let lower = view.lower();
        let upper = view.upper();
        BoundsSnapshot { lower, upper }
    };
    let outcome = update(owner, lower, upper, policy);
    let after = {
        let view = observe(owner);
        let lower = view.lower();
        let upper = view.upper();
        BoundsSnapshot { lower, upper }
    };
    BoundsRenewal {
        before,
        outcome,
        after,
    }
}

/// Closed Unit-capability policy preserving every existing interval member.
pub fn expand_observe(
    owner: &mut Borrowed<'_, Bounds, ()>,
    lower: u32,
    upper: u32,
    policy: bool,
) -> BoundsRenewal {
    let expands = {
        let view = observe(owner);
        lower <= view.lower() && view.upper() <= upper
    };
    observe_update_observe(owner, lower, upper, policy && expands)
}

/// Admit only the requested scalar from this owner's protected observation.
pub(super) fn member_index(owner: &mut Borrowed<'_, Bounds, ()>, index: u32) -> Option<u32> {
    let view = observe(owner);
    if view.contains_index(index) {
        Some(index)
    } else {
        None
    }
}
