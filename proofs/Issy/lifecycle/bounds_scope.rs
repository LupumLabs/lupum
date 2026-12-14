//! Membership retained by one live owner through expansion-only updates.

use core::marker::PhantomData;

use super::bounds::{self, Bounds, BoundsRenewal};
use super::release::borrowed::Borrowed;

type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

/// A logical membership fact issued by one expansion scope.
///
/// Copies carry no resource reference or update authority. The invariant brand
/// permits current use only with the same live endpoint and prevents escape
/// from its constructor's closure.
#[derive(Clone, Copy)]
pub struct Member<'id> {
    index: u32,
    brand: Brand<'id>,
}

impl Member<'_> {
    /// A historical scalar, without a current-resource observation.
    pub fn index(&self) -> u32 {
        self.index
    }
}

/// The only endpoint for one borrowed Unit-capability Bounds owner.
///
/// The retained exclusive borrow prevents raw owner access while this endpoint
/// is used. Its private fields and lack of Clone prevent owner rebinding.
pub struct ExpansionScope<'id, 'owner, 'resource> {
    owner: &'owner mut Borrowed<'resource, Bounds, ()>,
    brand: Brand<'id>,
}

/// Give one endpoint a fresh invariant brand that cannot appear in the result.
///
/// Every constructor call has its own brand, including nested calls with equal
/// bounds. The endpoint exposes only observation and expansion, with no owner
/// accessor or release operation.
pub fn with_expansion_scope<'owner, 'resource, R>(
    owner: &'owner mut Borrowed<'resource, Bounds, ()>,
    body: impl for<'id> FnOnce(ExpansionScope<'id, 'owner, 'resource>) -> R,
) -> R {
    body(ExpansionScope {
        owner,
        brand: PhantomData,
    })
}

impl<'id> ExpansionScope<'id, '_, '_> {
    /// Admit an index only after reading both bounds of this actual owner.
    pub fn member(&mut self, index: u32) -> Option<Member<'id>> {
        match bounds::member_index(self.owner, index) {
            Some(index) => Some(Member {
                index,
                brand: PhantomData,
            }),
            None => None,
        }
    }

    /// Read current membership through the same privately retained owner.
    ///
    /// Issued membership survives every permitted expansion and every refusal.
    /// An equal interval in another scope cannot admit this branded argument.
    pub fn contains(&mut self, member: Member<'id>) -> bool {
        let view = bounds::observe(self.owner);
        view.contains_index(member.index)
    }

    /// Freeze the actual whole resource until the returned view's last use.
    /// Copied getter values are historical and do not retain this borrow.
    pub fn observe(&mut self) -> &Bounds {
        bounds::observe(self.owner)
    }

    /// Delegate once to the canonical expansion policy and retain all channels.
    /// Returned before/after snapshots are historical copies, not authority.
    pub fn expand(&mut self, lower: u32, upper: u32, policy: bool) -> BoundsRenewal {
        bounds::expand_observe(self.owner, lower, upper, policy)
    }
}
