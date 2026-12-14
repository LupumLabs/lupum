//! Shared policy over two canonical bounds and one closed allowance.
//! The aggregate keeps both bounds and credit private, lends a whole-owner
//! observation, and returns the actual request, canonical outcome, and owner
//! from each consuming call.
//! Coherence assumes no mutation through unsafe aliases or external writers;
//! the safe API exposes no interior mutation.
//!
//! Protection assumptions: crate-internal code must honor the designated
//! issuance boundary. Crate privacy does not isolate sibling modules, and Rust
//! ownership alone does not establish unique external authority or effect
//! completion. This module makes no such claim.

use super::bounds::{Bounds, BoundsRefusal};

pub const LEFT_INDEX: u32 = 5;
pub const RIGHT_INDEX: u32 = 9;

/// Grant construction is crate-private; exclusive issuance through the designated client is a crate-level policy assumption.
pub struct Allowance {
    remaining: u32,
}

impl Allowance {
    pub(crate) fn issue(remaining: u32) -> Self {
        Self { remaining }
    }
}

/// No refill, raw Bounds/Allowance access, Clone, Copy, or interior mutation.
pub struct SharedBounds {
    left: Bounds,
    right: Bounds,
    allowance: Allowance,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum HistoricalClass {
    Z0,
    Z1,
    Z2,
    L0,
    L1,
    R0,
    R1,
    B,
}

/// The borrow covers both resources and the shared credit together.
pub struct Observation<'a> {
    owner: &'a SharedBounds,
}

impl Observation<'_> {
    pub fn left_membership(&self) -> bool {
        self.owner.left.contains_index(LEFT_INDEX)
    }

    pub fn right_membership(&self) -> bool {
        self.owner.right.contains_index(RIGHT_INDEX)
    }

    pub fn historical_class(&self) -> HistoricalClass {
        let left = self.left_membership();
        let right = self.right_membership();
        let credits = self.owner.allowance.remaining;
        if left {
            if right {
                HistoricalClass::B
            } else if credits == 0 {
                HistoricalClass::L0
            } else {
                HistoricalClass::L1
            }
        } else if right {
            if credits == 0 {
                HistoricalClass::R0
            } else {
                HistoricalClass::R1
            }
        } else if credits == 0 {
            HistoricalClass::Z0
        } else if credits == 1 {
            HistoricalClass::Z1
        } else {
            HistoricalClass::Z2
        }
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Side {
    Left,
    Right,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Request {
    pub side: Side,
    pub lower: u32,
    pub upper: u32,
    pub payload: u32,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum RefusalReason {
    Unordered,
    NonContaining,
    Exhausted,
    /// Retains a canonical refusal even if the policy checks admitted the request.
    CanonicalRefusal,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    Accepted,
    Refused(RefusalReason),
}

/// Stores the actual canonical result, rather than a separate Boolean receipt.
pub struct Invocation {
    pub request: Request,
    pub decision: Decision,
    pub canonical: Result<u32, BoundsRefusal>,
}

#[must_use = "continue or retire the actual returned aggregate"]
pub struct Reply {
    pub invocation: Invocation,
    owner: SharedBounds,
}

impl Reply {
    pub fn into_owner(self) -> SharedBounds {
        self.owner
    }
}

#[must_use = "continue or retire the actual twice-returned aggregate"]
pub struct TwoReply {
    pub first: Invocation,
    pub second: Invocation,
    owner: SharedBounds,
}

impl TwoReply {
    pub fn into_owner(self) -> SharedBounds {
        self.owner
    }
}

impl SharedBounds {
    pub(crate) fn from_issued(left: Bounds, right: Bounds, allowance: Allowance) -> Self {
        Self {
            left,
            right,
            allowance,
        }
    }

    pub fn observe(&self) -> Observation<'_> {
        Observation { owner: self }
    }

    /// Closed precedence: unordered, non-containing, exhausted; no refill.
    /// Canonical try_update is called exactly once on the selected actual Bounds.
    pub fn invoke(mut self, request: Request) -> Reply {
        let selected = match request.side {
            Side::Left => &mut self.left,
            Side::Right => &mut self.right,
        };
        let refusal = if request.lower > request.upper {
            Some(RefusalReason::Unordered)
        } else if request.lower > selected.lower() || selected.upper() > request.upper {
            Some(RefusalReason::NonContaining)
        } else if self.allowance.remaining == 0 {
            Some(RefusalReason::Exhausted)
        } else {
            None
        };
        let invocation = match selected.try_update(request.lower, request.upper, refusal.is_none())
        {
            Ok(previous_lower) => {
                // Canonical acceptance implies the policy admitted positive credit.
                self.allowance.remaining -= 1;
                Invocation {
                    request,
                    decision: Decision::Accepted,
                    canonical: Ok(previous_lower),
                }
            }
            Err(actual_refusal) => Invocation {
                request,
                decision: Decision::Refused(match refusal {
                    Some(reason) => reason,
                    None => RefusalReason::CanonicalRefusal,
                }),
                canonical: Err(actual_refusal),
            },
        };
        Reply {
            invocation,
            owner: self,
        }
    }

    /// The second call consumes precisely the aggregate returned by the first.
    pub fn invoke_twice(self, first_request: Request, second_request: Request) -> TwoReply {
        let Reply {
            invocation: first,
            owner,
        } = self.invoke(first_request);
        let Reply {
            invocation: second,
            owner,
        } = owner.invoke(second_request);
        TwoReply {
            first,
            second,
            owner,
        }
    }

    /// Select the followup from the actual canonical outcome, retaining both calls.
    /// Success reuses the returned previous lower; refusal targets the other side.
    pub fn invoke_with_followup(self, first_request: Request) -> TwoReply {
        let Reply {
            invocation: first,
            owner,
        } = self.invoke(first_request);
        let second_request = match &first.canonical {
            Ok(previous_lower) => Request {
                side: first.request.side,
                lower: *previous_lower,
                upper: first.request.upper,
                payload: first.request.payload,
            },
            Err(refusal) => Request {
                side: match first.request.side {
                    Side::Left => Side::Right,
                    Side::Right => Side::Left,
                },
                lower: 0,
                upper: u32::MAX,
                payload: refusal.previous_lower,
            },
        };
        let Reply {
            invocation: second,
            owner,
        } = owner.invoke(second_request);
        TwoReply {
            first,
            second,
            owner,
        }
    }

    pub fn retire(self) {}
}

#[cfg(test)]
mod tests {
    use super::super::shared_bounds_client::issue;
    use super::*;

    fn resource(credits: u32) -> SharedBounds {
        match issue(1, 2, 1, 2, credits) {
            Ok(owner) => owner,
            Err(_) => panic!("ordered client construction failed"),
        }
    }

    fn request(side: Side, lower: u32, upper: u32, payload: u32) -> Request {
        Request {
            side,
            lower,
            upper,
            payload,
        }
    }

    fn exact(invocation: &Invocation, requested: Request, decision: Decision, previous: u32) {
        assert_eq!(invocation.request, requested);
        assert_eq!(invocation.decision, decision);
        match &invocation.canonical {
            Ok(actual) => {
                assert_eq!(decision, Decision::Accepted);
                assert_eq!(*actual, previous);
            }
            Err(actual) => {
                assert!(matches!(decision, Decision::Refused(_)));
                assert_eq!(actual.previous_lower, previous);
            }
        }
    }

    fn state(owner: &SharedBounds) -> (u32, u32, u32, u32, u32) {
        (
            owner.left.lower(),
            owner.left.upper(),
            owner.right.lower(),
            owner.right.upper(),
            owner.allowance.remaining,
        )
    }

    #[test]
    fn zero_credit_refuses_and_retains_actual_aggregate() {
        let original = resource(0);
        let before = state(&original);
        let q = request(Side::Left, 0, u32::MAX, 17);
        let reply = original.invoke(q);
        exact(
            &reply.invocation,
            q,
            Decision::Refused(RefusalReason::Exhausted),
            1,
        );
        assert_eq!(state(&reply.owner), before);
        assert_eq!(
            reply.owner.observe().historical_class(),
            HistoricalClass::Z0
        );
    }

    #[test]
    fn one_shared_credit_cannot_admit_both_memberships() {
        let first = request(Side::Left, 0, u32::MAX, 23);
        let second = request(Side::Right, 0, u32::MAX, 29);
        let reply = resource(1).invoke_twice(first, second);
        exact(&reply.first, first, Decision::Accepted, 1);
        exact(
            &reply.second,
            second,
            Decision::Refused(RefusalReason::Exhausted),
            1,
        );
        assert_eq!(state(&reply.owner), (0, u32::MAX, 1, 2, 0));
        let view = reply.owner.observe();
        assert!(view.left_membership());
        assert!(!view.right_membership());
        assert_eq!(view.historical_class(), HistoricalClass::L0);
    }

    #[test]
    fn two_credits_admit_both_using_first_actual_return() {
        let first = request(Side::Left, 0, u32::MAX, 31);
        let second = request(Side::Right, 0, u32::MAX, 37);
        let reply = resource(2).invoke_twice(first, second);
        exact(&reply.first, first, Decision::Accepted, 1);
        exact(&reply.second, second, Decision::Accepted, 1);
        assert_eq!(state(&reply.owner), (0, u32::MAX, 0, u32::MAX, 0));
        assert_eq!(reply.owner.observe().historical_class(), HistoricalClass::B);
    }

    #[test]
    fn excess_credit_saturates_class_but_remains_actual_credit() {
        let owner = resource(u32::MAX);
        assert_eq!(owner.observe().historical_class(), HistoricalClass::Z2);
        let reply = owner.invoke_twice(
            request(Side::Left, 0, u32::MAX, 41),
            request(Side::Right, 0, u32::MAX, 43),
        );
        assert_eq!(reply.owner.allowance.remaining, u32::MAX - 2);
        assert_eq!(reply.owner.observe().historical_class(), HistoricalClass::B);
    }

    #[test]
    fn identities_are_charged_including_both_members_present() {
        let first = request(Side::Left, 1, 2, 47);
        let second = request(Side::Left, 1, 2, 53);
        let reply = resource(1).invoke_twice(first, second);
        exact(&reply.first, first, Decision::Accepted, 1);
        exact(
            &reply.second,
            second,
            Decision::Refused(RefusalReason::Exhausted),
            1,
        );
        assert_eq!(state(&reply.owner), (1, 2, 1, 2, 0));
        let owner = match issue(0, u32::MAX, 0, u32::MAX, 1) {
            Ok(owner) => owner,
            Err(_) => panic!("full-range construction failed"),
        };
        let q = request(Side::Right, 0, u32::MAX, 59);
        let reply = owner.invoke(q);
        exact(&reply.invocation, q, Decision::Accepted, 0);
        assert_eq!(reply.owner.allowance.remaining, 0);
        assert_eq!(reply.owner.observe().historical_class(), HistoricalClass::B);
    }

    #[test]
    fn unordered_and_shrinking_refusals_preserve_payload_credit_and_precedence() {
        let original = resource(0);
        let before = state(&original);
        let unordered = request(Side::Left, 3, 0, 61);
        let shrinking = request(Side::Right, 2, 2, 67);
        let reply = original.invoke_twice(unordered, shrinking);
        exact(
            &reply.first,
            unordered,
            Decision::Refused(RefusalReason::Unordered),
            1,
        );
        exact(
            &reply.second,
            shrinking,
            Decision::Refused(RefusalReason::NonContaining),
            1,
        );
        assert_eq!(state(&reply.owner), before);
        let owner = resource(2);
        let q = request(Side::Left, 0, 1, 71);
        let reply = owner.invoke(q);
        exact(
            &reply.invocation,
            q,
            Decision::Refused(RefusalReason::NonContaining),
            1,
        );
        assert_eq!(state(&reply.owner), (1, 2, 1, 2, 2));
    }

    #[test]
    fn accepted_then_refused_uses_changed_previous_lower() {
        let first = request(Side::Left, 0, 8, 73);
        let second = request(Side::Left, 1, 8, 79);
        let reply = resource(2).invoke_twice(first, second);
        exact(&reply.first, first, Decision::Accepted, 1);
        exact(
            &reply.second,
            second,
            Decision::Refused(RefusalReason::NonContaining),
            0,
        );
        assert_eq!(state(&reply.owner), (0, 8, 1, 2, 1));
    }

    #[test]
    fn refused_then_accepted_keeps_credit_for_second_actual_call() {
        let first = request(Side::Left, 2, 2, 83);
        let second = request(Side::Right, 0, u32::MAX, 89);
        let reply = resource(1).invoke_twice(first, second);
        exact(
            &reply.first,
            first,
            Decision::Refused(RefusalReason::NonContaining),
            1,
        );
        exact(&reply.second, second, Decision::Accepted, 1);
        assert_eq!(state(&reply.owner), (1, 2, 0, u32::MAX, 0));
    }

    #[test]
    fn followup_uses_actual_success_value_and_preserves_refused_credit() {
        let first = request(Side::Left, 0, u32::MAX, 107);
        let reply = resource(2).invoke_with_followup(first);
        exact(&reply.first, first, Decision::Accepted, 1);
        exact(
            &reply.second,
            request(Side::Left, 1, u32::MAX, 107),
            Decision::Refused(RefusalReason::NonContaining),
            0,
        );
        assert_eq!(state(&reply.owner), (0, u32::MAX, 1, 2, 1));
        assert_eq!(
            reply.owner.observe().historical_class(),
            HistoricalClass::L1
        );
    }

    #[test]
    fn followup_uses_actual_refusal_payload_on_the_other_owner() {
        let first = request(Side::Left, 2, 1, 109);
        let reply = resource(2).invoke_with_followup(first);
        exact(
            &reply.first,
            first,
            Decision::Refused(RefusalReason::Unordered),
            1,
        );
        exact(
            &reply.second,
            request(Side::Right, 0, u32::MAX, 1),
            Decision::Accepted,
            1,
        );
        assert_eq!(state(&reply.owner), (1, 2, 0, u32::MAX, 1));
        assert_eq!(
            reply.owner.observe().historical_class(),
            HistoricalClass::R1
        );
    }

    #[test]
    fn followup_identity_and_exhausted_branches_retain_exact_outcomes() {
        let identity = request(Side::Right, 1, 2, 113);
        let reply = resource(2).invoke_with_followup(identity);
        exact(&reply.first, identity, Decision::Accepted, 1);
        exact(&reply.second, identity, Decision::Accepted, 1);
        assert_eq!(state(&reply.owner), (1, 2, 1, 2, 0));

        let first = request(Side::Right, 0, u32::MAX, 127);
        let reply = resource(0).invoke_with_followup(first);
        exact(
            &reply.first,
            first,
            Decision::Refused(RefusalReason::Exhausted),
            1,
        );
        exact(
            &reply.second,
            request(Side::Left, 0, u32::MAX, 1),
            Decision::Refused(RefusalReason::Exhausted),
            1,
        );
        assert_eq!(state(&reply.owner), (1, 2, 1, 2, 0));
    }

    #[test]
    fn historical_class_is_reusable_and_fresh_observation_is_renewed() {
        let owner = resource(2);
        let view = owner.observe();
        let historical = view.historical_class();
        let reusable = historical;
        assert_eq!(historical, HistoricalClass::Z2);
        assert!(!view.left_membership());
        assert!(!view.right_membership());
        // Last use of the whole view precedes consuming mutation.
        let reply = owner.invoke(request(Side::Left, 0, u32::MAX, 97));
        let owner = reply.into_owner();
        let fresh = owner.observe();
        assert!(fresh.left_membership());
        assert!(!fresh.right_membership());
        assert_eq!(fresh.historical_class(), HistoricalClass::L1);
        assert_eq!(historical, reusable);
        assert_eq!(historical, HistoricalClass::Z2);
        owner.retire();
    }

    #[test]
    fn all_eight_historical_classes_and_full_u32_endpoints() {
        let cases = [
            (1, 2, 1, 2, 0, HistoricalClass::Z0),
            (1, 2, 1, 2, 1, HistoricalClass::Z1),
            (1, 2, 1, 2, 2, HistoricalClass::Z2),
            (5, 5, 1, 2, 0, HistoricalClass::L0),
            (5, 5, 1, 2, 9, HistoricalClass::L1),
            (1, 2, 9, 9, 0, HistoricalClass::R0),
            (1, 2, 9, 9, 1, HistoricalClass::R1),
            (0, u32::MAX, 0, u32::MAX, 0, HistoricalClass::B),
        ];
        for (ll, lu, rl, ru, credit, class) in cases {
            let owner = match issue(ll, lu, rl, ru, credit) {
                Ok(owner) => owner,
                Err(_) => panic!("ordered construction failed"),
            };
            assert_eq!(owner.observe().historical_class(), class);
        }
    }

    #[test]
    fn issuer_preserves_canonical_unordered_construction_refusal() {
        match issue(7, 3, 1, 2, 1) {
            Err(error) => {
                assert_eq!(error.lower, 7);
                assert_eq!(error.upper, 3);
            }
            Ok(_) => panic!("unordered issuer input was admitted"),
        }
        match issue(1, 2, 9, 4, 1) {
            Err(error) => {
                assert_eq!(error.lower, 9);
                assert_eq!(error.upper, 4);
            }
            Ok(_) => panic!("unordered right input was admitted"),
        }
    }
}
