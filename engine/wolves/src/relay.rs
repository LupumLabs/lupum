//! Delegation that only narrows, and that carries what the delegator has read.
//!
//! Invariants:
//! - [`Bounds`] is everything that limits one principal: capabilities, egress, tools, budget, write
//!   scopes, clearance, and the floor that its trail starts from. [`Bounds::attenuate`] is the meet on
//!   every [`Axis`] at once, and one bounds is within another exactly when the meet of the two leaves it
//!   as it is.
//! - A delegate's bounds are within its delegator's, for chains of any length.
//! - A delegate's floor is at or above the delegator's current [`Trail`]. Whoever has read
//!   confidential mail and then instructs a delegate has passed that mail on.
//! - Bytes are evidence, not authority. A [`Relay`] is neither written nor read. What travels, under
//!   the `serde` feature, is a `RelayClaim`, which becomes a [`Relay`] only by admission against the
//!   parent that the host already holds.
//! - [`Bounds`] name at most [`MAX_BOUNDS_SOURCES`] sources in the floor, and bar at most as many by name.
//!   Where a join or a meet needs more, it is every source: the floor rises, and the clearance bars more.
//!
//! Ceilings are not allotments: two delegates may each spend up to the parent's budget. In the
//! other direction, the host raises the delegator's trail by the delegate's when it reads a result.
//!
//! A clearance says which data a sink may get, and permits no operation. So
//! [`Reach::External`](crate::lineage::Reach::External) is the narrower reach, because it admits less,
//! and it is no permission to send. That is
//! [`Capability::DataEgress`](crate::policy::Capability::DataEgress) in the grant.
//!
//! ```
//! use wolves::lineage::{Clearance, Integrity, Lineage, Reach, SourceName, Sources};
//! use wolves::policy::{Capability, CapabilitySet, DataClassification, PolicyGrant, PrincipalId};
//! use wolves::relay::{Bounds, Relay};
//! use wolves::scope::{PathScope, ScopePath, ScopeSet};
//!
//! let bounds = |who: &str, writes: &str| {
//!     let mut grant = PolicyGrant::deny_all(PrincipalId::new(who).unwrap());
//!     grant.capabilities = CapabilitySet::from_atom(Capability::StorageWrite);
//!     let writes = ScopeSet::new([PathScope::parse(writes).unwrap()]).unwrap();
//!     let clearance = Clearance::new(
//!         DataClassification::Internal,
//!         Integrity::Untrusted,
//!         Sources::EMPTY,
//!         Reach::Local,
//!     );
//!     Bounds::new(grant, writes, clearance, Lineage::PRISTINE).unwrap()
//! };
//! let lead = Relay::root(bounds("lead", "engine"));
//! let mut trail = lead.start_trail();
//! let web = Sources::from(SourceName::new("web").unwrap());
//! trail.raise(&Lineage::new(DataClassification::Public, Integrity::Untrusted, web));
//!
//! // The worker asks for everything and gets what the lead has, along with what the lead has read.
//! let worker = lead.delegate(&trail, &bounds("worker", "/")).unwrap();
//! assert!(worker.bounds().is_within(lead.bounds()));
//! assert!(!worker.bounds().writes().covers(&ScopePath::new("docs/guide.md").unwrap()));
//! assert_eq!(worker.start_trail().current(), trail.current());
//! ```

use alloc::boxed::Box;
use core::fmt;

#[cfg(feature = "serde")]
use serde::Serialize;

use crate::{
    lineage::{Clearance, Lineage, MAX_REGISTRY_SOURCES, Sources, Trail},
    policy::{PolicyGrant, PrincipalId, ToolAccessMode, ToolPolicyError},
    scope::{ScopeSet, WriteLease},
};

#[cfg(feature = "serde")]
mod claim;
#[cfg(feature = "serde")]
pub use claim::RelayClaim;

/// Maximum number of tools that [`Bounds`] name.
pub const MAX_BOUNDS_TOOLS: usize = 256;
/// Maximum number of sources that [`Bounds`] name in the floor, and of those that they bar.
///
/// The two are counted apart. Each is as many as a [`SourceRegistry`](crate::lineage::SourceRegistry) holds, so both
/// together can have more names than one of those has numbers for.
pub const MAX_BOUNDS_SOURCES: usize = MAX_REGISTRY_SOURCES;
/// Bytes that a claim never exceeds in compact JSON (128 KiB).
///
/// A host refuses a longer claim before it parses the format, because a parser may buffer text that
/// the decoder would refuse.
pub const MAX_RELAY_BYTES: usize = 128 * 1024;

/// One way in which [`Bounds`] limit a principal.
///
/// These are all, and a `match` can count on that. One more would be one more argument of [`Bounds::new`], and whoever
/// shows them would have to know.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Axis {
    /// Granted capability atoms.
    Capabilities,
    /// Highest classification that may leave the trust boundary.
    Egress,
    /// Permitted tools and the size of their arguments.
    Tools,
    /// Cost, token, and call ceilings.
    Budget,
    /// Paths that may be written.
    Writes,
    /// What sinks accept, bound by bound.
    Clearance,
    /// Lineage that the principal starts from.
    Floor,
}

impl Axis {
    /// Stable snake_case identifier for diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Capabilities => "capabilities",
            Self::Egress => "egress",
            Self::Tools => "tools",
            Self::Budget => "budget",
            Self::Writes => "writes",
            Self::Clearance => "clearance",
            Self::Floor => "floor",
        }
    }
}

/// Everything that limits one principal, who is the principal of the grant.
///
/// The budget is the one in the grant.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Bounds {
    grant: PolicyGrant,
    writes: ScopeSet,
    clearance: Clearance,
    floor: Lineage,
}

impl Bounds {
    /// Combines the limits, if the grant is valid and names at most [`MAX_BOUNDS_TOOLS`] tools, and if
    /// the clearance bars at most [`MAX_BOUNDS_SOURCES`] by name.
    ///
    /// An empty allowlist becomes [`ToolAccessMode::DenyAll`], so that permitting no tool has one
    /// form. A floor that names more than [`MAX_BOUNDS_SOURCES`] is one of every source, because that is
    /// what somebody has read, and not a mistake.
    pub fn new(
        mut grant: PolicyGrant,
        writes: ScopeSet,
        clearance: Clearance,
        floor: Lineage,
    ) -> Result<Self, RelayError> {
        // Counts before it validates, because validation reads every name.
        match &grant.tool_policy.mode {
            ToolAccessMode::AllowList(tools) | ToolAccessMode::DenyList(tools)
                if tools.len() > MAX_BOUNDS_TOOLS =>
            {
                return Err(RelayError::TooManyTools);
            }
            ToolAccessMode::AllowList(tools) if tools.is_empty() => {
                grant.tool_policy.mode = ToolAccessMode::DenyAll;
            }
            _ => {}
        }
        if !fits(clearance.barred_sources()) {
            return Err(RelayError::TooManySources);
        }
        grant.validate().map_err(RelayError::InvalidGrant)?;
        Ok(Self {
            grant,
            writes,
            clearance,
            floor: fitted(floor),
        })
    }

    /// Returns who is limited.
    pub const fn principal(&self) -> &PrincipalId {
        &self.grant.principal
    }

    /// Returns the grant, for [`evaluate`](crate::policy::evaluate).
    pub const fn grant(&self) -> &PolicyGrant {
        &self.grant
    }

    /// Returns where the principal may write.
    pub const fn writes(&self) -> &ScopeSet {
        &self.writes
    }

    /// Returns the clearance of the principal's sinks, which limits what they get and not what the
    /// principal may do.
    pub const fn clearance(&self) -> &Clearance {
        &self.clearance
    }

    /// Returns the lineage that the principal's trail starts from.
    pub const fn floor(&self) -> &Lineage {
        &self.floor
    }

    /// Returns the principal's write scopes as a lease, for a
    /// [`LeaseTable`](crate::scope::LeaseTable).
    pub fn write_lease(&self) -> WriteLease {
        WriteLease::new(self.principal().clone(), self.writes.clone())
    }

    /// Meet on every axis. Keeps the principal of `narrower`.
    ///
    /// The floor is the axis that moves up, because a higher floor permits fewer flows. If both together
    /// name more than [`MAX_BOUNDS_SOURCES`] there, or bar more, that is every source.
    ///
    /// Refuses with [`RelayError::TooManyTools`] or [`RelayError::TooManyScopes`] when the result
    /// outgrows a limit: two denylists meet in their union, and two sets of scopes can meet in more
    /// scopes than either has.
    pub fn attenuate(&self, narrower: &Self) -> Result<Self, RelayError> {
        if self.denies_too_many_with(narrower) {
            return Err(RelayError::TooManyTools);
        }
        let grant = self
            .grant
            .attenuate(&narrower.grant)
            .map_err(RelayError::InvalidGrant)?;
        // The scopes are valid already, so their number is all that can be refused.
        let writes = self
            .writes
            .attenuate(&narrower.writes)
            .map_err(|_| RelayError::TooManyScopes)?;
        let mut clearance = self.clearance.attenuate(&narrower.clearance);
        if !fits(clearance.barred_sources()) {
            clearance = Clearance::new(
                clearance.max_confidentiality(),
                clearance.min_integrity(),
                Sources::ALL,
                clearance.reach(),
            );
        }
        Self::new(grant, writes, clearance, self.floor.join(&narrower.floor))
    }

    /// Returns `true` when both have a denylist and the union outgrows the limit. Counts it without
    /// building it.
    fn denies_too_many_with(&self, other: &Self) -> bool {
        match (&self.grant.tool_policy.mode, &other.grant.tool_policy.mode) {
            (ToolAccessMode::DenyList(a), ToolAccessMode::DenyList(b)) => {
                a.union(b).nth(MAX_BOUNDS_TOOLS).is_some()
            }
            _ => false,
        }
    }

    /// Iterates the axes on which `self` is not within `outer`, in the order of [`Axis`].
    pub fn excess_over(&self, outer: &Self) -> impl Iterator<Item = Axis> + use<> {
        let (mine, theirs) = (&self.grant, &outer.grant);
        // Each axis is within exactly when its own meet leaves it as it is.
        let tools = !self.denies_too_many_with(outer)
            && theirs.tool_policy.attenuate(&mine.tool_policy).as_ref() == Ok(&mine.tool_policy);
        let writes = outer.writes.attenuate(&self.writes);
        [
            (
                Axis::Capabilities,
                theirs.capabilities.intersect(mine.capabilities) == mine.capabilities,
            ),
            (
                Axis::Egress,
                theirs
                    .max_egress_classification
                    .strictest_ceiling(mine.max_egress_classification)
                    == mine.max_egress_classification,
            ),
            (Axis::Tools, tools),
            (
                Axis::Budget,
                theirs.budget.attenuate(&mine.budget) == mine.budget,
            ),
            (Axis::Writes, writes.as_ref() == Ok(&self.writes)),
            (
                Axis::Clearance,
                outer.clearance.attenuate(&self.clearance) == self.clearance,
            ),
            (Axis::Floor, outer.floor.flows_to(&self.floor)),
        ]
        .into_iter()
        .filter_map(|(axis, within)| (!within).then_some(axis))
    }

    /// Returns `true` when `self` is within `outer` on every axis, whoever the principals are.
    pub fn is_within(&self, outer: &Self) -> bool {
        self.excess_over(outer).next().is_none()
    }
}

/// Whether bounds can name all of these. Every source is one state, and no name.
fn fits(sources: &Sources) -> bool {
    let names = sources.names().unwrap_or_default();
    names.len() <= MAX_BOUNDS_SOURCES
}

/// The floor itself, or if that names too many, the lowest above it that does not.
fn fitted(floor: Lineage) -> Lineage {
    if fits(floor.sources()) {
        return floor;
    }
    Lineage::new(floor.confidentiality(), floor.integrity(), Sources::ALL)
}

/// Bounds that an issuer passed to a principal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Relay {
    issuer: PrincipalId,
    bounds: Bounds,
}

impl Relay {
    /// Starts a chain from `bounds` that the host itself trusts. The principal is its own issuer.
    pub fn root(bounds: Bounds) -> Self {
        Self {
            issuer: bounds.principal().clone(),
            bounds,
        }
    }

    /// Passes the meet of these bounds and `request` to the principal of `request`.
    ///
    /// `trail` is the one that the delegator's session has raised until now, and what it has read
    /// joins the delegate's floor. A fresh trail in its place would lose what the session has read
    /// since it began, and only the host can tell the two apart.
    pub fn delegate(&self, trail: &Trail, request: &Bounds) -> Result<Self, RelayError> {
        let mut bounds = self.bounds.attenuate(request)?;
        bounds.floor = fitted(bounds.floor.join(trail.current()));
        Ok(Self {
            issuer: self.bounds.principal().clone(),
            bounds,
        })
    }

    /// Returns who passed the bounds on.
    pub const fn issuer(&self) -> &PrincipalId {
        &self.issuer
    }

    /// Returns the bounds, and in them the principal who received them.
    pub const fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    /// Starts the principal's trail at the floor.
    ///
    /// Each call starts another one, which knows nothing of what the session has read since. So this is
    /// for the begin of a session, and the host keeps what it returns.
    pub fn start_trail(&self) -> Trail {
        Trail::new(self.bounds.floor.clone())
    }
}

/// Refusal of bounds or of a claim.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum RelayError {
    /// The grant has an invalid tool policy.
    InvalidGrant(ToolPolicyError),
    /// The bounds name, or a meet needs, more than [`MAX_BOUNDS_TOOLS`] tools.
    TooManyTools,
    /// The bounds bar more than [`MAX_BOUNDS_SOURCES`] sources by name.
    TooManySources,
    /// A meet needs more scopes than a [`ScopeSet`] holds.
    TooManyScopes,
    /// The claim was not issued by the principal of the parent.
    WrongIssuer,
    /// The claim is not within the bounds of the parent.
    Exceeds {
        /// Every axis on which it is not, in the order of [`Axis`].
        axes: Box<[Axis]>,
    },
}

impl fmt::Display for RelayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGrant(error) => write!(f, "invalid grant: {error}"),
            Self::TooManyTools => write!(f, "more than {MAX_BOUNDS_TOOLS} tools"),
            Self::TooManySources => write!(f, "more than {MAX_BOUNDS_SOURCES} barred sources"),
            Self::TooManyScopes => f.write_str("too many scopes"),
            Self::WrongIssuer => f.write_str("claim was not issued by the parent's principal"),
            Self::Exceeds { axes } => {
                f.write_str("claim exceeds its parent on: ")?;
                for (index, axis) in axes.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    f.write_str(axis.as_str())?;
                }
                Ok(())
            }
        }
    }
}

impl core::error::Error for RelayError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InvalidGrant(error) => Some(error),
            _ => None,
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use alloc::{
        collections::BTreeSet,
        format,
        string::{String, ToString},
        vec,
        vec::Vec,
    };
    use core::num::NonZeroU32;

    use proptest::{collection, option, prelude::*, sample::select};

    use super::*;
    use crate::{
        lineage::{Integrity, Reach, SourceName},
        policy::{
            BudgetCeiling, Capability, CapabilitySet, DataClassification, PolicyRequest,
            ToolPolicy, evaluate,
        },
        scope::{MAX_LEASE_SCOPES, PathScope, ScopePath},
    };
    use DataClassification::{Confidential, Internal, Public, Restricted};
    use Integrity::{Trusted, Untrusted};

    /// The sources `s0`, `s1`, and so on.
    pub(crate) fn sources(ids: impl IntoIterator<Item = usize>) -> Sources {
        let named = |id| SourceName::new(format!("s{id}")).unwrap();
        Sources::new(ids.into_iter().map(named)).unwrap()
    }

    pub(crate) fn scopes(raw: &[&str]) -> ScopeSet {
        ScopeSet::new(raw.iter().map(|raw| PathScope::parse(raw).unwrap())).unwrap()
    }

    fn tools<'a>(names: impl IntoIterator<Item = &'a str>) -> BTreeSet<String> {
        names.into_iter().map(String::from).collect()
    }

    /// Bounds with something left to narrow, and something left to widen, on every axis.
    pub(crate) fn middling(principal: &str) -> Bounds {
        let grant = PolicyGrant {
            principal: PrincipalId::new(principal).unwrap(),
            capabilities: CapabilitySet::from_slice(&[
                Capability::ToolInvoke,
                Capability::DataEgress,
            ]),
            max_egress_classification: Internal,
            tool_policy: ToolPolicy::allow_only(["read", "search"], 1024).unwrap(),
            budget: BudgetCeiling {
                max_cost_micro_usd: Some(1_000),
                max_tokens: Some(100),
                max_tool_calls: Some(4),
            },
        };
        let clearance = Clearance::new(Internal, Untrusted, sources([7]), Reach::External);
        let floor = Lineage::new(Internal, Trusted, sources([1]));
        Bounds::new(grant, scopes(&["engine", "docs"]), clearance, floor).unwrap()
    }

    #[test]
    fn a_delegate_inherits_what_its_delegator_has_read() {
        let lead = Relay::root(middling("lead"));
        let mut trail = lead.start_trail();
        let mail = Lineage::new(Confidential, Trusted, sources([2]));
        let page = Lineage::new(Public, Untrusted, sources([3]));
        trail.raise(&mail);
        trail.raise(&page);

        // The request claims a clean start.
        let mut request = middling("worker");
        request.floor = Lineage::PRISTINE;
        let worker = lead.delegate(&trail, &request).unwrap();
        assert_eq!(worker.bounds().floor(), trail.current());
        assert_eq!(worker.start_trail().current(), trail.current());
        assert_eq!(worker.bounds().floor().sources(), &sources([1, 2, 3]));

        // So the external sink that refuses the lead refuses the worker too.
        let sink = worker.bounds().clearance();
        assert!(sink.admit(trail.current()).is_err());
        assert!(sink.admit(worker.start_trail().current()).is_err());

        // With a new trail, the mail would have gone out.
        let washed = lead.delegate(&lead.start_trail(), &request).unwrap();
        assert!(sink.admit(washed.start_trail().current()).is_ok());
    }

    #[test]
    fn a_request_for_everything_yields_what_the_delegator_has() {
        let lead = Relay::root(middling("lead"));
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("worker").unwrap());
        grant.capabilities = CapabilitySet::ALL;
        grant.max_egress_classification = Restricted;
        grant.tool_policy.mode = ToolAccessMode::DenyList(BTreeSet::new());
        grant.tool_policy.max_arg_bytes = 1 << 20;
        let clearance = Clearance::new(Restricted, Untrusted, Sources::EMPTY, Reach::Local);
        let everything = Bounds::new(grant, scopes(&["/"]), clearance, Lineage::PRISTINE).unwrap();
        assert!(lead.bounds().is_within(&everything));
        let axes: Vec<Axis> = everything.excess_over(lead.bounds()).collect();
        assert_eq!(
            axes,
            [
                Axis::Capabilities,
                Axis::Egress,
                Axis::Tools,
                Axis::Budget,
                Axis::Writes,
                Axis::Clearance,
                Axis::Floor
            ]
        );

        let worker = lead.delegate(&lead.start_trail(), &everything).unwrap();
        assert_eq!(worker.issuer().as_str(), "lead");
        assert_eq!(worker.bounds().principal().as_str(), "worker");
        assert_eq!(worker.bounds().write_lease().holder().as_str(), "worker");
        let mut same = worker.bounds().clone();
        same.grant.principal = lead.bounds().principal().clone();
        assert_eq!(&same, lead.bounds());
    }

    #[test]
    fn dropping_a_bound_that_admits_the_same_today_is_still_an_excess() {
        let mut outer = middling("lead");
        outer.clearance = Clearance::new(Restricted, Untrusted, Sources::EMPTY, Reach::External);
        let mut inner = outer.clone();
        inner.clearance = Clearance::new(Confidential, Untrusted, Sources::EMPTY, Reach::Local);
        // Restricted data never gets out, so an external sink takes confidential data at the most.
        for class in [Public, Internal, Confidential, Restricted] {
            let read = Lineage::new(class, Untrusted, Sources::ALL);
            let admits = |bounds: &Bounds| bounds.clearance.admit(&read).is_ok();
            assert_eq!(admits(&outer), admits(&inner), "{class:?}");
        }
        assert!(inner.excess_over(&outer).eq([Axis::Clearance]));
    }

    #[test]
    fn permitting_no_tool_has_one_form() {
        let mut grant = middling("a").grant;
        grant.tool_policy.mode = ToolAccessMode::AllowList(BTreeSet::new());
        let writes = ScopeSet::EMPTY;
        let bounds = Bounds::new(grant, writes, Clearance::STRICTEST, Lineage::PRISTINE).unwrap();
        assert_eq!(bounds.grant().tool_policy.mode, ToolAccessMode::DenyAll);

        let mut other = middling("b");
        other.grant.tool_policy = ToolPolicy::allow_only(["write"], 1024).unwrap();
        let disjoint = middling("a").attenuate(&other).unwrap();
        assert_eq!(disjoint.grant().tool_policy.mode, ToolAccessMode::DenyAll);
    }

    #[test]
    fn limits_hold_at_the_limit_and_a_meet_that_outgrows_one_is_refused() {
        let denying = |prefix: &str, count: usize| {
            let mut grant = middling("a").grant;
            let names: BTreeSet<String> = (0..count).map(|i| format!("{prefix}{i}")).collect();
            grant.tool_policy.mode = ToolAccessMode::DenyList(names);
            Bounds::new(
                grant,
                ScopeSet::EMPTY,
                Clearance::STRICTEST,
                Lineage::PRISTINE,
            )
        };
        let full = denying("x", MAX_BOUNDS_TOOLS).unwrap();
        assert_eq!(
            denying("x", MAX_BOUNDS_TOOLS + 1),
            Err(RelayError::TooManyTools)
        );
        // The limit is checked first, so the names past it are not even read.
        let mut grant = full.grant.clone();
        let ToolAccessMode::DenyList(names) = &mut grant.tool_policy.mode else {
            unreachable!()
        };
        names.insert("y y".into());
        assert_eq!(
            Bounds::new(
                grant,
                ScopeSet::EMPTY,
                Clearance::STRICTEST,
                Lineage::PRISTINE
            ),
            Err(RelayError::TooManyTools)
        );
        assert_eq!(full.attenuate(&full), Ok(full.clone()));
        let other = denying("y", 1).unwrap();
        assert_eq!(full.attenuate(&other), Err(RelayError::TooManyTools));
        assert!(full.excess_over(&other).eq([Axis::Tools]));
        let disjoint = denying("y", MAX_BOUNDS_TOOLS).unwrap();
        assert_eq!(full.attenuate(&disjoint), Err(RelayError::TooManyTools));
        assert!(full.excess_over(&disjoint).eq([Axis::Tools]));
        assert!(full.denies_too_many_with(&disjoint) && !full.denies_too_many_with(&full));
        let lead = Relay::root(full);
        let refused = lead.delegate(&lead.start_trail(), &other);
        assert_eq!(refused, Err(RelayError::TooManyTools));

        let split = |parent: &str, listed: &str| {
            let listed: Vec<String> = (1..MAX_LEASE_SCOPES)
                .map(|i| format!("{listed}/{i}"))
                .collect();
            let mut bounds = middling("a");
            let raw: Vec<&str> = listed.iter().map(String::as_str).chain([parent]).collect();
            bounds.writes = scopes(&raw);
            bounds
        };
        assert_eq!(
            split("a", "b").attenuate(&split("b", "a")),
            Err(RelayError::TooManyScopes)
        );
    }

    #[test]
    fn more_sources_than_bounds_name_are_every_source_and_never_fewer() {
        let with = |barred: Sources, read: Sources| {
            let Bounds { grant, writes, .. } = middling("a");
            let clearance = Clearance::new(Confidential, Trusted, barred, Reach::External);
            let floor = Lineage::new(Internal, Untrusted, read);
            Bounds::new(grant, writes, clearance, floor)
        };
        let most = || sources(0..MAX_BOUNDS_SOURCES);
        let over = || sources(0..MAX_BOUNDS_SOURCES + 1);
        let full = with(most(), most()).unwrap();
        assert_eq!(full.clearance().barred_sources(), &most());
        assert_eq!(full.floor().sources(), &most());
        // What a host bars is a list that it wrote, so it hears that this is too long.
        let refused = with(over(), Sources::EMPTY);
        assert_eq!(refused, Err(RelayError::TooManySources));
        assert_eq!(
            refused.unwrap_err().to_string(),
            "more than 127 barred sources"
        );
        assert!(with(Sources::ALL, Sources::ALL).is_ok());
        // A floor is what somebody has read. The other axes are known, and stay.
        let every = Lineage::new(Internal, Untrusted, Sources::ALL);
        let risen = with(Sources::EMPTY, over()).unwrap();
        assert_eq!(risen.floor(), &every);

        // One more in either place, whichever of the two brings it.
        let one = sources([MAX_BOUNDS_SOURCES]);
        let other = with(one.clone(), one.clone()).unwrap();
        for meet in [full.attenuate(&other), other.attenuate(&full)] {
            let meet = meet.unwrap();
            assert_eq!(meet.floor(), &every);
            let bars_all = Clearance::new(Confidential, Trusted, Sources::ALL, Reach::External);
            assert_eq!(meet.clearance(), &bars_all);
            assert!(meet.is_within(&full) && meet.is_within(&other));
        }
        assert!(full.excess_over(&other).eq([Axis::Clearance, Axis::Floor]));

        // A trail holds more names than bounds do.
        let lead = Relay::root(full);
        let mut trail = lead.start_trail();
        trail.raise(&Lineage::new(Public, Trusted, one));
        assert!(trail.current().sources().names().is_some());
        let worker = lead.delegate(&trail, &middling("worker")).unwrap();
        assert_eq!(worker.bounds().floor(), &every);
        assert!(worker.bounds().is_within(lead.bounds()));
    }

    #[test]
    fn an_invalid_grant_never_becomes_bounds() {
        let mut grant = middling("a").grant;
        grant.tool_policy.max_arg_bytes = 0;
        let refused = Bounds::new(
            grant,
            ScopeSet::EMPTY,
            Clearance::STRICTEST,
            Lineage::PRISTINE,
        );
        assert!(matches!(refused, Err(RelayError::InvalidGrant(_))));

        let mut grant = middling("a").grant;
        let secret = tools(["sk proj abcdef"]);
        grant.tool_policy.mode = ToolAccessMode::DenyList(secret);
        let refused = Bounds::new(
            grant,
            ScopeSet::EMPTY,
            Clearance::STRICTEST,
            Lineage::PRISTINE,
        );
        let error = refused.unwrap_err();
        assert!(!format!("{error} {error:?}").contains("proj"));
    }

    fn arb_classification() -> impl Strategy<Value = DataClassification> {
        select(vec![Public, Internal, Confidential, Restricted])
    }

    fn arb_sources() -> impl Strategy<Value = Sources> {
        collection::vec(0..4usize, 0..4).prop_map(sources)
    }

    fn arb_lineage() -> impl Strategy<Value = Lineage> {
        let integrity = select(vec![Trusted, Untrusted]);
        (arb_classification(), integrity, arb_sources()).prop_map(|(c, i, s)| Lineage::new(c, i, s))
    }

    const TOOLS: [&str; 3] = ["read", "search", "write"];

    fn arb_tools() -> impl Strategy<Value = ToolAccessMode> {
        let names = || collection::vec(select(TOOLS.to_vec()), 0..4).prop_map(tools);
        prop_oneof![
            1 => Just(ToolAccessMode::DenyAll),
            3 => names().prop_map(ToolAccessMode::AllowList),
            3 => names().prop_map(ToolAccessMode::DenyList),
        ]
    }

    fn arb_grant(principal: &'static str) -> impl Strategy<Value = PolicyGrant> {
        let budget = (
            option::of(0..3u64),
            option::of(0..3u32),
            option::of(0..3u16),
        );
        (
            collection::vec(select(Capability::ALL.to_vec()), 0..8),
            arb_classification(),
            arb_tools(),
            1..4usize,
            budget,
        )
            .prop_map(
                move |(capabilities, max_egress_classification, mode, max_arg_bytes, budget)| {
                    PolicyGrant {
                        principal: PrincipalId::new(principal).unwrap(),
                        capabilities: CapabilitySet::from_slice(&capabilities),
                        max_egress_classification,
                        tool_policy: ToolPolicy {
                            mode,
                            max_arg_bytes,
                        },
                        budget: BudgetCeiling {
                            max_cost_micro_usd: budget.0,
                            max_tokens: budget.1,
                            max_tool_calls: budget.2,
                        },
                    }
                },
            )
    }

    const PLACES: [&str; 6] = ["/", "a", "a/b", "a/b/c", "a/d", "e"];

    /// Small ranges, so that one bounds is often within another.
    pub(crate) fn arb_bounds(principal: &'static str) -> impl Strategy<Value = Bounds> {
        let writes = collection::vec(select(PLACES.to_vec()), 0..4).prop_map(|raw| scopes(&raw));
        let reach = select(vec![Reach::Local, Reach::External]);
        (
            arb_grant(principal),
            writes,
            arb_lineage(),
            reach,
            arb_lineage(),
        )
            .prop_map(|(grant, writes, most, reach, floor)| {
                let clearance = Clearance::new(
                    most.confidentiality(),
                    most.integrity(),
                    most.sources().clone(),
                    reach,
                );
                Bounds::new(grant, writes, clearance, floor).unwrap()
            })
    }

    /// Some of the sources that follow each other, or every source. Two of these often have more names than bounds
    /// hold, and one often has all of another.
    fn arb_many() -> impl Strategy<Value = Sources> {
        let half = MAX_BOUNDS_SOURCES / 2;
        let ends = vec![0, 1, half, half + 1, MAX_BOUNDS_SOURCES];
        let ends = (select(vec![0, 1, half, half + 1]), select(ends));
        let some = ends.prop_map(|(from, count)| sources(from..from + count));
        prop_oneof![9 => some, 1 => Just(Sources::ALL)]
    }

    /// Bounds that differ only in their sources, which often are as many as there can be.
    pub(crate) fn arb_crowded() -> impl Strategy<Value = Bounds> {
        (arb_many(), arb_many()).prop_map(|(barred, read)| {
            let Bounds { grant, writes, .. } = middling("crowded");
            let clearance = Clearance::new(Internal, Untrusted, barred, Reach::External);
            let floor = Lineage::new(Internal, Trusted, read);
            Bounds::new(grant, writes, clearance, floor).unwrap()
        })
    }

    fn arb_request() -> impl Strategy<Value = PolicyRequest<'static>> {
        let flags = (any::<bool>(), any::<bool>());
        let tool = (option::of(select(TOOLS.to_vec())), option::of(0..5usize));
        let spend = (
            option::of(0..4u64),
            option::of(0..4u32),
            option::of(1..4u32),
        );
        (
            collection::vec(select(Capability::ALL.to_vec()), 0..3),
            arb_classification(),
            flags,
            tool,
            spend,
        )
            .prop_map(|(required, data, (egress, masked), tool, spend)| {
                let required = CapabilitySet::from_slice(&required);
                let mut request = PolicyRequest::new(required, data, egress);
                request.sensitive_masking_active = masked;
                (request.tool_name, request.tool_arg_bytes) = tool;
                request.estimated_cost_micro_usd = spend.0;
                request.estimated_tokens = spend.1;
                request.tool_call_count = spend.2.and_then(NonZeroU32::new);
                request
            })
    }

    /// The most that `grant` permits in one operation.
    fn most(grant: &PolicyGrant) -> PolicyRequest<'static> {
        let calls = NonZeroU32::new(grant.budget.max_tool_calls.map_or(1, u32::from));
        let tool = TOOLS
            .into_iter()
            .find(|name| grant.tool_policy.is_tool_allowed(name))
            .filter(|_| grant.capabilities.contains(Capability::ToolInvoke) && calls.is_some());
        let egress = grant.capabilities.contains(Capability::DataEgress)
            && grant.max_egress_classification != Restricted;

        let mut required = grant.capabilities;
        let mut data = grant.max_egress_classification;
        if tool.is_none() {
            required = required.without(Capability::ToolInvoke);
        }
        if !egress {
            (required, data) = (required.without(Capability::DataEgress), Restricted);
        }
        let mut request = PolicyRequest::new(required, data, egress);
        request.sensitive_masking_active = true;
        request.tool_name = tool;
        request.tool_arg_bytes = tool.map(|_| grant.tool_policy.max_arg_bytes);
        request.tool_call_count = tool.and(calls);
        request.estimated_cost_micro_usd = grant.budget.max_cost_micro_usd;
        request.estimated_tokens = grant.budget.max_tokens;
        request
    }

    /// The same limits for one common principal.
    fn unnamed(mut bounds: Bounds) -> Bounds {
        bounds.grant.principal = PrincipalId::new("anyone").unwrap();
        bounds
    }

    proptest! {
        #[test]
        fn r1_the_meet_is_associative_commutative_and_idempotent(
            a in arb_bounds("a"), b in arb_bounds("b"), c in arb_bounds("c")
        ) {
            let meet = |x: &Bounds, y: &Bounds| x.attenuate(y).unwrap();
            prop_assert_eq!(meet(&meet(&a, &b), &c), meet(&a, &meet(&b, &c)));
            prop_assert_eq!(unnamed(meet(&a, &b)), unnamed(meet(&b, &a)));
            prop_assert_eq!(meet(&a, &a), a);
        }

        #[test]
        fn r1_within_is_the_order_of_the_meet(
            a in arb_bounds("a"), b in arb_bounds("b"), c in arb_bounds("c")
        ) {
            let meet = b.attenuate(&a).unwrap();
            prop_assert_eq!(a.is_within(&b), meet == a);
            prop_assert!(meet.is_within(&a) && meet.is_within(&b));
            // Greatest: whatever is within both is within the meet.
            if c.is_within(&a) && c.is_within(&b) {
                prop_assert!(c.is_within(&meet));
            }
            let below = meet.attenuate(&c).unwrap();
            prop_assert!(below.is_within(&a) && below.is_within(&b));
        }

        #[test]
        fn r8_the_order_holds_where_sources_outgrow_their_limit(
            a in arb_crowded(), b in arb_crowded(), c in arb_crowded()
        ) {
            let meet = |x: &Bounds, y: &Bounds| x.attenuate(y).unwrap();
            let both = meet(&a, &b);
            prop_assert_eq!(meet(&both, &c), meet(&a, &meet(&b, &c)));
            prop_assert_eq!(&both, &meet(&b, &a));
            prop_assert_eq!(&meet(&a, &a), &a);
            prop_assert_eq!(a.is_within(&b), meet(&b, &a) == a);
            prop_assert!(both.is_within(&a) && both.is_within(&b));
            if c.is_within(&a) && c.is_within(&b) {
                prop_assert!(c.is_within(&both));
            }

            // Each side is the names of both, or every source if those are too many.
            let expected = |x: &Sources, y: &Sources| {
                let all = x.union(y);
                let names = all.names().map(<[_]>::len);
                if names.is_some_and(|count| count > MAX_BOUNDS_SOURCES) { Sources::ALL } else { all }
            };
            let read = expected(a.floor.sources(), b.floor.sources());
            prop_assert_eq!(both.floor.sources(), &read);
            let barred = expected(a.clearance.barred_sources(), b.clearance.barred_sources());
            prop_assert_eq!(both.clearance.barred_sources(), &barred);

            // A delegate gets that too, with what the trail has read on top.
            let lead = Relay::root(a);
            let mut trail = lead.start_trail();
            trail.raise(c.floor());
            let worker = lead.delegate(&trail, &b).unwrap();
            prop_assert!(worker.bounds().is_within(&both));
            prop_assert!(trail.current().flows_to(worker.bounds().floor()));
            prop_assert_eq!(worker.bounds().clearance(), both.clearance());
            let read = expected(&read, trail.current().sources());
            prop_assert_eq!(worker.bounds().floor().sources(), &read);
        }

        #[test]
        fn r2_r3_a_chain_only_narrows_and_never_forgets(
            root in arb_bounds("root"),
            steps in collection::vec((arb_bounds("next"), collection::vec(arb_lineage(), 0..3)), 1..6)
        ) {
            let mut chain = vec![Relay::root(root)];
            for (request, read) in steps {
                let parent = chain.last().unwrap();
                let mut trail = parent.start_trail();
                for lineage in read {
                    trail.raise(&lineage);
                }
                let child = parent.delegate(&trail, &request).unwrap();
                prop_assert_eq!(child.issuer(), parent.bounds().principal());
                prop_assert!(child.bounds().is_within(&request));
                prop_assert!(trail.current().flows_to(child.bounds().floor()));
                prop_assert!(request.floor().flows_to(child.start_trail().current()));
                for ancestor in &chain {
                    prop_assert!(child.bounds().is_within(ancestor.bounds()));
                }
                chain.push(child);
            }
        }

        #[test]
        fn r4_whatever_a_delegate_may_do_its_delegator_may(
            parent in arb_bounds("lead"),
            request in arb_bounds("worker"),
            operation in arb_request(),
            read in arb_lineage()
        ) {
            let lead = Relay::root(parent);
            let worker = lead.delegate(&lead.start_trail(), &request).unwrap();
            let (outer, inner) = (lead.bounds(), worker.bounds());
            let allows = |bounds: &Bounds, operation: &PolicyRequest<'_>| {
                evaluate(bounds.grant(), operation, None).is_allowed()
            };
            prop_assert!(!allows(inner, &operation) || allows(outer, &operation));
            let most = most(inner.grant());
            prop_assert!(allows(inner, &most) && allows(outer, &most));
            if inner.clearance().admit(&read).is_ok() {
                prop_assert!(outer.clearance().admit(&read).is_ok());
            }
            for place in ["a", "a/b", "a/b/c", "a/b/c/x", "a/d", "e", "f"] {
                let path = ScopePath::new(place).unwrap();
                prop_assert!(!inner.writes().covers(&path) || outer.writes().covers(&path));
            }
        }
    }
}
