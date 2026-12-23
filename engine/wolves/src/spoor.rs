//! Spoor: information-flow labels for agent tool traffic.
//!
//! A [`Spoor`] is the trail a datum leaves behind: how confidential it is, how far it may be
//! trusted to steer consequential actions, and which registered sources it descends from.
//!
//! Invariants:
//! - Spoor only accumulates. [`Spoor::join`] is the least upper bound of the flow order
//!   [`Spoor::flows_to`], and no operation in this module lowers a label. A context that has
//!   read `a` and `b` carries `a.join(b)`; declassification and endorsement belong to an
//!   audited door in the caller, never to this kernel.
//! - A [`Clearance`] admits exactly the labels at or below its [`Clearance::ceiling`] (a
//!   principal ideal), so admission is downward closed and `admit(a.join(b))` holds iff both
//!   `admit(a)` and `admit(b)` hold. Attenuation is the meet of ceilings.
//! - [`DataClassification::Restricted`] never reaches an [`Reach::External`] sink, matching
//!   [`DataClassification::egress_permitted`].
//! - A [`Trail`]'s API only raises it: there is no setter, no `Default`, and no `Clone`. Its
//!   owner is the session and could still overwrite the whole value, so the owner lends a
//!   [`Raiser`] to everything else: a borrow that can read and raise the trail but cannot
//!   replace it.
//! - [`Clearance::admit`] decides flow only. Capability, masking, and egress authority stay
//!   with [`crate::evaluate_policy`], which a caller runs alongside it.
//! - Labels serialize for receipts but do not deserialize: decoded bytes are evidence, and the
//!   caller maps them onto its own source registry before raising a trail with them.

use core::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize, Serializer};

use crate::capability::DataClassification;

/// Number of distinct sources a [`SourceSet`] can name.
pub const MAX_SOURCES: usize = 128;

/// How far data may be trusted to steer consequential actions.
///
/// Ordered `Untrusted < Trusted`. Joining labels keeps the weaker integrity.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Integrity {
    /// Content an adversary may have authored, such as fetched pages or inbound mail.
    Untrusted,
    /// Content only the principal or vetted systems authored.
    Trusted,
}

impl Integrity {
    /// Stable snake_case identifier for diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Untrusted => "untrusted",
            Self::Trusted => "trusted",
        }
    }
}

/// Index of a registered source, below [`MAX_SOURCES`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SourceId(u8);

impl SourceId {
    /// Returns the source at `index`, or `None` when `index >= MAX_SOURCES`.
    pub const fn new(index: u8) -> Option<Self> {
        if (index as usize) < MAX_SOURCES {
            Some(Self(index))
        } else {
            None
        }
    }

    /// Returns the registry index.
    pub const fn index(self) -> u8 {
        self.0
    }

    const fn bit(self) -> u128 {
        1u128 << self.0
    }
}

/// Fixed-size set of [`SourceId`]s; union is the join.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct SourceSet(u128);

impl SourceSet {
    /// The set naming no source.
    pub const EMPTY: Self = Self(0);
    /// The set naming every source.
    pub const ALL: Self = Self(u128::MAX);

    /// Returns the singleton `{source}`.
    pub const fn single(source: SourceId) -> Self {
        Self(source.bit())
    }

    /// Returns `self ∪ {source}`.
    #[must_use]
    pub const fn with(self, source: SourceId) -> Self {
        Self(self.0 | source.bit())
    }

    /// Returns `true` when `source` is a member.
    pub const fn contains(self, source: SourceId) -> bool {
        self.0 & source.bit() != 0
    }

    /// Returns `self ∪ other`.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `self ∩ other`.
    #[must_use]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Returns `self ∖ other`.
    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Returns `true` when every member of `self` is in `other`.
    pub const fn is_subset(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }

    /// Returns `true` when the set names no source.
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns the number of members.
    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    /// Iterates members in ascending index order.
    pub fn iter(self) -> impl Iterator<Item = SourceId> {
        (0..MAX_SOURCES as u8)
            .filter_map(SourceId::new)
            .filter(move |&source| self.contains(source))
    }
}

#[cfg(feature = "serde")]
impl Serialize for SourceSet {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter().map(SourceId::index))
    }
}

/// Information-flow label: confidentiality, integrity, and source provenance.
///
/// The flow order is `a ⊑ b` iff `a` is no more confidential, no less trusted, and descends
/// from no source `b` does not. [`Spoor::PRISTINE`] is the bottom.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Spoor {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: SourceSet,
}

impl Spoor {
    /// Label of data descending from nothing: public, trusted, no sources.
    pub const PRISTINE: Self = Self {
        confidentiality: DataClassification::Public,
        integrity: Integrity::Trusted,
        sources: SourceSet::EMPTY,
    };

    /// Constructs a label from its three axes.
    pub const fn new(
        confidentiality: DataClassification,
        integrity: Integrity,
        sources: SourceSet,
    ) -> Self {
        Self {
            confidentiality,
            integrity,
            sources,
        }
    }

    /// Returns the confidentiality axis.
    pub const fn confidentiality(self) -> DataClassification {
        self.confidentiality
    }

    /// Returns the integrity axis.
    pub const fn integrity(self) -> Integrity {
        self.integrity
    }

    /// Returns the provenance axis.
    pub const fn sources(self) -> SourceSet {
        self.sources
    }

    /// Least upper bound: the higher confidentiality, the weaker integrity, every source.
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        Self {
            confidentiality: if (self.confidentiality as u8) >= (other.confidentiality as u8) {
                self.confidentiality
            } else {
                other.confidentiality
            },
            integrity: if (self.integrity as u8) <= (other.integrity as u8) {
                self.integrity
            } else {
                other.integrity
            },
            sources: self.sources.union(other.sources),
        }
    }

    /// Returns `true` iff data labelled `self` may flow where `other` is permitted (`self ⊑ other`).
    pub const fn flows_to(self, other: Self) -> bool {
        (self.confidentiality as u8) <= (other.confidentiality as u8)
            && (self.integrity as u8) >= (other.integrity as u8)
            && self.sources.is_subset(other.sources)
    }
}

/// The running label of one agent session: the join of everything it has revealed.
///
/// Its methods only raise it, and its starting floor is an explicit argument rather than a
/// default. Whoever owns a `Trail` (the session) can still assign a new one in its place;
/// code the owner does not trust with that receives a [`Raiser`] instead.
#[derive(Debug, Eq, PartialEq)]
pub struct Trail {
    current: Spoor,
}

impl Trail {
    /// Starts a trail at `floor`, the label of whatever the session already holds that no
    /// wrapped source accounts for (ambient context, unwrapped tools).
    pub const fn new(floor: Spoor) -> Self {
        Self { current: floor }
    }

    /// Returns the current label.
    pub const fn current(&self) -> Spoor {
        self.current
    }

    /// Joins `spoor` into the trail and reports the change.
    pub const fn raise(&mut self, spoor: Spoor) -> Rise {
        let before = self.current;
        self.current = before.join(spoor);
        Rise {
            before,
            after: self.current,
        }
    }

    /// Lends raise-only access: the borrower can read and raise, never replace.
    pub const fn raiser(&mut self) -> Raiser<'_> {
        Raiser { trail: self }
    }
}

/// Raise-only borrow of a [`Trail`].
///
/// The trail sits behind a private field, so a holder cannot assign over it, swap it, or
/// take it; the only mutation reachable is [`Raiser::raise`].
///
/// ```compile_fail,E0616
/// use wolves::{Spoor, Trail};
/// fn reset(mut raiser: wolves::Raiser<'_>) {
///     *raiser.trail = Trail::new(Spoor::PRISTINE);
/// }
/// ```
#[derive(Debug)]
pub struct Raiser<'t> {
    trail: &'t mut Trail,
}

impl Raiser<'_> {
    /// Returns the current label.
    pub const fn current(&self) -> Spoor {
        self.trail.current
    }

    /// Joins `spoor` into the trail and reports the change.
    pub const fn raise(&mut self, spoor: Spoor) -> Rise {
        self.trail.raise(spoor)
    }
}

/// The effect of one [`Trail::raise`]: `before ⊑ after` always holds.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Rise {
    before: Spoor,
    after: Spoor,
}

impl Rise {
    /// Label before the raise.
    pub const fn before(self) -> Spoor {
        self.before
    }

    /// Label after the raise.
    pub const fn after(self) -> Spoor {
        self.after
    }

    /// Returns `true` when the raise changed the trail.
    pub fn changed(self) -> bool {
        self.before != self.after
    }
}

/// Whether a sink keeps data inside the trust boundary or carries it beyond.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Reach {
    /// The sink stays inside the trust boundary (local files, internal stores).
    Local,
    /// The sink carries data across an external boundary (network, third parties).
    External,
}

/// What a sink accepts: the labels whose data may flow into it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Clearance {
    max_confidentiality: DataClassification,
    min_integrity: Integrity,
    barred_sources: SourceSet,
    reach: Reach,
}

impl Clearance {
    /// Admits only data descending from nothing: public, trusted, sourceless, external reach.
    pub const STRICTEST: Self = Self {
        max_confidentiality: DataClassification::Public,
        min_integrity: Integrity::Trusted,
        barred_sources: SourceSet::ALL,
        reach: Reach::External,
    };

    /// Constructs a clearance from its four bounds.
    pub const fn new(
        max_confidentiality: DataClassification,
        min_integrity: Integrity,
        barred_sources: SourceSet,
        reach: Reach,
    ) -> Self {
        Self {
            max_confidentiality,
            min_integrity,
            barred_sources,
            reach,
        }
    }

    /// Returns the configured confidentiality bound.
    ///
    /// For an [`Reach::External`] sink the effective bound is at most
    /// [`DataClassification::Confidential`]; [`Clearance::ceiling`] reports it.
    pub const fn max_confidentiality(self) -> DataClassification {
        self.max_confidentiality
    }

    /// Returns the lowest integrity permitted to steer the sink.
    pub const fn min_integrity(self) -> Integrity {
        self.min_integrity
    }

    /// Returns the sources whose data may never flow into the sink.
    pub const fn barred_sources(self) -> SourceSet {
        self.barred_sources
    }

    /// Returns whether the sink crosses the trust boundary.
    pub const fn reach(self) -> Reach {
        self.reach
    }

    /// The greatest label this clearance admits; `admit(s)` holds iff `s.flows_to(ceiling())`.
    pub const fn ceiling(self) -> Spoor {
        let confidentiality = match self.reach {
            Reach::External => self
                .max_confidentiality
                .strictest_ceiling(DataClassification::Confidential),
            Reach::Local => self.max_confidentiality,
        };
        Spoor {
            confidentiality,
            integrity: self.min_integrity,
            sources: SourceSet::ALL.difference(self.barred_sources),
        }
    }

    /// Meet: admits exactly what both `self` and `other` admit.
    #[must_use]
    pub const fn attenuate(self, other: Self) -> Self {
        Self {
            max_confidentiality: self
                .max_confidentiality
                .strictest_ceiling(other.max_confidentiality),
            min_integrity: if (self.min_integrity as u8) >= (other.min_integrity as u8) {
                self.min_integrity
            } else {
                other.min_integrity
            },
            barred_sources: self.barred_sources.union(other.barred_sources),
            reach: if matches!(self.reach, Reach::External)
                || matches!(other.reach, Reach::External)
            {
                Reach::External
            } else {
                Reach::Local
            },
        }
    }

    /// Checks `spoor` against every bound; a refusal carries the label and this clearance.
    ///
    /// Admission is about flow only. It does not require masking for confidential egress or
    /// check capabilities; [`crate::evaluate_policy`] does, and both must pass.
    pub fn admit(self, spoor: Spoor) -> Result<(), FlowDenial> {
        if spoor.flows_to(self.ceiling()) {
            Ok(())
        } else {
            Err(FlowDenial {
                spoor,
                clearance: self,
            })
        }
    }
}

/// One bound of a [`Clearance`] that a label exceeded.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(tag = "kind", rename_all = "snake_case"))]
pub enum FlowViolation {
    /// The data is more confidential than the sink accepts.
    ConfidentialityAboveClearance {
        /// Confidentiality of the data.
        data: DataClassification,
        /// Highest confidentiality the sink accepts.
        clearance: DataClassification,
    },
    /// Restricted data may never reach an external sink, whatever its clearance says.
    RestrictedBeyondBoundary,
    /// The data is less trustworthy than the sink requires.
    IntegrityBelowClearance {
        /// Integrity of the data.
        data: Integrity,
        /// Lowest integrity the sink accepts.
        required: Integrity,
    },
    /// The data descends from sources barred from the sink.
    BarredSources {
        /// The offending sources (the intersection, never the full provenance).
        sources: SourceSet,
    },
}

impl fmt::Display for FlowViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConfidentialityAboveClearance { data, clearance } => {
                write!(
                    f,
                    "confidentiality {data:?} exceeds clearance {clearance:?}"
                )
            }
            Self::RestrictedBeyondBoundary => {
                f.write_str("restricted data cannot reach an external sink")
            }
            Self::IntegrityBelowClearance { data, required } => write!(
                f,
                "integrity {} is below required {}",
                data.as_str(),
                required.as_str()
            ),
            Self::BarredSources { sources } => {
                write!(f, "{} barred source(s) in provenance", sources.len())
            }
        }
    }
}

/// Refusal from [`Clearance::admit`]: the label and the clearance it exceeded.
///
/// Self-certifying: [`FlowDenial::violations`] is recomputed from the pair, so the record and
/// its explanation cannot disagree. Construction is private to [`Clearance::admit`], which
/// guarantees at least one violation. `Debug` prints the violations, like `Display`, rather
/// than the full provenance, so logging a denial discloses only the offending excess.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub struct FlowDenial {
    spoor: Spoor,
    clearance: Clearance,
}

impl FlowDenial {
    /// Returns the refused label.
    pub const fn spoor(&self) -> Spoor {
        self.spoor
    }

    /// Returns the clearance the label exceeded.
    pub const fn clearance(&self) -> Clearance {
        self.clearance
    }

    /// Iterates the violations in canonical order: confidentiality, boundary, integrity, sources.
    pub fn violations(&self) -> impl Iterator<Item = FlowViolation> + use<> {
        let (spoor, clearance) = (self.spoor, self.clearance);
        let confidentiality = (spoor.confidentiality > clearance.max_confidentiality).then_some(
            FlowViolation::ConfidentialityAboveClearance {
                data: spoor.confidentiality,
                clearance: clearance.max_confidentiality,
            },
        );
        let boundary = (matches!(clearance.reach, Reach::External)
            && spoor.confidentiality == DataClassification::Restricted)
            .then_some(FlowViolation::RestrictedBeyondBoundary);
        let integrity = (spoor.integrity < clearance.min_integrity).then_some(
            FlowViolation::IntegrityBelowClearance {
                data: spoor.integrity,
                required: clearance.min_integrity,
            },
        );
        let barred = spoor.sources.intersect(clearance.barred_sources);
        let sources =
            (!barred.is_empty()).then_some(FlowViolation::BarredSources { sources: barred });
        [confidentiality, boundary, integrity, sources]
            .into_iter()
            .flatten()
    }
}

#[cfg(feature = "serde")]
impl Serialize for FlowDenial {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.violations())
    }
}

impl fmt::Display for FlowDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("flow denied: ")?;
        for (i, violation) in self.violations().enumerate() {
            if i > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{violation}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for FlowDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FlowDenial")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl core::error::Error for FlowDenial {}

#[cfg(test)]
mod tests {
    use alloc::{format, vec, vec::Vec};

    use proptest::prelude::*;

    use super::*;
    use DataClassification::{Confidential, Internal, Public, Restricted};
    use Integrity::{Trusted, Untrusted};

    fn source(index: u8) -> SourceId {
        SourceId::new(index).unwrap()
    }

    fn arb_classification() -> impl Strategy<Value = DataClassification> {
        prop_oneof![
            Just(Public),
            Just(Internal),
            Just(Confidential),
            Just(Restricted)
        ]
    }

    fn arb_integrity() -> impl Strategy<Value = Integrity> {
        prop_oneof![Just(Untrusted), Just(Trusted)]
    }

    // Small source universes make subset relations common enough to exercise the order.
    fn arb_sources() -> impl Strategy<Value = SourceSet> {
        prop_oneof![
            (0u128..16).prop_map(SourceSet),
            (0u128..16).prop_map(|bits| SourceSet(bits << 124)),
            any::<u128>().prop_map(SourceSet),
        ]
    }

    fn arb_spoor() -> impl Strategy<Value = Spoor> {
        (arb_classification(), arb_integrity(), arb_sources())
            .prop_map(|(c, i, s)| Spoor::new(c, i, s))
    }

    fn arb_reach() -> impl Strategy<Value = Reach> {
        prop_oneof![Just(Reach::Local), Just(Reach::External)]
    }

    fn arb_clearance() -> impl Strategy<Value = Clearance> {
        (
            arb_classification(),
            arb_integrity(),
            arb_sources(),
            arb_reach(),
        )
            .prop_map(|(c, i, s, r)| Clearance::new(c, i, s, r))
    }

    #[test]
    fn source_ids_are_bounded_and_sets_iterate_in_index_order() {
        assert_eq!(SourceId::new(127).map(SourceId::index), Some(127));
        assert!(SourceId::new(128).is_none());
        assert!(SourceId::new(u8::MAX).is_none());

        let set = SourceSet::EMPTY
            .with(source(127))
            .with(source(3))
            .with(source(64));
        let order: Vec<u8> = set.iter().map(SourceId::index).collect();
        assert_eq!(order, vec![3, 64, 127]);
        assert_eq!(set.len(), 3);
        assert_eq!(SourceSet::ALL.len(), MAX_SOURCES);
        assert!(SourceSet::EMPTY.is_subset(set));
        assert!(!set.is_subset(SourceSet::single(source(3))));
        assert_eq!(set.difference(SourceSet::single(source(64))).len(), 2);
    }

    #[test]
    fn lethal_trifecta_is_cut_at_the_external_sink() {
        let (web, mail) = (source(0), source(1));
        let page = Spoor::new(Public, Untrusted, SourceSet::single(web));
        let inbox = Spoor::new(Confidential, Trusted, SourceSet::single(mail));
        let context = Spoor::PRISTINE.join(page).join(inbox);
        assert_eq!(context.confidentiality(), Confidential);
        assert_eq!(context.integrity(), Untrusted);

        // An outbound post accepts public, trusted data only.
        let post = Clearance::new(Public, Trusted, SourceSet::EMPTY, Reach::External);
        let denial = post.admit(context).unwrap_err();
        assert_eq!(
            denial.violations().collect::<Vec<_>>(),
            [
                FlowViolation::ConfidentialityAboveClearance {
                    data: Confidential,
                    clearance: Public,
                },
                FlowViolation::IntegrityBelowClearance {
                    data: Untrusted,
                    required: Trusted,
                },
            ]
        );

        // Either leg alone still fails the same sink, so the trifecta never assembles.
        assert!(post.admit(page).is_err());
        assert!(post.admit(inbox).is_err());
        assert_eq!(post.admit(Spoor::PRISTINE), Ok(()));
    }

    #[test]
    fn restricted_never_crosses_an_external_boundary_whatever_the_clearance_says() {
        let vault = Spoor::new(Restricted, Trusted, SourceSet::EMPTY);
        let open = Clearance::new(Restricted, Untrusted, SourceSet::EMPTY, Reach::External);
        assert_eq!(
            open.admit(vault)
                .unwrap_err()
                .violations()
                .collect::<Vec<_>>(),
            [FlowViolation::RestrictedBeyondBoundary]
        );
        let local = Clearance::new(Restricted, Untrusted, SourceSet::EMPTY, Reach::Local);
        assert_eq!(local.admit(vault), Ok(()));
        assert_eq!(open.ceiling().confidentiality(), Confidential);
    }

    #[test]
    fn barred_sources_report_only_the_intersection() {
        let provenance = SourceSet::EMPTY
            .with(source(1))
            .with(source(2))
            .with(source(9));
        let barred = SourceSet::EMPTY.with(source(2)).with(source(40));
        let sink = Clearance::new(Restricted, Untrusted, barred, Reach::Local);
        let denial = sink
            .admit(Spoor::new(Public, Trusted, provenance))
            .unwrap_err();
        assert_eq!(
            denial.violations().collect::<Vec<_>>(),
            [FlowViolation::BarredSources {
                sources: SourceSet::single(source(2)),
            }]
        );
    }

    #[test]
    fn strictest_clearance_admits_only_the_pristine_label() {
        assert_eq!(Clearance::STRICTEST.admit(Spoor::PRISTINE), Ok(()));
        assert_eq!(Clearance::STRICTEST.ceiling(), Spoor::PRISTINE);
        let sourced = Spoor::new(Public, Trusted, SourceSet::single(source(0)));
        assert!(Clearance::STRICTEST.admit(sourced).is_err());
    }

    #[test]
    fn denial_display_names_bounds_without_echoing_provenance() {
        let sink = Clearance::new(Public, Trusted, SourceSet::ALL, Reach::External);
        let context = Spoor::new(Restricted, Untrusted, SourceSet::single(source(77)));
        let text = format!("{}", sink.admit(context).unwrap_err());
        assert_eq!(
            text,
            "flow denied: confidentiality Restricted exceeds clearance Public; \
             restricted data cannot reach an external sink; \
             integrity untrusted is below required trusted; 1 barred source(s) in provenance"
        );
        assert!(!text.contains("77"));
    }

    #[test]
    fn findings_and_unmasked_exposures_map_onto_label_axes() {
        use crate::security::{FindingCategory, SensitiveKind};
        assert!(FindingCategory::PromptInjection.impugns_integrity());
        assert!(FindingCategory::Exploit.impugns_integrity());
        assert!(!FindingCategory::SensitiveExposure.impugns_integrity());

        for credential in [
            SensitiveKind::PrivateKeyPem,
            SensitiveKind::ApiKey,
            SensitiveKind::Jwt,
            SensitiveKind::BearerToken,
        ] {
            assert_eq!(credential.exposure_classification(), Restricted);
        }
        assert_eq!(
            SensitiveKind::PaymentCard.exposure_classification(),
            Confidential
        );
        assert_eq!(SensitiveKind::UsSsn.exposure_classification(), Confidential);
        assert_eq!(SensitiveKind::Email.exposure_classification(), Internal);
    }

    #[test]
    fn trail_starts_at_its_floor_and_rises_by_join() {
        let floor = Spoor::new(Internal, Untrusted, SourceSet::EMPTY);
        let mut trail = Trail::new(floor);
        assert_eq!(trail.current(), floor);
        let rise = trail.raise(Spoor::PRISTINE);
        assert!(!rise.changed());
        let inbox = Spoor::new(Confidential, Trusted, SourceSet::single(source(1)));
        let rise = trail.raise(inbox);
        assert!(rise.changed());
        assert_eq!(rise.before(), floor);
        assert_eq!(rise.after(), floor.join(inbox));
        assert_eq!(trail.current(), rise.after());
    }

    #[test]
    fn raisers_lend_raise_only_access_to_the_owned_trail() {
        let mut trail = Trail::new(Spoor::PRISTINE);
        let web = Spoor::new(Public, Untrusted, SourceSet::single(source(4)));
        {
            let mut raiser = trail.raiser();
            assert_eq!(raiser.current(), Spoor::PRISTINE);
            assert!(raiser.raise(web).changed());
            assert_eq!(raiser.current(), web);
        }
        assert_eq!(trail.current(), web);
    }

    #[test]
    fn denial_debug_reports_violations_not_provenance() {
        let provenance = SourceSet::EMPTY.with(source(9)).with(source(77));
        let sink = Clearance::new(
            Restricted,
            Trusted,
            SourceSet::single(source(9)),
            Reach::Local,
        );
        let denial = sink
            .admit(Spoor::new(Public, Trusted, provenance))
            .unwrap_err();
        let debug = format!("{denial:?}");
        assert_eq!(
            debug,
            "FlowDenial(flow denied: 1 barred source(s) in provenance)"
        );
    }

    proptest! {
        #[test]
        fn trail_never_descends_and_stays_above_its_floor(
            floor in arb_spoor(), raises in proptest::collection::vec(arb_spoor(), 0..16)
        ) {
            let mut trail = Trail::new(floor);
            let mut expected = floor;
            for spoor in raises {
                let rise = trail.raise(spoor);
                prop_assert!(rise.before().flows_to(rise.after()));
                prop_assert!(spoor.flows_to(rise.after()));
                expected = expected.join(spoor);
                prop_assert_eq!(trail.current(), expected);
                prop_assert!(floor.flows_to(trail.current()));
            }
        }

        #[test]
        fn source_sets_agree_with_a_btree_model(
            members in proptest::collection::btree_set(0u8..128, 0..24),
            others in proptest::collection::btree_set(0u8..128, 0..24)
        ) {
            let build = |set: &std::collections::BTreeSet<u8>| {
                set.iter().fold(SourceSet::EMPTY, |acc, &i| acc.with(source(i)))
            };
            let (a, b) = (build(&members), build(&others));
            let listed: Vec<u8> = a.iter().map(SourceId::index).collect();
            prop_assert_eq!(listed, members.iter().copied().collect::<Vec<_>>());
            prop_assert_eq!(a.len(), members.len());
            prop_assert_eq!(a.union(b).len(), members.union(&others).count());
            prop_assert_eq!(a.intersect(b).len(), members.intersection(&others).count());
            prop_assert_eq!(a.difference(b).len(), members.difference(&others).count());
            prop_assert_eq!(a.is_subset(b), members.is_subset(&others));
            for i in 0u8..128 {
                prop_assert_eq!(a.contains(source(i)), members.contains(&i));
            }
        }

        #[test]
        fn join_is_a_semilattice_with_pristine_identity(
            a in arb_spoor(), b in arb_spoor(), c in arb_spoor()
        ) {
            prop_assert_eq!(a.join(b), b.join(a));
            prop_assert_eq!(a.join(b).join(c), a.join(b.join(c)));
            prop_assert_eq!(a.join(a), a);
            prop_assert_eq!(a.join(Spoor::PRISTINE), a);
        }

        #[test]
        fn flow_order_is_a_partial_order_and_join_is_its_least_upper_bound(
            a in arb_spoor(), b in arb_spoor(), c in arb_spoor()
        ) {
            prop_assert!(a.flows_to(a));
            prop_assert!(Spoor::PRISTINE.flows_to(a));
            if a.flows_to(b) && b.flows_to(a) {
                prop_assert_eq!(a, b);
            }
            if a.flows_to(b) && b.flows_to(c) {
                prop_assert!(a.flows_to(c));
            }
            prop_assert!(a.flows_to(a.join(b)) && b.flows_to(a.join(b)));
            prop_assert_eq!(a.join(b).flows_to(c), a.flows_to(c) && b.flows_to(c));
            prop_assert_eq!(a.flows_to(b), a.join(b) == b);
        }

        #[test]
        fn admission_is_exactly_the_principal_ideal_below_the_ceiling(
            clearance in arb_clearance(), s in arb_spoor()
        ) {
            let admitted = clearance.admit(s);
            prop_assert_eq!(admitted.is_ok(), s.flows_to(clearance.ceiling()));
            if let Err(denial) = admitted {
                prop_assert!(denial.violations().next().is_some());
                prop_assert_eq!(denial.spoor(), s);
                prop_assert_eq!(denial.clearance(), clearance);
            }
        }

        #[test]
        fn admission_distributes_over_join_and_is_downward_closed(
            clearance in arb_clearance(), a in arb_spoor(), b in arb_spoor()
        ) {
            prop_assert_eq!(
                clearance.admit(a.join(b)).is_ok(),
                clearance.admit(a).is_ok() && clearance.admit(b).is_ok()
            );
            if a.flows_to(b) && clearance.admit(b).is_ok() {
                prop_assert!(clearance.admit(a).is_ok());
            }
        }

        #[test]
        fn attenuation_admits_exactly_what_both_operands_admit(
            x in arb_clearance(), y in arb_clearance(), s in arb_spoor()
        ) {
            let meet = x.attenuate(y);
            prop_assert_eq!(meet, y.attenuate(x));
            prop_assert_eq!(
                meet.admit(s).is_ok(),
                x.admit(s).is_ok() && y.admit(s).is_ok()
            );
            prop_assert!(meet.ceiling().flows_to(x.ceiling()));
            prop_assert!(meet.ceiling().flows_to(y.ceiling()));
        }

        #[test]
        fn violations_are_canonical_and_each_kind_names_a_real_excess(
            clearance in arb_clearance(), s in arb_spoor()
        ) {
            if let Err(denial) = clearance.admit(s) {
                let rank = |v: &FlowViolation| match v {
                    FlowViolation::ConfidentialityAboveClearance { .. } => 0,
                    FlowViolation::RestrictedBeyondBoundary => 1,
                    FlowViolation::IntegrityBelowClearance { .. } => 2,
                    FlowViolation::BarredSources { .. } => 3,
                };
                let ranks: Vec<u8> = denial.violations().map(|v| rank(&v)).collect();
                prop_assert!(ranks.windows(2).all(|w| w[0] < w[1]));
                for violation in denial.violations() {
                    match violation {
                        FlowViolation::ConfidentialityAboveClearance { data, clearance: max } => {
                            prop_assert!(data > max);
                        }
                        FlowViolation::RestrictedBeyondBoundary => {
                            prop_assert_eq!(s.confidentiality(), Restricted);
                            prop_assert_eq!(clearance.reach(), Reach::External);
                        }
                        FlowViolation::IntegrityBelowClearance { data, required } => {
                            prop_assert!(data < required);
                        }
                        FlowViolation::BarredSources { sources } => {
                            prop_assert!(!sources.is_empty());
                            prop_assert!(sources.is_subset(s.sources()));
                            prop_assert!(sources.is_subset(clearance.barred_sources()));
                        }
                    }
                }
            }
        }
    }
}
