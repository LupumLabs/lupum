//! What a sink accepts, by name.

use core::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize};

use super::{
    Integrity, Lineage, Reach, Sources,
    compact::{self, SourceSet, Spoor},
};
use crate::capability::DataClassification;
#[cfg(feature = "serde")]
use crate::decode;

/// What a sink accepts, with the sources that it bars by name. [`compact::Clearance`] is the one by number.
///
/// It bars a name that nobody has heard of as well as any other. No registry has to know it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Clearance {
    max_confidentiality: DataClassification,
    min_integrity: Integrity,
    barred_sources: Sources,
    reach: Reach,
}

impl Clearance {
    /// Admits only data descending from nothing: public, trusted, sourceless, external reach.
    pub const STRICTEST: Self = Self::new(
        DataClassification::Public,
        Integrity::Trusted,
        Sources::ALL,
        Reach::External,
    );

    /// Constructs a clearance from its four bounds.
    pub const fn new(
        max_confidentiality: DataClassification,
        min_integrity: Integrity,
        barred_sources: Sources,
        reach: Reach,
    ) -> Self {
        Self {
            max_confidentiality,
            min_integrity,
            barred_sources,
            reach,
        }
    }

    /// Returns the configured confidentiality bound. An [`Reach::External`] sink never gets
    /// [`DataClassification::Restricted`] data, whatever this says.
    pub const fn max_confidentiality(&self) -> DataClassification {
        self.max_confidentiality
    }

    /// Returns the lowest integrity permitted to steer the sink.
    pub const fn min_integrity(&self) -> Integrity {
        self.min_integrity
    }

    /// Returns the sources whose data may never flow into the sink.
    pub const fn barred_sources(&self) -> &Sources {
        &self.barred_sources
    }

    /// Returns whether the sink crosses the trust boundary.
    pub const fn reach(&self) -> Reach {
        self.reach
    }

    /// Meet: admits what both `self` and `other` admit.
    ///
    /// If both together bar more than [`MAX_LINEAGE_SOURCES`](super::MAX_LINEAGE_SOURCES) names, the meet
    /// bars every source, and so admits less.
    #[must_use]
    pub fn attenuate(&self, other: &Self) -> Self {
        let bounds = self.numbered().attenuate(other.numbered());
        Self {
            max_confidentiality: bounds.max_confidentiality(),
            min_integrity: bounds.min_integrity(),
            barred_sources: self.barred_sources.union(&other.barred_sources),
            reach: bounds.reach(),
        }
    }

    /// Checks `lineage` against every bound, as [`compact::Clearance::admit`] does.
    pub fn admit(&self, lineage: &Lineage) -> Result<(), FlowDenial> {
        let barred = lineage.sources().intersect(&self.barred_sources);
        // `compact::Clearance` decides. It gets a source only if the lineage has one that is barred.
        let sources = if barred.is_empty() {
            SourceSet::EMPTY
        } else {
            SourceSet::ALL
        };
        let spoor = Spoor::new(lineage.confidentiality(), lineage.integrity(), sources);
        self.numbered()
            .admit(spoor)
            .map_err(|denial| FlowDenial { denial, barred })
    }

    /// The bounds for the numbered kernel. They bar every number, so that any of them means barred.
    const fn numbered(&self) -> compact::Clearance {
        let (level, trust) = (self.max_confidentiality, self.min_integrity);
        compact::Clearance::new(level, trust, SourceSet::ALL, self.reach)
    }
}

/// One bound of a [`Clearance`] that a lineage exceeded. See [`compact::FlowViolation`].
///
/// A name can be the text of a peer. So `Display` and `Debug` only count the barred sources, and the
/// names are in the field, and in the written form, for a host that asks for them.
#[derive(Clone, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(tag = "kind", rename_all = "snake_case"))]
#[non_exhaustive]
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
        /// The offending sources, and not all that the data descends from.
        sources: Sources,
    },
}

impl fmt::Display for FlowViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let unnamed = match *self {
            Self::ConfidentialityAboveClearance { data, clearance } => {
                compact::FlowViolation::ConfidentialityAboveClearance { data, clearance }
            }
            Self::RestrictedBeyondBoundary => compact::FlowViolation::RestrictedBeyondBoundary,
            Self::IntegrityBelowClearance { data, required } => {
                compact::FlowViolation::IntegrityBelowClearance { data, required }
            }
            Self::BarredSources { ref sources } => {
                return match sources.names() {
                    Some(names) => write!(f, "{} barred source(s) in provenance", names.len()),
                    None => f.write_str("every source is barred and in provenance"),
                };
            }
        };
        write!(f, "{unnamed}")
    }
}

impl fmt::Debug for FlowViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FlowViolation")
            .field(&format_args!("{self}"))
            .finish()
    }
}

/// Refusal from [`Clearance::admit`]. It has at least one violation.
///
/// `Debug` prints the violations, like `Display`. Neither has the name of a source.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct FlowDenial {
    denial: compact::FlowDenial,
    // The sources of the lineage that the clearance bars.
    barred: Sources,
}

impl FlowDenial {
    /// Iterates the violations in canonical order: confidentiality, boundary, integrity, sources.
    pub fn violations(&self) -> impl Iterator<Item = FlowViolation> + '_ {
        self.denial.violations().map(|violation| match violation {
            compact::FlowViolation::ConfidentialityAboveClearance { data, clearance } => {
                FlowViolation::ConfidentialityAboveClearance { data, clearance }
            }
            compact::FlowViolation::RestrictedBeyondBoundary => {
                FlowViolation::RestrictedBeyondBoundary
            }
            compact::FlowViolation::IntegrityBelowClearance { data, required } => {
                FlowViolation::IntegrityBelowClearance { data, required }
            }
            compact::FlowViolation::BarredSources { .. } => FlowViolation::BarredSources {
                sources: self.barred.clone(),
            },
        })
    }
}

impl fmt::Display for FlowDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("flow denied: ")?;
        for (index, violation) in self.violations().enumerate() {
            let comma = if index > 0 { "; " } else { "" };
            write!(f, "{comma}{violation}")?;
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

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for Clearance {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "Clearance")]
        struct RawClearance {
            #[serde(deserialize_with = "decode::strictly")]
            max_confidentiality: DataClassification,
            #[serde(deserialize_with = "decode::strictly")]
            min_integrity: Integrity,
            // Named here, so that a missing field is an error and not every source.
            #[serde(deserialize_with = "Sources::deserialize")]
            barred_sources: Sources,
            #[serde(deserialize_with = "decode::strictly")]
            reach: Reach,
        }
        let raw = RawClearance::deserialize(decode::Strict(deserializer))?;
        Ok(Self::new(
            raw.max_confidentiality,
            raw.min_integrity,
            raw.barred_sources,
            raw.reach,
        ))
    }
}

#[cfg(test)]
mod tests {
    use alloc::{format, string::ToString, vec::Vec};

    use proptest::prelude::*;

    use super::{DataClassification::*, Integrity::*, *};
    use crate::lineage::{
        MAX_LINEAGE_SOURCES, SourceRegistry,
        tests::{lineage, lineages, numbered, sources},
    };

    fn sink(class: DataClassification, integrity: Integrity, barred: &[&str]) -> Clearance {
        Clearance::new(class, integrity, sources(barred), Reach::External)
    }

    #[test]
    fn a_denial_has_the_barred_part_of_what_was_read() {
        let barred = |sink: &Clearance, lineage: &Lineage| {
            let denial = sink.admit(lineage).unwrap_err();
            let Some(FlowViolation::BarredSources { sources }) = denial.violations().last() else {
                panic!("{denial}");
            };
            sources
        };
        let read = lineage(Public, Trusted, &["diary", "mail", "web"]);
        let some = sink(Internal, Trusted, &["mail", "web", "stranger"]);
        let all = Clearance::new(Restricted, Untrusted, Sources::ALL, Reach::Local);
        assert_eq!(barred(&some, &read), sources(&["mail", "web"]));
        assert_eq!(&barred(&all, &read), read.sources());
        // Of a lineage that descends from everything, it is what the sink bars.
        assert_eq!(&barred(&some, &Lineage::TOP), some.barred_sources());
        assert_eq!(barred(&all, &Lineage::TOP), Sources::ALL);
    }

    #[test]
    fn the_text_of_a_refusal_has_no_name_that_a_peer_chose() {
        let secret = "sk-proj-abcdefghijklmnopqrstuvwxyz123456";
        let read = lineage(Confidential, Untrusted, &["mail", secret]);
        let denial = Clearance::STRICTEST.admit(&read).unwrap_err();
        let text = "flow denied: confidentiality Confidential exceeds clearance Public; \
                    integrity untrusted is below required trusted; \
                    2 barred source(s) in provenance";
        assert_eq!(denial.to_string(), text);
        assert_eq!(format!("{denial:?}"), format!("FlowDenial({text})"));
        let last = denial.violations().last().unwrap();
        let one = "2 barred source(s) in provenance";
        assert_eq!(last.to_string(), one);
        assert_eq!(format!("{last:?}"), format!("FlowViolation({one})"));

        let denial = Clearance::STRICTEST.admit(&Lineage::TOP);
        let last = denial.unwrap_err().violations().last().unwrap();
        let every = "every source is barred and in provenance";
        assert_eq!(last.to_string(), every);
    }

    #[test]
    fn what_descends_from_nothing_is_never_barred() {
        let nothing = lineage(Public, Trusted, &[]);
        assert_eq!(Clearance::STRICTEST.admit(&nothing), Ok(()));
        let refused = Clearance::STRICTEST.admit(&lineage(Public, Trusted, &["web"]));
        assert_eq!(refused.unwrap_err().violations().count(), 1);
        // A sink that bars nothing takes what descends from every source.
        let open = Clearance::new(Restricted, Untrusted, Sources::EMPTY, Reach::Local);
        assert_eq!(open.admit(&Lineage::TOP), Ok(()));
    }

    #[test]
    fn a_meet_that_bars_too_many_names_bars_every_source() {
        let barring = |first, count| {
            let barred = Sources::new(numbered(first, count)).unwrap();
            Clearance::new(Internal, Untrusted, barred, Reach::Local)
        };
        let half = MAX_LINEAGE_SOURCES / 2;
        let full = barring(0, half).attenuate(&barring(half, half));
        assert_eq!(full, barring(0, MAX_LINEAGE_SOURCES));
        let other = lineage(Public, Trusted, &["other"]);
        assert_eq!(full.admit(&other), Ok(()));
        let over = full.attenuate(&barring(MAX_LINEAGE_SOURCES, 1));
        assert_eq!(over.barred_sources(), &Sources::ALL);
        assert!(over.admit(&other).is_err());
    }

    /// Bars every source, or some of `s0` to `s5`, which are also those of `lineages`.
    fn sinks() -> impl Strategy<Value = Clearance> {
        (lineages(), any::<bool>()).prop_map(|(bounds, external)| {
            Clearance::new(
                bounds.confidentiality(),
                bounds.integrity(),
                bounds.sources().clone(),
                if external {
                    Reach::External
                } else {
                    Reach::Local
                },
            )
        })
    }

    /// `violations` in numbers, in place of names.
    fn in_numbers(denial: &FlowDenial, known: &SourceRegistry) -> Vec<compact::FlowViolation> {
        let number = |violation| match violation {
            FlowViolation::BarredSources { sources } => compact::FlowViolation::BarredSources {
                sources: known.numbers(&sources),
            },
            FlowViolation::RestrictedBeyondBoundary => {
                compact::FlowViolation::RestrictedBeyondBoundary
            }
            FlowViolation::ConfidentialityAboveClearance { data, clearance } => {
                compact::FlowViolation::ConfidentialityAboveClearance { data, clearance }
            }
            FlowViolation::IntegrityBelowClearance { data, required } => {
                compact::FlowViolation::IntegrityBelowClearance { data, required }
            }
        };
        denial.violations().map(number).collect()
    }

    proptest! {
        #[test]
        fn l7_names_decide_as_numbers_do_when_every_name_has_one(
            sink in sinks(), lineage in lineages()
        ) {
            let known = SourceRegistry::new(numbered(0, 6)).unwrap();
            let barred = known.numbers(sink.barred_sources());
            let numbered = compact::Clearance::new(
                sink.max_confidentiality(), sink.min_integrity(), barred, sink.reach(),
            );
            let by_number = numbered.admit(known.resolve(&lineage));
            let by_name = sink.admit(&lineage);
            prop_assert_eq!(
                by_name.map_err(|denial| in_numbers(&denial, &known)),
                by_number.map_err(|denial| denial.violations().collect::<Vec<_>>())
            );
        }

        #[test]
        fn l7_a_meet_admits_what_both_admit(a in sinks(), b in sinks(), lineage in lineages()) {
            let both = a.attenuate(&b);
            prop_assert_eq!(&both, &b.attenuate(&a));
            prop_assert_eq!(&a.attenuate(&a), &a);
            prop_assert_eq!(&a.attenuate(&Clearance::STRICTEST), &Clearance::STRICTEST);
            let admitted = a.admit(&lineage).is_ok() && b.admit(&lineage).is_ok();
            prop_assert_eq!(both.admit(&lineage).is_ok(), admitted);
        }
    }

    #[cfg(feature = "serde")]
    mod wire {
        use super::*;

        fn read(json: &str) -> Result<Clearance, serde_json::Error> {
            serde_json::from_str(json)
        }

        #[test]
        fn a_clearance_has_one_written_form() {
            for (value, json) in [
                (
                    sink(Internal, Untrusted, &["web", "mail"]),
                    r#"{"max_confidentiality":"internal","min_integrity":"untrusted","barred_sources":["mail","web"],"reach":"external"}"#,
                ),
                (
                    Clearance::STRICTEST,
                    r#"{"max_confidentiality":"public","min_integrity":"trusted","barred_sources":null,"reach":"external"}"#,
                ),
            ] {
                assert_eq!(serde_json::to_string(&value).unwrap(), json);
                assert_eq!(read(json).unwrap(), value);
            }
        }

        #[test]
        fn a_clearance_that_does_not_say_what_it_bars_is_refused() {
            let json = r#"{"max_confidentiality":"internal","min_integrity":"untrusted","reach":"external"}"#;
            assert!(read(json).is_err());
            let barring = |sources: &str| {
                let end = format!(r#","barred_sources":{sources}}}"#);
                read(&json.replace('}', &end))
            };
            assert!(barring("[]").is_ok());
            for sources in [r#"["Web"]"#, r#""web""#, "[0]", "{}"] {
                assert!(barring(sources).is_err(), "{sources}");
            }
            let names = |count| format!("{:?}", alloc::vec!["web"; count]);
            assert!(barring(&names(MAX_LINEAGE_SOURCES)).is_ok());
            assert!(barring(&names(MAX_LINEAGE_SOURCES + 1)).is_err());
        }

        #[test]
        fn a_violation_is_written_with_names() {
            let denial = sink(Restricted, Untrusted, &["web"]).admit(&Lineage::TOP);
            let violations: Vec<_> = denial.unwrap_err().violations().collect();
            let json = r#"[{"kind":"restricted_beyond_boundary"},{"kind":"barred_sources","sources":["web"]}]"#;
            assert_eq!(serde_json::to_string(&violations).unwrap(), json);
        }
    }
}
