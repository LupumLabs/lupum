//! What a relay says to another process: how it is written, read, and admitted.

use alloc::{borrow::ToOwned, boxed::Box, string::String};
use core::fmt;

use serde::{
    Deserialize, Deserializer, Serialize,
    de::{Error, MapAccess, SeqAccess, Visitor, value::MapAccessDeserializer},
};

use super::{Bounds, MAX_BOUNDS_SOURCES, MAX_BOUNDS_TOOLS, Relay, RelayError, fits, fitted};
use crate::{
    decode,
    lineage::{Clearance, Integrity, Lineage, Reach, SourceName, Sources, Trail},
    policy::{
        BudgetCeiling, Capability, CapabilitySet, DataClassification, PolicyGrant, PrincipalId,
        ToolAccessMode, ToolPolicy, is_valid_tool_name,
    },
    scope::ScopeSet,
};

/// Relay as one process states it to another. It carries no authority until a parent admits it.
///
/// So it gives no bounds, and is no parent for another. Who claims to have issued it is enough to find its own:
///
/// ```compile_fail,E0599
/// fn unchecked(claim: &wolves::relay::RelayClaim) -> &wolves::relay::Bounds {
///     claim.bounds()
/// }
/// ```
/// ```compile_fail,E0308
/// fn unchecked(claim: wolves::relay::RelayClaim) -> wolves::relay::Relay {
///     claim
/// }
/// ```
///
/// Decoding refuses unknown and repeated fields and every value that code could not construct, and
/// keeps no text or list beyond the limit of its type. Its errors never quote the input. Two duties
/// stay with the host: it refuses more than [`MAX_RELAY_BYTES`](super::MAX_RELAY_BYTES) before
/// parsing, and does not pass on what the format's parser says by itself.
///
/// A claim is not authenticated. A sender could leave out a floor that the delegator only added on
/// request, so a host that relies on one has the envelope signed.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RelayClaim {
    issuer: PrincipalId,
    bounds: Bounds,
}

impl Relay {
    /// Returns what to send to the process of the delegate.
    pub fn claim(&self) -> RelayClaim {
        let Self { issuer, bounds } = self.clone();
        RelayClaim { issuer, bounds }
    }
}

impl RelayClaim {
    /// Returns who claims to have issued the relay, which tells the host which parent to use.
    pub const fn issuer(&self) -> &PrincipalId {
        &self.issuer
    }

    /// Returns the principal that the claim is for.
    pub const fn principal(&self) -> &PrincipalId {
        self.bounds.principal()
    }

    /// Turns the claim into a [`Relay`] if `parent` could have delegated it.
    ///
    /// `trail` is the current trail of the parent's principal. It joins the floor, as does the
    /// parent's floor, because raising a floor is always safe. Every other axis must be within the
    /// parent's bounds as it is.
    ///
    /// Checks the issuer, then the axes.
    pub fn admit(self, parent: &Relay, trail: &Trail) -> Result<Relay, RelayError> {
        let Self { issuer, mut bounds } = self;
        if issuer != *parent.bounds.principal() {
            return Err(RelayError::WrongIssuer);
        }
        let known = parent.bounds.floor.join(trail.current());
        bounds.floor = fitted(bounds.floor.join(&known));

        let axes: Box<[_]> = bounds.excess_over(&parent.bounds).collect();
        if !axes.is_empty() {
            return Err(RelayError::Exceeds { axes });
        }
        Ok(Relay { issuer, bounds })
    }
}

impl<'de> Deserialize<'de> for RelayClaim {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        // `serde` and the format may quote the peer's input in their errors.
        let malformed = || D::Error::custom("malformed relay claim");
        let raw = RawRelay::deserialize(decode::Strict(deserializer)).map_err(|_| malformed())?;
        raw.check().ok_or_else(malformed)
    }
}

// Mirrors of the serialized form, because the types in the pinned modules either do not decode or
// decode without a limit.

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "RelayClaim")]
struct RawRelay {
    #[serde(deserialize_with = "decode::principal")]
    issuer: PrincipalId,
    #[serde(deserialize_with = "decode::strictly")]
    bounds: RawBounds,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "Bounds")]
struct RawBounds {
    #[serde(deserialize_with = "decode::strictly")]
    grant: RawGrant,
    writes: ScopeSet,
    #[serde(deserialize_with = "decode::strictly")]
    clearance: RawClearance,
    // With at most as many names as any lineage has. `check` refuses those that no bounds hold.
    floor: Lineage,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "PolicyGrant")]
struct RawGrant {
    #[serde(deserialize_with = "decode::principal")]
    principal: PrincipalId,
    #[serde(deserialize_with = "capabilities")]
    capabilities: CapabilitySet,
    #[serde(deserialize_with = "decode::strictly")]
    max_egress_classification: DataClassification,
    #[serde(deserialize_with = "decode::strictly")]
    tool_policy: RawToolPolicy,
    #[serde(deserialize_with = "decode::strictly")]
    budget: BudgetCeiling,
}

fn capabilities<'de, D: Deserializer<'de>>(deserializer: D) -> Result<CapabilitySet, D::Error> {
    type Atoms = decode::Bounded<decode::Strictly<Capability>, { Capability::ALL.len() }>;
    let atoms = Atoms::deserialize(deserializer)?.0.into_iter();
    Ok(atoms.fold(CapabilitySet::EMPTY, |set, atom| set.with(atom.0)))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "ToolPolicy")]
struct RawToolPolicy {
    #[serde(deserialize_with = "decode::strictly")]
    mode: RawToolMode,
    max_arg_bytes: usize,
}

type ToolNames = decode::Bounded<ToolName, MAX_BOUNDS_TOOLS>;

/// `ToolAccessMode` before the tag and the list are matched up. Decoded as a tagged enum, a list
/// that precedes its tag would be buffered whole.
struct RawToolMode {
    mode: ToolModeTag,
    tools: Option<ToolNames>,
}

impl<'de> Deserialize<'de> for RawToolMode {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Fields;

        impl<'de> Visitor<'de> for Fields {
            type Value = RawToolMode;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a tool mode")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<RawToolMode, A::Error> {
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields, rename = "ToolAccessMode")]
                struct Named {
                    #[serde(deserialize_with = "decode::strictly")]
                    mode: ToolModeTag,
                    // May be left out, and is a list when it is not.
                    #[serde(default, deserialize_with = "listed")]
                    tools: Option<ToolNames>,
                }
                fn listed<'de, D: Deserializer<'de>>(
                    deserializer: D,
                ) -> Result<Option<ToolNames>, D::Error> {
                    ToolNames::deserialize(deserializer).map(Some)
                }
                let Named { mode, tools } = Named::deserialize(MapAccessDeserializer::new(map))?;
                Ok(RawToolMode { mode, tools })
            }

            // Without field names, `DenyAll` is written as its tag alone.
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<RawToolMode, A::Error> {
                let mode = seq
                    .next_element()?
                    .ok_or_else(|| A::Error::invalid_length(0, &self))?;
                let tools = match mode {
                    ToolModeTag::DenyAll => None,
                    ToolModeTag::AllowList | ToolModeTag::DenyList => seq.next_element()?,
                };
                Ok(RawToolMode { mode, tools })
            }
        }

        deserializer.deserialize_struct("ToolAccessMode", &["mode", "tools"], Fields)
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", rename = "ToolAccessMode")]
enum ToolModeTag {
    DenyAll,
    AllowList,
    DenyList,
}

struct ToolName(String);

impl<'de> Deserialize<'de> for ToolName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a tool name", |raw| {
            is_valid_tool_name(raw)
                .then(|| Self(raw.to_owned()))
                .ok_or("invalid tool name")
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "Clearance")]
struct RawClearance {
    #[serde(deserialize_with = "decode::strictly")]
    max_confidentiality: DataClassification,
    #[serde(deserialize_with = "decode::strictly")]
    min_integrity: Integrity,
    // A missing field is an error, unlike with a plain `Option`.
    #[serde(deserialize_with = "Option::deserialize")]
    barred_sources: Option<decode::Bounded<SourceName, MAX_BOUNDS_SOURCES>>,
    #[serde(deserialize_with = "decode::strictly")]
    reach: Reach,
}

impl RawRelay {
    fn check(self) -> Option<RelayClaim> {
        let RawBounds {
            grant,
            writes,
            clearance,
            floor,
        } = self.bounds;
        let RawToolMode { mode, tools } = grant.tool_policy.mode;
        let names = |tools: ToolNames| tools.0.into_iter().map(|name| name.0).collect();
        let mode = match (mode, tools) {
            (ToolModeTag::DenyAll, None) => ToolAccessMode::DenyAll,
            // No tool at all is `DenyAll`, and `Bounds` writes nothing else for it.
            (ToolModeTag::AllowList, Some(tools)) if !tools.0.is_empty() => {
                ToolAccessMode::AllowList(names(tools))
            }
            (ToolModeTag::DenyList, Some(tools)) => ToolAccessMode::DenyList(names(tools)),
            _ => return None,
        };
        let grant = PolicyGrant {
            principal: grant.principal,
            capabilities: grant.capabilities,
            max_egress_classification: grant.max_egress_classification,
            tool_policy: ToolPolicy {
                mode,
                max_arg_bytes: grant.tool_policy.max_arg_bytes,
            },
            budget: grant.budget,
        };
        let barred = match clearance.barred_sources {
            Some(decode::Bounded(names)) => Sources::new(names).ok()?,
            None => Sources::ALL,
        };
        // No bounds name more, so nobody has written this. [`MAX_RELAY_BYTES`](super::MAX_RELAY_BYTES) counts on it.
        if !fits(floor.sources()) {
            return None;
        }
        let clearance = Clearance::new(
            clearance.max_confidentiality,
            clearance.min_integrity,
            barred,
            clearance.reach,
        );
        Some(RelayClaim {
            issuer: self.issuer,
            bounds: Bounds::new(grant, writes, clearance, floor).ok()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeSet, format, string::ToString, vec, vec::Vec};

    use proptest::{collection, prelude::*};
    use serde_json::{Value, json};

    use super::*;
    use crate::{
        lineage::{MAX_LINEAGE_SOURCES, MAX_SOURCE_NAME_BYTES},
        policy::{MAX_PRINCIPAL_ID_BYTES, MAX_TOOL_ARG_BYTES, MAX_TOOL_NAME_BYTES},
        relay::{
            Axis, MAX_RELAY_BYTES,
            tests::{arb_bounds, arb_crowded, middling, sources},
        },
        scope::{MAX_LEASE_SCOPES, MAX_SCOPE_PATH_BYTES, MAX_SCOPE_SEGMENT_BYTES, PathScope},
    };

    fn named(names: &[&str]) -> Sources {
        Sources::new(names.iter().map(|name| SourceName::new(name).unwrap())).unwrap()
    }

    fn decode(value: &Value) -> Result<RelayClaim, serde_json::Error> {
        serde_json::from_str(&value.to_string())
    }

    /// A lead, and the JSON of the claim of a relay from it to a worker.
    fn relayed() -> (Relay, Value) {
        let lead = Relay::root(middling("lead"));
        let worker = lead
            .delegate(&lead.start_trail(), &middling("worker"))
            .unwrap();
        (lead, serde_json::to_value(worker.claim()).unwrap())
    }

    #[test]
    fn the_serialized_form_is_readable_and_admitted_unchanged() {
        let (lead, json) = relayed();
        let expected = json!({
            "issuer": "lead",
            "bounds": {
                "grant": {
                    "principal": "worker",
                    "capabilities": ["tool_invoke", "data_egress"],
                    "max_egress_classification": "internal",
                    "tool_policy": {
                        "mode": { "mode": "allow_list", "tools": ["read", "search"] },
                        "max_arg_bytes": 1024
                    },
                    "budget": {
                        "max_cost_micro_usd": 1000, "max_tokens": 100, "max_tool_calls": 4
                    }
                },
                "writes": ["docs", "engine"],
                "clearance": {
                    "max_confidentiality": "internal", "min_integrity": "untrusted",
                    "barred_sources": ["s7"], "reach": "external"
                },
                "floor": {
                    "confidentiality": "internal", "integrity": "trusted", "sources": ["s1"]
                }
            }
        });
        assert_eq!(json, expected);
        let claim = decode(&json).unwrap();
        assert_eq!(claim.issuer().as_str(), "lead");
        assert_eq!(claim.principal().as_str(), "worker");
        let admitted = claim.admit(&lead, &lead.start_trail()).unwrap();
        let again = admitted.claim();
        assert_eq!(serde_json::to_value(&again).unwrap(), json);
    }

    #[test]
    fn r6_widening_any_axis_is_refused_by_name() {
        let widened = [
            (
                "/bounds/grant/capabilities",
                json!(["agent_loop"]),
                Axis::Capabilities,
            ),
            (
                "/bounds/grant/max_egress_classification",
                json!("confidential"),
                Axis::Egress,
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "deny_list", "tools": [] }),
                Axis::Tools,
            ),
            (
                "/bounds/grant/tool_policy/mode/tools",
                json!(["read", "shell"]),
                Axis::Tools,
            ),
            (
                "/bounds/grant/tool_policy/max_arg_bytes",
                json!(1025),
                Axis::Tools,
            ),
            (
                "/bounds/grant/budget/max_cost_micro_usd",
                json!(1001),
                Axis::Budget,
            ),
            ("/bounds/grant/budget/max_tokens", json!(null), Axis::Budget),
            ("/bounds/grant/budget", json!({}), Axis::Budget),
            (
                "/bounds/writes",
                json!(["engine", "docs", "src"]),
                Axis::Writes,
            ),
            ("/bounds/writes", json!(["Engine"]), Axis::Writes),
            ("/bounds/writes", json!(["/"]), Axis::Writes),
            (
                "/bounds/clearance/max_confidentiality",
                json!("restricted"),
                Axis::Clearance,
            ),
            (
                "/bounds/clearance/barred_sources",
                json!([]),
                Axis::Clearance,
            ),
            ("/bounds/clearance/reach", json!("local"), Axis::Clearance),
        ];
        for (pointer, value, axis) in widened {
            let (lead, mut json) = relayed();
            *json.pointer_mut(pointer).unwrap() = value;
            let refused = decode(&json).unwrap().admit(&lead, &lead.start_trail());
            let axes = [axis].into();
            assert_eq!(refused, Err(RelayError::Exceeds { axes }), "{pointer}");
        }
    }

    #[test]
    fn r6_a_lowered_floor_is_raised_back_to_what_the_parent_has_read() {
        let (lead, mut json) = relayed();
        json["bounds"]["floor"] =
            json!({ "confidentiality": "public", "integrity": "trusted", "sources": [] });
        let mut trail = lead.start_trail();
        trail.raise(&Lineage::new(
            DataClassification::Public,
            Integrity::Untrusted,
            sources([3]),
        ));
        let admitted = decode(&json).unwrap().admit(&lead, &trail).unwrap();
        assert_eq!(admitted.bounds().floor(), trail.current());
    }

    #[test]
    fn a_trail_below_the_parents_floor_does_not_lower_the_claims() {
        let (lead, mut json) = relayed();
        json["bounds"]["floor"] =
            json!({ "confidentiality": "public", "integrity": "trusted", "sources": [] });
        let stale = Trail::new(Lineage::PRISTINE);
        let admitted = decode(&json).unwrap().admit(&lead, &stale).unwrap();
        assert_eq!(admitted.bounds().floor(), lead.bounds().floor());
    }

    #[test]
    fn a_claim_belongs_to_the_parent_that_issued_it() {
        let (lead, mut json) = relayed();
        json["issuer"] = json!("mallory");
        json["bounds"]["writes"] = json!(["/"]);
        let refused = decode(&json).unwrap().admit(&lead, &lead.start_trail());
        assert_eq!(refused, Err(RelayError::WrongIssuer));
    }

    #[test]
    fn a_source_has_one_name_wherever_a_claim_is_read() {
        let barring = |name: &str| {
            let clearance = Clearance::new(
                DataClassification::Internal,
                Integrity::Untrusted,
                named(&[name]),
                Reach::External,
            );
            let Bounds { grant, writes, .. } = middling("lead");
            Relay::root(Bounds::new(grant, writes, clearance, Lineage::PRISTINE).unwrap())
        };
        let (_, json) = relayed();
        let claim = decode(&json).unwrap();
        let parent = barring("s7");
        let admitted = claim.clone().admit(&parent, &parent.start_trail());
        let bounds = admitted.unwrap().bounds;
        assert_eq!(bounds.floor().sources(), &named(&["s1"]));
        assert_eq!(bounds.clearance().barred_sources(), &named(&["s7"]));

        // This parent bars a source that the claim does not.
        let axes = [Axis::Clearance].into();
        let parent = barring("s1");
        assert_eq!(
            claim.admit(&parent, &parent.start_trail()),
            Err(RelayError::Exceeds { axes })
        );
    }

    #[test]
    fn a_name_that_nobody_here_has_heard_of_counts_as_it_is() {
        let (lead, mut json) = relayed();
        json["bounds"]["floor"]["sources"] = json!(["s1", "stranger"]);
        json["bounds"]["clearance"]["barred_sources"] = json!(["s7", "stranger"]);
        let claim = decode(&json).unwrap();
        let bounds = claim.admit(&lead, &lead.start_trail()).unwrap().bounds;
        assert_eq!(bounds.floor().sources(), &named(&["s1", "stranger"]));
        let clearance = bounds.clearance();
        assert_eq!(clearance.barred_sources(), &named(&["s7", "stranger"]));

        // The delegator barred the stranger, so what it wrote is refused here as well, and nothing else is.
        let written = |name: &str| {
            let (level, trust) = (DataClassification::Public, Integrity::Trusted);
            Lineage::new(level, trust, named(&[name]))
        };
        assert!(clearance.admit(&written("stranger")).is_err());
        assert!(clearance.admit(&written("s7")).is_err());
        assert!(clearance.admit(&written("s2")).is_ok());
    }

    #[test]
    fn a_host_passes_on_what_it_was_told() {
        let (lead, mut json) = relayed();
        json["bounds"]["floor"]["sources"] = json!(["b-floor", "s1"]);
        json["bounds"]["clearance"]["barred_sources"] = json!(["a-barred", "b-floor", "s7"]);
        let claim = decode(&json).unwrap();
        let relay = claim.admit(&lead, &lead.start_trail()).unwrap();
        assert_eq!(serde_json::to_value(relay.claim()).unwrap(), json);

        // The worker's own delegate, seen by the same host.
        json["issuer"] = json!("worker");
        json["bounds"]["grant"]["principal"] = json!("helper");
        let under = |json: &Value| {
            let claim = decode(json).unwrap();
            claim.admit(&relay, &relay.start_trail()).map(|_| ())
        };
        assert_eq!(under(&json), Ok(()));
        // It may not leave out a name that only the worker was told to bar.
        json["bounds"]["clearance"]["barred_sources"] = json!(["b-floor", "s7"]);
        let axes = [Axis::Clearance].into();
        assert_eq!(under(&json), Err(RelayError::Exceeds { axes }));
    }

    #[test]
    fn every_source_is_claimed_as_that_and_not_as_none() {
        let lead = Relay::root(middling("lead"));
        let mut request = middling("worker");
        request.floor = Lineage::TOP;
        request.clearance = Clearance::STRICTEST;
        let relay = lead.delegate(&lead.start_trail(), &request).unwrap();
        let claim = relay.claim();
        let json = serde_json::to_value(&claim).unwrap();
        assert_eq!(json["bounds"]["floor"]["sources"], json!(null));
        let barred = &json["bounds"]["clearance"]["barred_sources"];
        assert_eq!(barred, &json!(null));

        assert_eq!(decode(&json).unwrap(), claim);
        let bounds = claim.admit(&lead, &lead.start_trail()).unwrap().bounds;
        assert_eq!(bounds.floor().sources(), &Sources::ALL);
        assert_eq!(bounds.clearance().barred_sources(), &Sources::ALL);
        assert!(bounds.is_within(relay.bounds()));
    }

    #[test]
    fn barred_names_have_one_order_and_no_repeats() {
        let (_, mut json) = relayed();
        json["bounds"]["clearance"]["barred_sources"] = json!(["s7", "s1", "s7"]);
        let claim = decode(&json).unwrap();
        json["bounds"]["clearance"]["barred_sources"] = json!(["s1", "s7"]);
        assert_eq!(serde_json::to_value(&claim).unwrap(), json);
        assert_eq!(claim, decode(&json).unwrap());
    }

    #[test]
    fn a_claim_names_no_more_sources_than_bounds_do() {
        let names = |from: usize, to: usize| (from..to).map(|i| format!("n{i:03}"));
        let claimed = |floor: Value, barred: Value| {
            let (_, mut json) = relayed();
            json["bounds"]["floor"]["sources"] = floor;
            json["bounds"]["clearance"]["barred_sources"] = barred;
            decode(&json).is_ok()
        };
        let list = |from: usize, to: usize| json!(names(from, to).collect::<Vec<_>>());
        let most = MAX_BOUNDS_SOURCES;
        // Each side has a limit of its own, whatever the other names.
        for other in [json!([]), json!(null), list(0, most), list(most, 2 * most)] {
            assert!(claimed(list(0, most), other.clone()));
            assert!(claimed(other.clone(), list(0, most)));
            assert!(!claimed(list(0, most + 1), other.clone()));
            assert!(!claimed(other, list(0, most + 1)));
        }
    }

    #[test]
    fn hostile_claims_fail_closed_with_one_message() {
        let secret = "sk-proj-abcdef";
        let names = |count: usize| (0..count).map(|i| format!("t{i}")).collect::<Vec<_>>();
        let hostile = [
            ("/issuer", json!("a b")),
            ("/issuer", json!("a".repeat(129))),
            ("/issuer", json!(null)),
            ("/bounds", json!([])),
            ("/bounds", json!(secret)),
            ("/bounds/grant/principal", json!("")),
            ("/bounds/grant/capabilities", json!([secret])),
            ("/bounds/grant/capabilities", json!(vec!["agent_loop"; 9])),
            ("/bounds/grant/tool_policy/max_arg_bytes", json!(0)),
            ("/bounds/grant/tool_policy/max_arg_bytes", json!(-1)),
            ("/bounds/grant/tool_policy/max_arg_bytes", json!(1.5)),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "allow_list" }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "deny_list" }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "allow_all" }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "deny_all", "tools": ["read"] }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "deny_all", "tools": [] }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "deny_all", "tools": null }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "allow_list", "tools": [] }),
            ),
            (
                "/bounds/grant/tool_policy/mode",
                json!({ "mode": "allow_list", "tools": null }),
            ),
            ("/bounds/grant/tool_policy/mode/tools", json!(["a b"])),
            (
                "/bounds/grant/tool_policy/mode/tools",
                json!(names(MAX_BOUNDS_TOOLS + 1)),
            ),
            ("/bounds/grant/budget", json!({ "max_dollars": 1 })),
            ("/bounds/writes", json!(["../etc"])),
            ("/bounds/writes", json!(names(MAX_LEASE_SCOPES + 1))),
            ("/bounds/floor/sources", json!([1])),
            ("/bounds/floor/sources", json!([format!("{secret} ")])),
            (
                "/bounds/floor/sources",
                json!(vec!["s1"; MAX_LINEAGE_SOURCES + 1]),
            ),
            ("/bounds/clearance/barred_sources", json!([7])),
            ("/bounds/clearance/barred_sources", json!([""])),
            (
                "/bounds/clearance/barred_sources",
                json!(vec!["s7"; MAX_BOUNDS_SOURCES + 1]),
            ),
            ("/bounds/floor/integrity", json!(secret)),
        ];
        for (pointer, value) in hostile {
            let (_, mut json) = relayed();
            *json.pointer_mut(pointer).unwrap() = value.clone();
            let error = decode(&json).unwrap_err().to_string();
            assert!(
                error.starts_with("malformed relay claim"),
                "{pointer} {error}"
            );
            assert!(!error.contains("proj"), "{pointer} {error}");
        }

        let (_, json) = relayed();
        let text = json.to_string();
        for (field, twice) in [
            (r#""issuer":"lead""#, r#""issuer":"lead","issuer":"root""#),
            (r#""writes":"#, r#""writes":["/"],"writes":"#),
            (r#""issuer":"lead""#, r#""issuer":"lead","sk-proj":1"#),
        ] {
            assert!(text.contains(field));
            let error = serde_json::from_str::<RelayClaim>(&text.replace(field, twice))
                .unwrap_err()
                .to_string();
            assert!(error.starts_with("malformed relay claim"), "{error}");
        }
    }

    #[test]
    fn nothing_but_a_limit_of_the_budget_may_be_left_out() {
        for object in [
            "",
            "/bounds",
            "/bounds/grant",
            "/bounds/grant/tool_policy",
            "/bounds/grant/tool_policy/mode",
            "/bounds/clearance",
            "/bounds/floor",
        ] {
            let (_, whole) = relayed();
            for field in whole.pointer(object).unwrap().as_object().unwrap().keys() {
                let mut json = whole.clone();
                let fields = json.pointer_mut(object).unwrap().as_object_mut();
                fields.unwrap().remove(field);
                assert!(decode(&json).is_err(), "{object}/{field}");
            }
        }
    }

    #[test]
    fn a_tool_list_ahead_of_its_mode_is_not_buffered() {
        // Were the list buffered until its tag, the invalid tail would be reached first.
        let (_, json) = relayed();
        let tools = vec![r#""t""#; MAX_BOUNDS_TOOLS + 1].join(",");
        let mode = json["bounds"]["grant"]["tool_policy"]["mode"].to_string();
        let ahead = format!(r#"{{"tools":[{tools},!!!],"mode":"allow_list"}}"#);
        let error = serde_json::from_str::<RawToolMode>(&ahead).err().unwrap();
        assert!(error.to_string().starts_with("more than 256 elements"));

        let short = r#"{"tools":["read","search"],"mode":"allow_list"}"#;
        let reordered = json.to_string().replace(&mode, short);
        let claim: RelayClaim = serde_json::from_str(&reordered).unwrap();
        assert_eq!(claim, decode(&json).unwrap());
    }

    #[test]
    fn a_tool_name_is_measured_before_it_is_copied() {
        let read = |raw: &str| ToolName::deserialize(decode::tests::Lent(raw)).map(|name| name.0);
        let longest = "t".repeat(MAX_TOOL_NAME_BYTES);
        assert_eq!(read(&longest).unwrap(), longest);
        assert!(read(&format!("{longest}t")).is_err());
        assert!(read("a b").is_err());
    }

    #[test]
    fn the_largest_claim_fits_its_byte_limit_and_decodes() {
        let long = "p".repeat(MAX_PRINCIPAL_ID_BYTES);
        let mut grant = PolicyGrant::deny_all(PrincipalId::new(long).unwrap());
        grant.capabilities = CapabilitySet::ALL;
        grant.max_egress_classification = DataClassification::Confidential;
        let tools: BTreeSet<String> = (0..MAX_BOUNDS_TOOLS)
            .map(|i| format!("{i:0>width$}", width = MAX_TOOL_NAME_BYTES))
            .collect();
        grant.tool_policy.mode = ToolAccessMode::AllowList(tools);
        grant.tool_policy.max_arg_bytes = MAX_TOOL_ARG_BYTES;
        grant.budget = BudgetCeiling {
            max_cost_micro_usd: Some(u64::MAX),
            max_tokens: Some(u32::MAX),
            max_tool_calls: Some(u16::MAX),
        };
        let writes = ScopeSet::new((0..MAX_LEASE_SCOPES).map(|i| {
            let long = "s".repeat(MAX_SCOPE_SEGMENT_BYTES);
            let path = format!("{i:0>254}/{long}/{long}/{long}/s");
            assert_eq!(path.len(), MAX_SCOPE_PATH_BYTES);
            PathScope::parse(path).unwrap()
        }))
        .unwrap();
        let long = |id: usize| format!("{id:0>width$}", width = MAX_SOURCE_NAME_BYTES);
        let named = |ids: core::ops::Range<usize>| {
            Sources::new(ids.map(|id| SourceName::new(long(id)).unwrap())).unwrap()
        };
        let clearance = Clearance::new(
            DataClassification::Confidential,
            Integrity::Untrusted,
            named(0..MAX_BOUNDS_SOURCES),
            Reach::External,
        );
        let floor = Lineage::new(
            DataClassification::Confidential,
            Integrity::Untrusted,
            named(MAX_BOUNDS_SOURCES..2 * MAX_BOUNDS_SOURCES),
        );
        let relay = Relay::root(Bounds::new(grant, writes, clearance, floor).unwrap());
        let json = serde_json::to_string(&relay.claim()).unwrap();
        assert!(json.len() <= MAX_RELAY_BYTES, "{}", json.len());
        let claim: RelayClaim = serde_json::from_str(&json).unwrap();
        assert_eq!(claim.admit(&relay, &relay.start_trail()), Ok(relay));
    }

    proptest! {
        #[test]
        fn r5_a_delegated_relay_survives_the_wire(
            parent in arb_bounds("lead"),
            request in arb_bounds("worker"),
            read in collection::vec(arb_bounds("x"), 0..3)
        ) {
            let lead = Relay::root(parent);
            let mut trail = lead.start_trail();
            for bounds in read {
                trail.raise(bounds.floor());
            }
            let relay = lead.delegate(&trail, &request).unwrap();
            let json = serde_json::to_string(&relay.claim()).unwrap();
            let claim: RelayClaim = serde_json::from_str(&json).unwrap();
            prop_assert_eq!(claim.admit(&lead, &trail), Ok(relay));
        }

        #[test]
        fn r5_a_relay_with_as_many_sources_as_there_can_be_survives_the_wire(
            parent in arb_crowded(), request in arb_crowded(), read in arb_crowded()
        ) {
            let lead = Relay::root(parent);
            let mut trail = lead.start_trail();
            trail.raise(read.floor());
            let relay = lead.delegate(&trail, &request).unwrap();
            let json = serde_json::to_string(&relay.claim()).unwrap();
            let claim: RelayClaim = serde_json::from_str(&json).unwrap();
            prop_assert_eq!(claim.admit(&lead, &trail), Ok(relay));
        }

        #[test]
        fn r8_a_crowded_claim_is_admitted_exactly_if_it_is_within(
            parent in arb_crowded(), claimed in arb_crowded(), read in arb_crowded()
        ) {
            let lead = Relay::root(parent);
            let trail = Trail::new(read.floor);
            let forged = Relay { issuer: lead.bounds().principal().clone(), bounds: claimed };
            let is_within = forged.bounds.excess_over(lead.bounds()).all(|axis| axis == Axis::Floor);
            match forged.claim().admit(&lead, &trail) {
                Ok(relay) => {
                    prop_assert!(is_within && relay.bounds().is_within(lead.bounds()));
                    prop_assert_eq!(relay.bounds().clearance(), forged.bounds().clearance());
                    for read in [forged.bounds().floor(), lead.bounds().floor(), trail.current()] {
                        prop_assert!(read.flows_to(relay.bounds().floor()));
                    }
                    // It can be written, and is read as what it is.
                    let json = serde_json::to_string(&relay.claim()).unwrap();
                    let claim: RelayClaim = serde_json::from_str(&json).unwrap();
                    prop_assert_eq!(claim, relay.claim());
                }
                Err(error) => {
                    prop_assert!(!is_within);
                    let axes = [Axis::Clearance].into();
                    prop_assert_eq!(error, RelayError::Exceeds { axes });
                }
            }
        }

        #[test]
        fn r6_an_arbitrary_claim_never_exceeds_its_parent(
            parent in arb_bounds("lead"), claimed in arb_bounds("worker")
        ) {
            let lead = Relay::root(parent);
            let forged = Relay { issuer: lead.bounds().principal().clone(), bounds: claimed };
            let json = serde_json::to_string(&forged.claim()).unwrap();
            let claim: RelayClaim = serde_json::from_str(&json).unwrap();
            // The floor is raised instead of refused.
            let mut excess: Vec<Axis> = forged.bounds().excess_over(lead.bounds()).collect();
            excess.retain(|&axis| axis != Axis::Floor);
            match claim.admit(&lead, &lead.start_trail()) {
                Ok(relay) => {
                    prop_assert!(excess.is_empty());
                    prop_assert!(relay.bounds().is_within(lead.bounds()));
                }
                Err(RelayError::Exceeds { axes }) => {
                    prop_assert!(!axes.is_empty());
                    prop_assert_eq!(axes.into_vec(), excess);
                }
                Err(error) => prop_assert!(false, "{}", error),
            }
        }

        #[test]
        fn r7_an_admitted_relay_has_read_and_bars_all_that_was_claimed(
            claimed in arb_bounds("worker"), known in arb_bounds("lead"), read in arb_bounds("x")
        ) {
            // This parent bounds nothing but the floor.
            let open = Clearance::new(
                DataClassification::Restricted,
                Integrity::Untrusted,
                Sources::EMPTY,
                Reach::Local,
            );
            let (grant, writes) = (claimed.grant().clone(), claimed.writes().clone());
            let parent = Relay::root(Bounds::new(grant, writes, open, known.floor).unwrap());
            let trail = Trail::new(read.floor);
            let relay = Relay { issuer: parent.issuer().clone(), bounds: claimed.clone() };

            let json = serde_json::to_string(&relay.claim()).unwrap();
            let claim: RelayClaim = serde_json::from_str(&json).unwrap();
            let admitted = claim.admit(&parent, &trail).unwrap().bounds;
            let floor = claimed.floor().join(parent.bounds().floor()).join(trail.current());
            prop_assert_eq!(admitted.floor(), &floor);
            prop_assert_eq!(admitted.clearance(), claimed.clearance());
            prop_assert_eq!(admitted.grant(), claimed.grant());
            prop_assert_eq!(admitted.writes(), claimed.writes());
        }

        #[test]
        fn arbitrary_text_never_panics_the_decoder(raw in ".{0,64}|[\\[\\]{}\",:a-z0-9]{0,64}") {
            prop_assert!(serde_json::from_str::<RelayClaim>(&raw).is_err());
        }
    }
}
