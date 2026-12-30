//! Findings, the gate that judges them, and the waivers that excuse them.
//!
//! Invariants:
//! - An [`Assessment`] says whether its assessor finished. An incomplete one never passes, so
//!   an empty list is not mistaken for a clean result.
//! - A [`GatePolicy`] passes a complete assessment exactly when every finding is tolerated or
//!   excused. More findings, lower ceilings, or fewer waivers never turn a block into a pass.
//! - A [`Waiver`] names a rule, a scope, a severity, an approver, and a window of days. Outside
//!   its window it does nothing.
//! - A [`Finding`] holds no prose. What a scanner says about a secret may quote it, so the host
//!   keeps the text and joins it on rule and location.
//!
//! An assessment does not name what was assessed. The host binds it to a revision, and discards it
//! when the revision changes.
//!
//! ```
//! use wolves_stack::assessment::{Assessment, Completion, Finding, GatePolicy, Outcome, RuleId};
//! use wolves::security::Severity;
//! use wolves_stack::date::CalendarDate;
//!
//! let today = CalendarDate::new(2026, 12, 26).unwrap();
//! let gate = GatePolicy::tolerating(Severity::Low);
//! let judge = |completion, findings: Vec<Finding>| {
//!     let assessment = Assessment::new(completion, findings).unwrap();
//!     gate.evaluate(&assessment, today).outcome()
//! };
//! let finding = Finding::new(RuleId::new("clippy::all").unwrap(), Severity::High, None);
//!
//! assert_eq!(judge(Completion::Complete, vec![]), Outcome::Pass);
//! assert_eq!(judge(Completion::Complete, vec![finding]), Outcome::Block);
//! assert_eq!(judge(Completion::Incomplete, vec![]), Outcome::Block);
//! ```

use alloc::{borrow::ToOwned, string::String, vec::Vec};
use core::{cmp::Ordering, fmt, num::NonZeroU32};

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[cfg(feature = "serde")]
use crate::decode;
use crate::{
    capability::PrincipalId,
    date::{CalendarDate, DateWindow},
    scope::{PathScope, ScopePath},
    security::Severity,
};

/// Maximum length in bytes of a [`RuleId`].
pub const MAX_RULE_ID_BYTES: usize = 128;
/// Maximum number of findings in an [`Assessment`], counted as given.
pub const MAX_FINDINGS: usize = 1024;
/// Maximum number of waivers in a [`GatePolicy`], counted as given.
pub const MAX_WAIVERS: usize = 256;

/// Name of a severity in review vocabulary: `P0`, `P1`, `P2`, or `note`.
pub const fn priority(severity: Severity) -> &'static str {
    match severity {
        Severity::Low => "note",
        Severity::Medium => "P2",
        Severity::High => "P1",
        Severity::Critical => "P0",
    }
}

/// Returns the severity that [`priority`] names exactly so.
pub fn from_priority(name: &str) -> Option<Severity> {
    [
        Severity::Low,
        Severity::Medium,
        Severity::High,
        Severity::Critical,
    ]
    .into_iter()
    .find(|severity| priority(*severity) == name)
}

/// Name of the rule behind a finding: 1 to 128 bytes of `[A-Za-z0-9._:@/-]`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct RuleId(String);

impl RuleId {
    /// Validates `raw`.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, AssessmentError> {
        let raw = raw.as_ref();
        if raw.is_empty() {
            return Err(AssessmentError::EmptyRule);
        }
        if raw.len() > MAX_RULE_ID_BYTES {
            return Err(AssessmentError::RuleTooLong { len: raw.len() });
        }
        let allowed = |byte: u8| byte.is_ascii_alphanumeric() || b"._:@/-".contains(&byte);
        if let Some(offset) = raw.bytes().position(|byte| !allowed(byte)) {
            return Err(AssessmentError::InvalidRuleByte { offset });
        }
        Ok(Self(raw.to_owned()))
    }

    /// Wraps a name that this crate wrote.
    pub(crate) fn known(raw: &'static str) -> Self {
        debug_assert!(Self::new(raw).is_ok());
        Self(raw.to_owned())
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Where a finding is: a path and perhaps a line, counted from 1.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Location {
    path: ScopePath,
    line: Option<NonZeroU32>,
}

impl Location {
    /// Combines a path and an optional line.
    pub const fn new(path: ScopePath, line: Option<NonZeroU32>) -> Self {
        Self { path, line }
    }

    /// Returns the path.
    pub const fn path(&self) -> &ScopePath {
        &self.path
    }

    /// Returns the line, if the finding has one.
    pub const fn line(&self) -> Option<NonZeroU32> {
        self.line
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(line) => write!(f, "{}:{line}", self.path),
            None => self.path.fmt(f),
        }
    }
}

/// One broken rule.
///
/// Ordered by severity from the highest, then rule, then location. Findings that agree on all
/// three are one finding.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Finding {
    rule: RuleId,
    severity: Severity,
    location: Option<Location>,
}

impl Finding {
    /// Combines a rule, a severity, and an optional location.
    pub const fn new(rule: RuleId, severity: Severity, location: Option<Location>) -> Self {
        Self {
            rule,
            severity,
            location,
        }
    }

    /// Returns the rule.
    pub const fn rule(&self) -> &RuleId {
        &self.rule
    }

    /// Returns the severity.
    pub const fn severity(&self) -> Severity {
        self.severity
    }

    /// Returns the location, if the finding has one.
    pub const fn location(&self) -> Option<&Location> {
        self.location.as_ref()
    }
}

impl Ord for Finding {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .severity
            .cmp(&self.severity)
            .then_with(|| self.rule.cmp(&other.rule))
            .then_with(|| self.location.cmp(&other.location))
    }
}

impl PartialOrd for Finding {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Finding {
    /// Writes one line, such as `P1 clippy::all at src/lib.rs:7`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", priority(self.severity), self.rule)?;
        match &self.location {
            Some(location) => write!(f, " at {location}"),
            None => Ok(()),
        }
    }
}

/// Whether the assessor examined everything it set out to. There is no default.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Completion {
    /// The findings are all that the assessor would report.
    Complete,
    /// The assessor stopped early, or left findings out.
    Incomplete,
}

/// What an assessor found, sorted and without repeats.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Assessment {
    completion: Completion,
    findings: Vec<Finding>,
}

impl Assessment {
    /// Collects at most [`MAX_FINDINGS`] findings, given in any order.
    ///
    /// A host that cuts a longer list says [`Completion::Incomplete`].
    pub fn new(
        completion: Completion,
        findings: impl IntoIterator<Item = Finding>,
    ) -> Result<Self, AssessmentError> {
        Ok(Self {
            completion,
            findings: collect::<_, _, MAX_FINDINGS>(findings, AssessmentError::TooManyFindings)?,
        })
    }

    /// States all that an assessor in this crate found. If that is more than [`MAX_FINDINGS`], keeps
    /// the first of them in canonical order and is incomplete.
    pub(crate) fn of_all(mut findings: Vec<Finding>) -> Self {
        findings.sort_unstable();
        findings.dedup();
        let completion = if findings.len() > MAX_FINDINGS {
            Completion::Incomplete
        } else {
            Completion::Complete
        };
        findings.truncate(MAX_FINDINGS);
        Self {
            completion,
            findings,
        }
    }

    /// Returns whether the assessor finished.
    pub const fn completion(&self) -> Completion {
        self.completion
    }

    /// Returns the findings in canonical order.
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }
}

/// Sorts and reduces up to `MAX` items, reading at most one more.
pub(crate) fn collect<T: Ord, E, const MAX: usize>(
    items: impl IntoIterator<Item = T>,
    too_many: E,
) -> Result<Vec<T>, E> {
    let mut kept = Vec::new();
    for item in items {
        if kept.len() == MAX {
            return Err(too_many);
        }
        kept.push(item);
    }
    kept.sort_unstable();
    kept.dedup();
    Ok(kept)
}

/// Accepted exception to one rule in one scope, for a window of days.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Waiver {
    rule: RuleId,
    scope: PathScope,
    max_severity: Severity,
    window: DateWindow,
    approver: PrincipalId,
}

impl Waiver {
    /// States that `approver` accepts findings of `rule` in `scope`, up to `max_severity`, on the
    /// days of `window`.
    pub const fn new(
        rule: RuleId,
        scope: PathScope,
        max_severity: Severity,
        window: DateWindow,
        approver: PrincipalId,
    ) -> Self {
        Self {
            rule,
            scope,
            max_severity,
            window,
            approver,
        }
    }

    /// Returns the rule.
    pub const fn rule(&self) -> &RuleId {
        &self.rule
    }

    /// Returns where the waiver applies.
    pub const fn scope(&self) -> &PathScope {
        &self.scope
    }

    /// Returns the highest severity that the waiver excuses.
    pub const fn max_severity(&self) -> Severity {
        self.max_severity
    }

    /// Returns when the waiver applies.
    pub const fn window(&self) -> DateWindow {
        self.window
    }

    /// Returns who answers for the waiver.
    pub const fn approver(&self) -> &PrincipalId {
        &self.approver
    }

    /// Returns `true` when the waiver covers `finding` on the day `today`.
    ///
    /// A finding without a location could be anywhere, so only a waiver on the root covers it.
    pub fn covers(&self, finding: &Finding, today: CalendarDate) -> bool {
        self.window.contains(today)
            && finding.severity <= self.max_severity
            && self.rule == finding.rule
            && match &finding.location {
                Some(location) => self.scope.covers(&location.path),
                None => self.scope == PathScope::Root,
            }
    }
}

/// What a gate lets through.
///
/// The default, [`GatePolicy::STRICT`], lets no finding through.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct GatePolicy {
    tolerated: Option<Severity>,
    waivable: Option<Severity>,
    waivers: Vec<Waiver>,
}

impl GatePolicy {
    /// Tolerates nothing and excuses nothing.
    pub const STRICT: Self = Self {
        tolerated: None,
        waivable: None,
        waivers: Vec::new(),
    };

    /// Tolerates findings up to `severity` and excuses nothing.
    pub const fn tolerating(severity: Severity) -> Self {
        Self {
            tolerated: Some(severity),
            waivable: None,
            waivers: Vec::new(),
        }
    }

    /// Lets `waivers` excuse findings up to `waivable`, in place of any waivers it had.
    ///
    /// Takes at most [`MAX_WAIVERS`], in any order. A waiver for a higher severity excuses up to
    /// `waivable` only.
    pub fn with_waivers(
        self,
        waivable: Severity,
        waivers: impl IntoIterator<Item = Waiver>,
    ) -> Result<Self, AssessmentError> {
        Ok(Self {
            tolerated: self.tolerated,
            waivable: Some(waivable),
            waivers: collect::<_, _, MAX_WAIVERS>(waivers, AssessmentError::TooManyWaivers)?,
        })
    }

    /// Returns the highest severity that passes without a waiver.
    pub const fn tolerated(&self) -> Option<Severity> {
        self.tolerated
    }

    /// Returns the highest severity that a waiver can excuse.
    pub const fn waivable(&self) -> Option<Severity> {
        self.waivable
    }

    /// Returns the waivers in canonical order.
    pub fn waivers(&self) -> &[Waiver] {
        &self.waivers
    }

    /// Judges `assessment` on the day `today`, which the host supplies.
    pub fn evaluate(&self, assessment: &Assessment, today: CalendarDate) -> Verdict {
        let mut verdict = Verdict {
            completion: assessment.completion,
            blocking: Vec::new(),
            waived: 0,
        };
        for finding in &assessment.findings {
            // `None` is below every severity.
            let severity = Some(finding.severity);
            if severity <= self.tolerated {
                continue;
            }
            let covered = || self.waivers.iter().any(|w| w.covers(finding, today));
            if severity <= self.waivable && covered() {
                verdict.waived += 1;
            } else {
                verdict.blocking.push(finding.clone());
            }
        }
        verdict
    }
}

/// Judgment of a [`GatePolicy`] on an [`Assessment`].
///
/// Only [`GatePolicy::evaluate`] makes one. The outcome is computed from the rest, so the two
/// cannot disagree.
#[must_use]
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Verdict {
    completion: Completion,
    blocking: Vec<Finding>,
    waived: usize,
}

impl Verdict {
    /// Returns the outcome.
    pub fn outcome(&self) -> Outcome {
        if self.completion == Completion::Incomplete || !self.blocking.is_empty() {
            Outcome::Block
        } else if self.waived > 0 {
            Outcome::PassWithWaivers
        } else {
            Outcome::Pass
        }
    }

    /// Returns `true` for every outcome but [`Outcome::Block`].
    pub fn passes(&self) -> bool {
        self.outcome() != Outcome::Block
    }

    /// Returns whether the assessor finished. If it did not, the outcome is [`Outcome::Block`].
    pub const fn completion(&self) -> Completion {
        self.completion
    }

    /// Returns the findings that were neither tolerated nor excused, in canonical order.
    pub fn blocking(&self) -> &[Finding] {
        &self.blocking
    }

    /// Returns how many findings a waiver excused.
    pub const fn waived(&self) -> usize {
        self.waived
    }
}

/// Outcome of a [`Verdict`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Outcome {
    /// Complete, and every finding is tolerated.
    Pass,
    /// Complete, and at least one finding passes only because it is waived.
    PassWithWaivers,
    /// Incomplete, or at least one finding blocks.
    Block,
}

/// Refusal of a rule name, or of a list that is too long. It never holds the refused text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssessmentError {
    /// The rule name was empty.
    EmptyRule,
    /// The rule name exceeded [`MAX_RULE_ID_BYTES`].
    RuleTooLong {
        /// Observed byte length.
        len: usize,
    },
    /// The rule name had a byte outside `[A-Za-z0-9._:@/-]`.
    InvalidRuleByte {
        /// Offset of the byte in the text.
        offset: usize,
    },
    /// There were more than [`MAX_FINDINGS`] findings.
    TooManyFindings,
    /// There were more than [`MAX_WAIVERS`] waivers.
    TooManyWaivers,
}

impl fmt::Display for AssessmentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyRule => f.write_str("rule id must not be empty"),
            Self::RuleTooLong { len } => {
                write!(
                    f,
                    "rule id length {len} exceeds maximum {MAX_RULE_ID_BYTES}"
                )
            }
            Self::InvalidRuleByte { offset } => {
                write!(f, "rule id byte {offset} is not in [A-Za-z0-9._:@/-]")
            }
            Self::TooManyFindings => write!(f, "more than {MAX_FINDINGS} findings"),
            Self::TooManyWaivers => write!(f, "more than {MAX_WAIVERS} waivers"),
        }
    }
}

impl core::error::Error for AssessmentError {}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for RuleId {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a rule id", |raw| Self::new(raw))
    }
}

#[cfg(feature = "serde")]
decode::decode_by_name!(Location {
    path: ScopePath,
    line: Option<NonZeroU32>,
});

#[cfg(feature = "serde")]
decode::decode_by_name!(Finding {
    rule: RuleId,
    #[serde(deserialize_with = "decode::strictly")]
    severity: Severity,
    location: Option<Location>,
});

#[cfg(feature = "serde")]
decode::decode_word!(Completion {
    Complete,
    Incomplete,
});

#[cfg(feature = "serde")]
decode::decode_by_name!(Waiver {
    rule: RuleId,
    scope: PathScope,
    #[serde(deserialize_with = "decode::strictly")]
    max_severity: Severity,
    window: DateWindow,
    #[serde(deserialize_with = "decode::principal")]
    approver: PrincipalId,
});

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for Assessment {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "Assessment")]
        struct RawAssessment {
            completion: Completion,
            findings: decode::Bounded<Finding, MAX_FINDINGS>,
        }
        let raw = RawAssessment::deserialize(decode::Strict(deserializer))?;
        Self::new(raw.completion, raw.findings.0).map_err(serde::de::Error::custom)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for GatePolicy {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "GatePolicy")]
        struct RawGatePolicy {
            tolerated: Option<decode::Strictly<Severity>>,
            waivable: Option<decode::Strictly<Severity>>,
            #[serde(default)]
            waivers: decode::Bounded<Waiver, MAX_WAIVERS>,
        }
        let raw = RawGatePolicy::deserialize(decode::Strict(deserializer))?;
        let gate = raw
            .tolerated
            .map_or(Self::STRICT, |most| Self::tolerating(most.0));
        match raw.waivable {
            Some(waivable) => gate
                .with_waivers(waivable.0, raw.waivers.0)
                .map_err(serde::de::Error::custom),
            None if raw.waivers.0.is_empty() => Ok(gate),
            // They would excuse nothing, which is not what their author meant.
            None => Err(serde::de::Error::custom(
                "waivers without a waivable severity",
            )),
        }
    }
}

#[cfg(feature = "serde")]
impl Serialize for Verdict {
    /// Writes the outcome along with what it is computed from.
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut fields = serializer.serialize_struct("Verdict", 4)?;
        fields.serialize_field("outcome", &self.outcome())?;
        fields.serialize_field("completion", &self.completion)?;
        fields.serialize_field("blocking", &self.blocking)?;
        fields.serialize_field("waived", &self.waived)?;
        fields.end()
    }
}

#[cfg(test)]
mod tests {
    use alloc::{format, string::ToString, vec};

    use proptest::prelude::*;

    use super::*;
    use Completion::{Complete, Incomplete};
    use Severity::{Critical, High, Low, Medium};

    const SEVERITIES: [Severity; 4] = [Low, Medium, High, Critical];

    fn day(day: u8) -> CalendarDate {
        CalendarDate::new(2026, 6, day).unwrap()
    }

    fn at(path: &str) -> Option<Location> {
        Some(Location::new(ScopePath::new(path).unwrap(), None))
    }

    fn finding(rule: &str, severity: Severity, location: Option<Location>) -> Finding {
        Finding::new(RuleId::new(rule).unwrap(), severity, location)
    }

    fn waiver(rule: &str, scope: &str, max_severity: Severity, days: (u8, u8)) -> Waiver {
        Waiver::new(
            RuleId::new(rule).unwrap(),
            PathScope::parse(scope).unwrap(),
            max_severity,
            DateWindow::new(day(days.0), day(days.1)).unwrap(),
            PrincipalId::new("will").unwrap(),
        )
    }

    fn assess(completion: Completion, findings: &[Finding]) -> Assessment {
        Assessment::new(completion, findings.iter().cloned()).unwrap()
    }

    #[test]
    fn nothing_found_passes_only_when_the_assessor_finished() {
        let gate = GatePolicy::tolerating(Critical);
        assert_eq!(
            gate.evaluate(&assess(Complete, &[]), day(1)).outcome(),
            Outcome::Pass
        );
        let verdict = gate.evaluate(&assess(Incomplete, &[]), day(1));
        assert_eq!(verdict.outcome(), Outcome::Block);
        assert_eq!(verdict.completion(), Incomplete);
        assert!(verdict.blocking().is_empty() && !verdict.passes());
    }

    #[test]
    fn the_default_gate_blocks_every_severity() {
        assert_eq!(GatePolicy::default(), GatePolicy::STRICT);
        for severity in SEVERITIES {
            let found = finding("r", severity, None);
            let assessment = assess(Complete, core::slice::from_ref(&found));
            let verdict = GatePolicy::STRICT.evaluate(&assessment, day(1));
            assert_eq!(verdict.blocking(), [found]);
        }
    }

    #[test]
    fn a_tolerated_finding_is_not_counted_as_waived() {
        let gate = GatePolicy::tolerating(Low)
            .with_waivers(High, [waiver("r", "/", Critical, (1, 9))])
            .unwrap();
        let findings = [finding("r", Low, None), finding("r", Medium, None)];
        let verdict = gate.evaluate(&assess(Complete, &findings), day(5));
        assert_eq!(verdict.outcome(), Outcome::PassWithWaivers);
        assert_eq!(verdict.waived(), 1);
        let verdict = gate.evaluate(&assess(Complete, &findings[..1]), day(5));
        assert_eq!((verdict.outcome(), verdict.waived()), (Outcome::Pass, 0));
    }

    #[test]
    fn a_waiver_holds_only_for_its_rule_scope_severity_and_days() {
        let gate = GatePolicy::STRICT
            .with_waivers(High, [waiver("r", "src", High, (10, 20))])
            .unwrap();
        let passes = |found: Finding, today| {
            gate.evaluate(&assess(Complete, &[found]), day(today))
                .passes()
        };
        assert!(passes(finding("r", High, at("src/lib.rs")), 10));
        assert!(passes(finding("r", Low, at("src")), 20));
        assert!(!passes(finding("r", High, at("src/lib.rs")), 9));
        assert!(!passes(finding("r", High, at("src/lib.rs")), 21));
        assert!(!passes(finding("r2", High, at("src/lib.rs")), 15));
        assert!(!passes(finding("R", High, at("src/lib.rs")), 15));
        assert!(!passes(finding("r", High, at("src-old/lib.rs")), 15));
        assert!(!passes(finding("r", High, at("SRC/lib.rs")), 15));
        assert!(!passes(finding("r", Critical, at("src/lib.rs")), 15));
        // It could be anywhere, so a waiver for one place does not reach it.
        assert!(!passes(finding("r", Low, None), 15));
    }

    #[test]
    fn the_policy_caps_what_any_waiver_can_excuse() {
        let waivers = [waiver("r", "/", Critical, (1, 9))];
        let gate = GatePolicy::STRICT.with_waivers(Medium, waivers).unwrap();
        for severity in SEVERITIES {
            let assessment = assess(Complete, &[finding("r", severity, None)]);
            let verdict = gate.evaluate(&assessment, day(5));
            assert_eq!(verdict.passes(), severity <= Medium, "{severity:?}");
        }
    }

    #[test]
    fn a_blocked_verdict_lists_what_blocks_and_still_counts_waivers() {
        let gate = GatePolicy::tolerating(Low)
            .with_waivers(High, [waiver("known", "/", High, (1, 9))])
            .unwrap();
        let blocking = [
            finding("z", Critical, None),
            finding("a", High, at("a/b")),
            finding("a", High, at("a-b")),
            finding("a", Medium, None),
        ];
        let mut findings = vec![finding("known", High, None), finding("a", Low, None)];
        findings.extend(blocking.iter().rev().cloned());
        let verdict = gate.evaluate(&assess(Complete, &findings), day(5));
        assert_eq!(verdict.outcome(), Outcome::Block);
        assert_eq!(verdict.blocking(), blocking);
        assert_eq!(verdict.waived(), 1);
    }

    #[test]
    fn limits_hold_at_the_limit_and_fail_one_past_it() {
        let found = finding("r", Low, None);
        let full = vec![found.clone(); MAX_FINDINGS];
        assert_eq!(assess(Complete, &full).findings().len(), 1);
        let mut read = 0;
        let endless = core::iter::repeat_with(|| {
            read += 1;
            found.clone()
        });
        assert_eq!(
            Assessment::new(Complete, endless),
            Err(AssessmentError::TooManyFindings)
        );
        assert_eq!(read, MAX_FINDINGS + 1);

        let one = waiver("r", "/", Low, (1, 1));
        let given = |count| GatePolicy::STRICT.with_waivers(Low, vec![one.clone(); count]);
        assert_eq!(given(MAX_WAIVERS).unwrap().waivers().len(), 1);
        assert_eq!(given(MAX_WAIVERS + 1), Err(AssessmentError::TooManyWaivers));

        assert!(RuleId::new("r".repeat(MAX_RULE_ID_BYTES)).is_ok());
        let len = MAX_RULE_ID_BYTES + 1;
        let long = RuleId::new("r".repeat(len));
        assert_eq!(long, Err(AssessmentError::RuleTooLong { len }));
    }

    #[test]
    fn rule_ids_admit_the_names_linters_use_and_nothing_that_breaks_a_line() {
        for raw in [
            "clippy::all",
            "E0616",
            "@scope/no-any",
            "exp.jndi_log4shell",
        ] {
            assert_eq!(RuleId::new(raw).unwrap().as_str(), raw);
        }
        assert_eq!(RuleId::new(""), Err(AssessmentError::EmptyRule));
        for (raw, offset) in [("a b", 1), ("a\nb", 1), ("caf\u{e9}", 3), ("a,b", 1)] {
            let refused = RuleId::new(raw);
            assert_eq!(refused, Err(AssessmentError::InvalidRuleByte { offset }));
        }
    }

    #[test]
    fn findings_display_on_one_line_in_review_vocabulary() {
        let path = ScopePath::new("src/lib.rs").unwrap();
        let line = Some(Location::new(path, NonZeroU32::new(7)));
        assert_eq!(
            finding("clippy::all", High, line).to_string(),
            "P1 clippy::all at src/lib.rs:7"
        );
        assert_eq!(finding("r", Low, None).to_string(), "note r");
        for severity in SEVERITIES {
            let name = priority(severity);
            assert_eq!(from_priority(name), Some(severity));
        }
        for unknown in ["", "P3", "p0", "P1 ", "Note", "high"] {
            assert_eq!(from_priority(unknown), None);
        }
    }

    fn arb_severity() -> impl Strategy<Value = Severity> {
        proptest::sample::select(SEVERITIES.to_vec())
    }

    fn arb_rule() -> impl Strategy<Value = RuleId> {
        proptest::sample::select(vec!["r1", "r2"]).prop_map(|raw| RuleId::new(raw).unwrap())
    }

    fn arb_finding() -> impl Strategy<Value = Finding> {
        let place = proptest::sample::select(vec!["a", "a/b", "a/b/c", "c"]);
        (arb_rule(), arb_severity(), proptest::option::of(place))
            .prop_map(|(rule, severity, place)| Finding::new(rule, severity, place.and_then(at)))
    }

    fn arb_waiver() -> impl Strategy<Value = Waiver> {
        let scope = proptest::sample::select(vec!["/", "a", "a/b", "c"]);
        (arb_rule(), scope, arb_severity(), 1..10u8, 0..5u8).prop_map(
            |(rule, scope, severity, first, length)| {
                waiver(rule.as_str(), scope, severity, (first, first + length))
            },
        )
    }

    type Gate = (Option<Severity>, Option<Severity>, Vec<Waiver>);

    fn arb_gate() -> impl Strategy<Value = Gate> {
        let severity = || proptest::option::of(arb_severity());
        let waivers = proptest::collection::vec(arb_waiver(), 0..6);
        (severity(), severity(), waivers)
    }

    fn arb_findings() -> impl Strategy<Value = Vec<Finding>> {
        proptest::collection::vec(arb_finding(), 0..6)
    }

    fn policy((tolerated, waivable, waivers): Gate) -> GatePolicy {
        let gate = tolerated.map_or(GatePolicy::STRICT, GatePolicy::tolerating);
        match waivable {
            Some(waivable) => gate.with_waivers(waivable, waivers).unwrap(),
            None => gate,
        }
    }

    /// The rules of the design, one finding at a time and without early exits.
    fn blocks(gate: &Gate, found: &Finding, today: CalendarDate) -> bool {
        let rank = |severity: Severity| SEVERITIES.iter().position(|&s| s == severity).unwrap();
        let within =
            |cap: Option<Severity>| cap.is_some_and(|cap| rank(found.severity()) <= rank(cap));
        let excused = gate.2.iter().any(|w| {
            let in_scope = match (w.scope().as_str(), found.location()) {
                ("/", _) => true,
                (_, None) => false,
                (scope, Some(at)) => format!("{}/", at.path()).starts_with(&format!("{scope}/")),
            };
            in_scope
                && w.rule() == found.rule()
                && within(Some(w.max_severity()))
                && w.window().first() <= today
                && today <= w.window().last()
        });
        !within(gate.0) && !(within(gate.1) && excused)
    }

    proptest! {
        #[test]
        fn a1_a2_a_gate_passes_exactly_when_complete_and_nothing_blocks(
            gate in arb_gate(), findings in arb_findings(), complete: bool, today in 1..16u8
        ) {
            let completion = if complete { Complete } else { Incomplete };
            let assessment = assess(completion, &findings);
            let verdict = policy(gate.clone()).evaluate(&assessment, day(today));
            let expected: Vec<Finding> = assessment
                .findings()
                .iter()
                .filter(|found| blocks(&gate, found, day(today)))
                .cloned()
                .collect();
            prop_assert_eq!(verdict.blocking(), expected.as_slice());
            prop_assert_eq!(verdict.passes(), complete && expected.is_empty());
        }

        #[test]
        fn a3_nothing_stricter_turns_a_block_into_a_pass(
            gate in arb_gate(),
            findings in arb_findings(),
            extra in arb_finding(),
            cap in proptest::option::of(arb_severity()),
            drop in 0..6usize,
            today in 1..16u8
        ) {
            let passes = |gate: &Gate, findings: &[Finding]| {
                policy(gate.clone())
                    .evaluate(&assess(Complete, findings), day(today))
                    .passes()
            };
            let before = passes(&gate, &findings);

            let mut more = findings.clone();
            more.push(extra);
            prop_assert!(before || !passes(&gate, &more));

            let (tolerated, waivable, waivers) = gate;
            let lower = (tolerated.min(cap), waivable, waivers.clone());
            prop_assert!(before || !passes(&lower, &findings));
            let lower = (tolerated, waivable.min(cap), waivers.clone());
            prop_assert!(before || !passes(&lower, &findings));

            let mut fewer = waivers;
            if drop < fewer.len() {
                fewer.remove(drop);
            }
            prop_assert!(before || !passes(&(tolerated, waivable, fewer), &findings));
        }

        #[test]
        fn a4_order_and_repetition_do_not_matter(
            gate in arb_gate(), findings in arb_findings(), today in 1..16u8
        ) {
            let twice_reversed = |findings: &[Finding]| {
                findings.iter().chain(findings).rev().cloned().collect::<Vec<_>>()
            };
            let waivers = gate.2.iter().chain(&gate.2).rev().cloned().collect();
            let other = policy((gate.0, gate.1, waivers));
            let gate = policy(gate);
            prop_assert_eq!(&gate, &other);
            let assessment = assess(Complete, &findings);
            let repeated = assess(Complete, &twice_reversed(&findings));
            prop_assert_eq!(&assessment, &repeated);
            prop_assert_eq!(
                gate.evaluate(&assessment, day(today)),
                other.evaluate(&repeated, day(today))
            );
        }

        #[test]
        fn a5_outside_every_window_waivers_do_nothing(
            gate in arb_gate(), findings in arb_findings()
        ) {
            let bare = policy((gate.0, gate.1, vec![]));
            let gate = policy(gate);
            let assessment = assess(Complete, &findings);
            let unset = CalendarDate::new(1970, 1, 1).unwrap();
            for today in [unset, day(30)] {
                prop_assert_eq!(
                    gate.evaluate(&assessment, today),
                    bare.evaluate(&assessment, today)
                );
            }
        }
    }

    #[cfg(feature = "serde")]
    mod serialized {
        use super::*;

        #[test]
        fn assessments_and_policies_round_trip() {
            let path = ScopePath::new("src/lib.rs").unwrap();
            let line = Some(Location::new(path, NonZeroU32::new(7)));
            let assessment = assess(
                Complete,
                &[finding("b", Low, None), finding("a", High, line)],
            );
            let json = serde_json::to_string(&assessment).unwrap();
            assert_eq!(
                json,
                r#"{"completion":"complete","findings":[{"rule":"a","severity":"high","location":{"path":"src/lib.rs","line":7}},{"rule":"b","severity":"low","location":null}]}"#
            );
            assert_eq!(
                serde_json::from_str::<Assessment>(&json).unwrap(),
                assessment
            );

            let gate = GatePolicy::tolerating(Low)
                .with_waivers(High, [waiver("r", "src", High, (1, 9))])
                .unwrap();
            let json = serde_json::to_string(&gate).unwrap();
            assert_eq!(serde_json::from_str::<GatePolicy>(&json).unwrap(), gate);

            let verdict = gate.evaluate(&assessment, day(1));
            assert_eq!(
                serde_json::to_string(&verdict).unwrap(),
                r#"{"outcome":"block","completion":"complete","blocking":[{"rule":"a","severity":"high","location":{"path":"src/lib.rs","line":7}}],"waived":0}"#
            );
        }

        #[test]
        fn every_field_is_written_so_that_positional_formats_stay_aligned() {
            let findings = [finding("a", Low, None), finding("b", Low, at("src"))];
            let json = serde_json::to_string(&findings).unwrap();
            assert_eq!(
                json,
                r#"[{"rule":"a","severity":"low","location":null},{"rule":"b","severity":"low","location":{"path":"src","line":null}}]"#
            );
            assert_eq!(
                serde_json::from_str::<Vec<Finding>>(&json).unwrap(),
                findings
            );
        }

        #[test]
        fn an_absent_ceiling_is_the_strict_one() {
            let gate: GatePolicy = serde_json::from_str("{}").unwrap();
            assert_eq!(gate, GatePolicy::STRICT);
            let gate = GatePolicy::tolerating(Low);
            let json = serde_json::to_string(&gate).unwrap();
            assert_eq!(serde_json::from_str::<GatePolicy>(&json).unwrap(), gate);

            let idle = serde_json::to_string(&waiver("r", "/", Low, (1, 9))).unwrap();
            let idle = format!(r#"{{"waivers":[{idle}]}}"#);
            let error = serde_json::from_str::<GatePolicy>(&idle).unwrap_err();
            assert!(error.to_string().starts_with("waivers without a waivable"));
        }

        #[test]
        fn hostile_json_is_refused_by_the_same_rules_as_code() {
            for json in [
                r#"{"findings":[]}"#,
                r#"{"completion":"complete"}"#,
                r#"{"completion":"done","findings":[]}"#,
                r#"{"completion":"complete","findings":[],"passed":true}"#,
                r#"{"completion":"complete","findings":[{"rule":"r"}]}"#,
                r#"{"completion":"complete","findings":[{"rule":"r","severity":"low","location":{"line":1}}]}"#,
                r#"{"completion":"complete","findings":[{"rule":"r","severity":"low","location":{"path":"a","line":0}}]}"#,
                r#"{"completion":"complete","findings":[{"rule":"r","severity":"low","location":{"path":"../a"}}]}"#,
            ] {
                assert!(serde_json::from_str::<Assessment>(json).is_err(), "{json}");
            }
            let list = |count: usize| {
                let findings = vec![r#"{"rule":"r","severity":"low"}"#; count].join(",");
                format!(r#"{{"completion":"complete","findings":[{findings}]}}"#)
            };
            assert!(serde_json::from_str::<Assessment>(&list(MAX_FINDINGS)).is_ok());
            assert!(serde_json::from_str::<Assessment>(&list(MAX_FINDINGS + 1)).is_err());

            let one = serde_json::to_string(&waiver("r", "/", Low, (1, 9))).unwrap();
            let list = |count: usize| {
                let waivers = vec![one.as_str(); count].join(",");
                format!(r#"{{"waivable":"low","waivers":[{waivers}]}}"#)
            };
            assert!(serde_json::from_str::<GatePolicy>(&list(MAX_WAIVERS)).is_ok());
            assert!(serde_json::from_str::<GatePolicy>(&list(MAX_WAIVERS + 1)).is_err());

            // A waiver needs an approver and both ends of its window.
            for json in [
                r#"{"rule":"r","scope":"/","max_severity":"low","window":{"first":"2026-06-01","last":"2026-06-02"}}"#,
                r#"{"rule":"r","scope":"/","max_severity":"low","window":{"last":"2026-06-02"},"approver":"will"}"#,
                r#"{"rule":"r","scope":"","max_severity":"low","window":{"first":"2026-06-01","last":"2026-06-02"},"approver":"will"}"#,
            ] {
                assert!(serde_json::from_str::<Waiver>(json).is_err(), "{json}");
            }
        }
    }
}
