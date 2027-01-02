use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
#[cfg(feature = "viewport")]
use core::mem;

use beowulf::PolicyEnforcer;
use serde::{Serialize, de::DeserializeOwned};
use wolves::{DataClassification, PolicyGrant, ToolPolicy, WolfgangConfig};

use crate::kernel::step_fsm;
#[cfg(feature = "viewport")]
use crate::viewport::{Action, ControlBindings, SceneError, SeedViewport, ViewportPolicy};
#[cfg(feature = "viewport")]
mod display;
use crate::{
    CancelSignal, DefinitionError, EnvApp, EnvAppBuilder, EnvSchedule, Limits, Manifest, Operation,
    PendingStep, Redactions, Shared, StepError,
};
#[cfg(feature = "viewport")]
use display::{DisplayGrant, StagedFrame};

#[cfg(feature = "rlvr")]
pub(crate) mod rlvr;

/// A local control lease. Two owners at the same step have different revisions.
#[derive(Clone, Debug)]
pub struct Revision(Shared<()>, u64);

impl Revision {
    fn issue(owner: &Shared<()>, number: u64) -> Self {
        Self(Shared::clone(owner), number)
    }

    /// Committed actions by this owner, zero for a seeded reset.
    /// The number alone grants no access.
    pub fn number(&self) -> u64 {
        self.1
    }
}

impl PartialEq for Revision {
    fn eq(&self, other: &Self) -> bool {
        self.1 == other.1 && Shared::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Revision {}

#[test]
fn issuing_revisions_borrows_one_owner_allocation() {
    let owner = Shared::new(());
    let allocations = allocation_counter::measure(|| {
        for number in [1, 2, u64::MAX] {
            let id = Revision::issue(&owner, number);
            assert!(Shared::ptr_eq(&id.0, &owner));
            assert_eq!(id.number(), number);
        }
    });
    assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
}

mod finite_json;
mod receipt;
pub use receipt::{Receipt, ReceiptOutcome};

/// Inputs to a trusted, local pre-commit check. The candidate contains
/// native solver data. Never forward or log it. No revision is issued here.
pub struct HostEvidence<'a, C: Operation> {
    /// The exact candidate that would settle, before output masking.
    pub candidate: crate::Candidate<'a, C>,
    /// Policy-checked observation that would appear on the receipt.
    pub observation_json: &'a str,
    /// Policy-checked refusal reason, absent on acceptance.
    pub reason_json: Option<&'a str>,
    /// The admitted presentation chosen for this settlement, when present.
    #[cfg(feature = "viewport")]
    pub presentation: Option<(
        &'a crate::viewport::ViewRequest,
        &'a crate::viewport::ViewportScene,
    )>,
}

type EvidenceCheck<C> = dyn Fn(&HostEvidence<'_, C>) -> bool + Send + Sync;

enum Request<'a> {
    Json(&'a str, &'a dyn Fn(&str) -> bool),
    #[cfg(feature = "viewport")]
    Control(&'a Revision, u8, Action),
}

struct Settled {
    #[cfg(feature = "viewport")]
    displayed: Option<StagedFrame>,
    receipt: Option<Receipt>,
}

/// Exclusive owner of one private state, receipt and displayed scene.
///
/// One rollout owns one invocation budget. The caller must allocate disjoint
/// budgets when composing multiple rollouts under a wider session ceiling.
pub struct Rollout<C: Operation> {
    owner: Shared<()>,
    manifest: Manifest,
    policy: PolicyEnforcer,
    app: EnvApp<C>,
    current: Settled,
    evidence: Option<Box<EvidenceCheck<C>>>,
    #[cfg(feature = "viewport")]
    required_view: Option<crate::viewport::ViewRequest>,
    #[cfg(feature = "viewport")]
    display: Option<DisplayGrant<C::Action>>,
}

impl<C: Operation> Rollout<C> {
    /// Opt a specific trusted implementation into in-process execution.
    ///
    /// Supply an independently approved exact name. The resulting grant is
    /// restricted to that operation and its manifest. No fallback runs on denial.
    pub fn trusted_native(
        approved: &str,
        initial: C::State,
        host: &PolicyEnforcer,
        ceilings: Limits,
    ) -> Result<Self, BindError>
    where
        C: Operation<Scratch = ()>,
    {
        let app = EnvAppBuilder::new(initial, (), ceilings, 0)
            .build()
            .map_err(BindError::Schedule)?;
        Self::trusted_native_app(approved, app, host, ceilings)
    }

    /// Bind a configured solver, preserving its state and narrowing the
    /// remaining credits and attempts to the host's ceilings.
    pub fn trusted_native_app(
        approved: &str,
        mut app: EnvApp<C>,
        host: &PolicyEnforcer,
        ceilings: Limits,
    ) -> Result<Self, BindError> {
        let (manifest, policy) = Self::authorize(approved, host, ceilings, Some(&mut app))?;
        Ok(Self::bound(app, manifest, policy))
    }

    // Seeded initialization must authorize before running any solver code.
    fn authorize(
        approved: &str,
        host: &PolicyEnforcer,
        ceilings: Limits,
        configured: Option<&mut EnvApp<C>>,
    ) -> Result<(Manifest, PolicyEnforcer), BindError> {
        let mut manifest = C::manifest().map_err(BindError::Definition)?;
        if manifest.name != approved {
            return Err(BindError::Identity);
        }
        let grant = host.grant();
        let missing = grant.capabilities.missing_from(manifest.required);
        if !missing.is_empty() {
            return Err(BindError::Capabilities(missing));
        }
        if !grant.tool_policy.is_tool_allowed(approved) {
            return Err(BindError::Policy);
        }

        let mut limits = manifest.limits.intersect(ceilings);
        let scan = host.inspector().config().max_scan_bytes;
        limits.bytes = limits.bytes.min(grant.tool_policy.max_arg_bytes).min(scan);
        if let Some(calls) = grant.budget.max_tool_calls {
            if calls == 0 {
                return Err(BindError::Policy);
            }
            limits.steps = limits.steps.min(u64::from(calls));
        }
        if let Some(app) = configured {
            app.bind(&mut limits).map_err(|_| BindError::Inactive)?;
        }
        manifest.limits = limits;

        let mut child = PolicyGrant::deny_all(grant.principal.clone());
        child.capabilities = manifest.required;
        // Only an uncapped parent can authorize a horizon wider than u16.
        // The rollout enforces that horizon independently on every attempt.
        child.budget.max_tool_calls = u16::try_from(limits.steps).ok();
        child.tool_policy =
            ToolPolicy::allow_only([approved], limits.bytes).map_err(|_| BindError::Policy)?;
        let strict = WolfgangConfig {
            mask_emails: matches!(manifest.redactions, Redactions::Text(_)),
            max_scan_bytes: scan,
            ..WolfgangConfig::strict_preset()
        };
        let policy = host
            .attenuate(&child, Some(&strict))
            .map_err(|_| BindError::Policy)?;
        Ok((manifest, policy))
    }

    fn bound(app: EnvApp<C>, manifest: Manifest, policy: PolicyEnforcer) -> Self {
        Self {
            owner: Shared::new(()),
            evidence: None,
            #[cfg(feature = "viewport")]
            required_view: None,
            manifest,
            policy,
            app,
            #[cfg(feature = "viewport")]
            display: None,
            current: Settled {
                #[cfg(feature = "viewport")]
                displayed: None,
                receipt: None,
            },
        }
    }

    /// Start a headless rollout at revision zero with a checked reset
    /// observation. Reset consumes one attempt and its work under the same
    /// ceilings as subsequent actions. The exact decimal seed must pass
    /// tool admission unchanged. A single-attempt grant is sufficient.
    pub fn trusted_native_from_seed(
        approved: &str,
        seed: u64,
        scratch: C::Scratch,
        host: &PolicyEnforcer,
        ceilings: Limits,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, RolloutError<C::Error>>
    where
        C: crate::Reset,
        C::Observation: Serialize,
    {
        Self::seeded(
            approved,
            seed,
            scratch,
            host,
            ceilings,
            cancel,
            #[cfg(feature = "viewport")]
            None,
        )
    }

    /// Start at the checked reset observation with named read-only views.
    /// A preview at revision zero does not publish controls or a capture grant.
    #[cfg(feature = "viewport")]
    pub fn trusted_native_from_seed_with_viewport(
        approved: &str,
        seed: u64,
        scratch: C::Scratch,
        host: &PolicyEnforcer,
        ceilings: Limits,
        viewport: SeedViewport<'_, C>,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, RolloutError<C::Error>>
    where
        C: crate::Reset,
        C::Observation: Serialize,
    {
        Self::seeded(
            approved,
            seed,
            scratch,
            host,
            ceilings,
            cancel,
            Some(viewport),
        )
    }

    fn seeded(
        approved: &str,
        seed: u64,
        scratch: C::Scratch,
        host: &PolicyEnforcer,
        ceilings: Limits,
        cancel: CancelSignal<'_>,
        #[cfg(feature = "viewport")] viewport: Option<SeedViewport<'_, C>>,
    ) -> Result<Self, RolloutError<C::Error>>
    where
        C: crate::Reset,
        C::Observation: Serialize,
    {
        let (manifest, policy) =
            Self::authorize(approved, host, ceilings, None).map_err(RolloutError::Bind)?;
        let raw = alloc::string::ToString::to_string(&seed);
        if admit(manifest, &policy, &raw, 0)? != raw {
            return Err(RolloutError::RedactedInput);
        }
        let schedule = EnvSchedule::<C>::empty();
        #[cfg(feature = "viewport")]
        let schedule = match &viewport {
            Some(grant) if grant.views.is_empty() => {
                return Err(RolloutError::Bind(BindError::EmptyViews));
            }
            Some(grant) => schedule
                .with_views(grant.views)
                .map_err(|cause| RolloutError::Bind(BindError::Schedule(cause)))?,
            None => schedule,
        };
        let (builder, observation) =
            EnvAppBuilder::seed_with_schedule(schedule, seed, scratch, manifest.limits, 0, cancel)
                .map_err(RolloutError::from)?;
        let app = builder
            .build()
            .map_err(|cause| RolloutError::Bind(BindError::Schedule(cause)))?;
        let mut rollout = Self::bound(app, manifest, policy);
        #[cfg(feature = "viewport")]
        {
            rollout.display = viewport.map(|grant| DisplayGrant {
                policy: grant.policy,
                bindings: grant.bindings,
            });
        }
        let initial = Receipt::reset(
            Revision::issue(&rollout.owner, 0),
            &rollout.policy,
            manifest.limits.bytes,
            &observation,
        )?;
        drop(observation);
        if cancel.requested() {
            return Err(RolloutError::Cancelled);
        }
        rollout.current.receipt = Some(initial);
        Ok(rollout)
    }

    /// Bind an explicitly trusted native implementation with permission to
    /// publish binary display data. The grant is independent of JSON limits.
    #[cfg(feature = "viewport")]
    pub fn trusted_native_with_viewport(
        approved: &str,
        app: EnvApp<C>,
        host: &PolicyEnforcer,
        ceilings: Limits,
        display: ViewportPolicy,
        bindings: ControlBindings<C::Action>,
    ) -> Result<Self, BindError> {
        let mut rollout = Self::trusted_native_app(approved, app, host, ceilings)?;
        rollout.display = Some(DisplayGrant {
            policy: display,
            bindings,
        });
        Ok(rollout)
    }

    /// Install a local check for every subsequent settlement, including
    /// headless requests. A negative decision discards the entire proposal.
    /// Replaces the previous check. Combine independent checks inside the callback.
    #[must_use]
    pub fn verify_evidence(
        mut self,
        check: impl Fn(&HostEvidence<'_, C>) -> bool + Send + Sync + 'static,
    ) -> Self {
        self.evidence = Some(Box::new(check));
        self
    }

    /// Require a staged and admitted frame for this exact request on every
    /// subsequent commit. Read-only previews do not satisfy this requirement.
    /// Replaces the previous request and leaves the evidence callback intact.
    #[cfg(feature = "viewport")]
    #[must_use]
    pub fn require_presentation(mut self, request: crate::viewport::ViewRequest) -> Self {
        self.required_view = Some(request);
        self
    }

    /// The admitted identity, capabilities and effective ceilings.
    pub fn manifest(&self) -> Manifest {
        self.manifest
    }

    /// Latest settled result, if any.
    pub fn receipt(&self) -> Option<&Receipt> {
        self.current.receipt.as_ref()
    }

    /// Attempts left, including the cost of refusals and cancellations.
    pub fn steps_left(&self) -> u64 {
        self.app.steps_left()
    }

    /// Unspent work. Abandoning a proposal does not refund it.
    pub fn work_left(&self) -> u64 {
        self.app.work_left()
    }
}

impl<C> Rollout<C>
where
    C: Operation,
    C::Input: DeserializeOwned,
    C::Observation: Serialize,
    C::Refusal: Serialize,
{
    /// Admit a complete JSON request and stage its result.
    pub fn prepare(
        &mut self,
        json: &str,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        self.prepare_with_schema(json, |_| true)
    }

    /// Require the same host schema on both supplied and admitted inputs.
    pub fn prepare_with_schema(
        &mut self,
        json: &str,
        accepts: impl Fn(&str) -> bool,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        self.prepare_checked(json, accepts, CancelSignal::NEVER)
    }

    /// Observe cancellation around the metered solver. Before publication
    /// the owner can still drop the pending settlement.
    pub fn prepare_checked<'a>(
        &'a mut self,
        json: &str,
        accepts: impl Fn(&str) -> bool,
        cancel: CancelSignal<'a>,
    ) -> Result<PendingSettlement<'a, C>, RolloutError<C::Error>> {
        self.dispatch(cancel, Request::Json(json, &accepts))
    }

    /// Resolve a renderer request through the binding installed by the host.
    #[cfg(feature = "viewport")]
    pub fn interact(
        &mut self,
        revision: &Revision,
        control: u8,
        action: Action,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        self.interact_checked(revision, control, action, CancelSignal::NEVER)
    }

    /// Bind cancellation to the control attempt through publication.
    #[cfg(feature = "viewport")]
    pub fn interact_checked<'a>(
        &'a mut self,
        revision: &Revision,
        control: u8,
        action: Action,
        cancel: CancelSignal<'a>,
    ) -> Result<PendingSettlement<'a, C>, RolloutError<C::Error>> {
        self.dispatch(cancel, Request::Control(revision, control, action))
    }

    fn dispatch<'a>(
        &'a mut self,
        cancel: CancelSignal<'a>,
        request: Request<'_>,
    ) -> Result<PendingSettlement<'a, C>, RolloutError<C::Error>> {
        let prior = self
            .manifest
            .limits
            .steps
            .saturating_sub(self.app.steps_left());
        let attempt = self.app.begin_action().map_err(RolloutError::from)?;
        let action = match request {
            Request::Json(json, accepts) => {
                let checked = admit(self.manifest, &self.policy, json, prior)?;
                if !accepts(json) || (checked != json && !accepts(&checked)) {
                    return Err(RolloutError::Input);
                }
                serde_json::from_str::<C::Input>(&checked)
                    .map_err(|_| RolloutError::Input)?
                    .into()
            }
            #[cfg(feature = "viewport")]
            Request::Control(revision, control, action) => {
                let json =
                    finite_json::to_finite_json(&(control, action), self.manifest.limits.bytes)
                        .map_err(map_control_json_error)?;
                let checked = admit(self.manifest, &self.policy, &json, prior)?;
                self.current.check(revision, &json, &checked)?;
                let grant = self.display.as_ref().ok_or(RolloutError::Control)?;
                let frame = self
                    .current
                    .displayed
                    .as_ref()
                    .ok_or(RolloutError::Control)?;
                grant.resolve(frame, control, action)?
            }
        };
        let step = attempt
            .prepare(&action, cancel)
            .map_err(RolloutError::from)?;
        // Every commit consumes a distinct attempt, including this one.
        let number = match self.current.receipt.as_ref() {
            None => 1,
            Some(last) => last
                .revision()
                .number()
                .checked_add(1)
                .ok_or(RolloutError::Budget)?,
        };
        let receipt = Receipt::prepare(
            Revision::issue(&self.owner, number),
            &self.policy,
            self.manifest.limits.bytes,
            step.proposal(),
            #[cfg(feature = "viewport")]
            self.current.receipt.as_ref(),
        )?;
        Ok(PendingSettlement {
            slot: &mut self.current,
            action,
            cancel,
            evidence: self.evidence.as_deref(),
            #[cfg(feature = "viewport")]
            required_view: self.required_view,
            step,
            receipt,
            #[cfg(feature = "viewport")]
            display: self.display.as_ref().map(|grant| &grant.policy),
            #[cfg(feature = "viewport")]
            policy: &self.policy,
            #[cfg(feature = "viewport")]
            staged: None,
        })
    }
}

#[cfg(feature = "viewport")]
impl Settled {
    fn check<F>(
        &self,
        revision: &Revision,
        raw: &str,
        checked: &str,
    ) -> Result<(), RolloutError<F>> {
        if checked != raw {
            return Err(RolloutError::Admission);
        }
        if self.receipt.as_ref().map(Receipt::revision) != Some(revision) {
            return Err(RolloutError::Stale);
        }
        Ok(())
    }
}

fn admit<F>(
    manifest: Manifest,
    policy: &PolicyEnforcer,
    json: &str,
    prior: u64,
) -> Result<String, RolloutError<F>> {
    if json.len() > manifest.limits.bytes {
        return Err(RolloutError::Size);
    }
    // Beowulf examines the count only for finite grants. Never truncate
    // an enforced count or mistake a wide attempt for a fresh budget.
    let prior = match u16::try_from(prior) {
        Ok(count) => count,
        Err(_) if policy.grant().budget.max_tool_calls.is_none() => u16::MAX,
        Err(_) => return Err(RolloutError::Budget),
    };
    let permit = policy
        .enforce_tool_call(
            manifest.name,
            json,
            DataClassification::Restricted,
            false,
            prior,
        )
        .map_err(|_| RolloutError::Admission)?;
    let (call, _, security) = permit.into_parts();
    if security.scan_truncated {
        return Err(RolloutError::Admission);
    }
    let (_, checked, _) = call.into_parts();
    if !security.redactions.is_empty() {
        match manifest.redactions {
            Redactions::Refuse => return Err(RolloutError::RedactedInput),
            Redactions::Accept => {}
            Redactions::Text(fields) => {
                check_text_edits(json, &checked, TextEdits::Named(fields))
                    .ok_or(RolloutError::Input)?;
            }
        }
    }
    Ok(checked)
}

enum TextEdits<'a> {
    Named(&'a [(&'a str, usize)]),
    Values,
}

// Beowulf validated both documents, bounded nesting and preserved token order.
// Compare in lockstep so only string values can change, even with Serde JSON's
// arbitrary_precision and raw_value features. No second object tree is needed.
fn check_text_edits(mut raw: &str, mut checked: &str, edits: TextEdits<'_>) -> Option<()> {
    fn string(rest: &mut &str) -> Option<String> {
        let mut tokens = serde_json::Deserializer::from_str(rest).into_iter::<String>();
        let value = tokens.next()?.ok()?;
        *rest = &rest[tokens.byte_offset()..];
        Some(value)
    }

    let mut limit = None;
    let mut parents = Vec::new();
    loop {
        raw = raw.trim_start();
        checked = checked.trim_start();
        let Some(&byte) = raw.as_bytes().first() else {
            return checked.is_empty().then_some(());
        };
        if checked.as_bytes().first() != Some(&byte) {
            return None;
        }
        if byte == b'"' {
            let before = string(&mut raw)?;
            let after = string(&mut checked)?;
            if raw.trim_start().starts_with(':') {
                if before != after {
                    return None;
                }
                if let TextEdits::Named(fields) = edits {
                    limit = fields
                        .iter()
                        .filter(|(key, _)| *key == before)
                        .map(|(_, cap)| *cap)
                        .min();
                }
            } else if before != after
                && matches!(edits, TextEdits::Named(_))
                && before.len().max(after.len()) > limit?
            {
                return None;
            }
        } else {
            match byte {
                b'[' | b'{' => {
                    parents.try_reserve(1).ok()?;
                    parents.push(limit);
                }
                b']' | b'}' => limit = parents.pop()?,
                b',' => limit = *parents.last()?,
                _ => {}
            }
            raw = &raw[1..];
            checked = &checked[1..];
        }
    }
}

/// An unpublished update. The exclusive borrow pins both owner and revision.
/// Dropping the proposal cancels it, leaving the settled slot untouched.
#[must_use = "commit after preparation and cleanup succeed, or drop to cancel"]
pub struct PendingSettlement<'a, C: Operation> {
    slot: &'a mut Settled,
    action: C::Action,
    cancel: CancelSignal<'a>,
    evidence: Option<&'a EvidenceCheck<C>>,
    #[cfg(feature = "viewport")]
    required_view: Option<crate::viewport::ViewRequest>,
    step: PendingStep<'a, C>,
    #[cfg(feature = "viewport")]
    display: Option<&'a ViewportPolicy>,
    #[cfg(feature = "viewport")]
    policy: &'a PolicyEnforcer,
    #[cfg(feature = "viewport")]
    staged: Option<StagedFrame>,
    receipt: Receipt,
}

impl<'a, C: Operation> PendingSettlement<'a, C> {
    /// Inspect policy-checked evidence before publication. The candidate
    /// cannot be scored or used as a control lease until commit succeeds.
    pub fn outcome(&self) -> &ReceiptOutcome {
        self.receipt.outcome()
    }

    /// Authorize and publish exactly once. On denial or cancellation the
    /// prior solver state, receipt and displayed frame remain current.
    pub fn commit(self) -> Result<&'a Receipt, RolloutError<C::Error>> {
        if self.cancel.requested() {
            return Err(RolloutError::Cancelled);
        }
        #[cfg(feature = "viewport")]
        let (required, presented) = (
            self.required_view.is_some(),
            self.staged
                .as_ref()
                .is_some_and(|f| Some(f.request) == self.required_view),
        );
        #[cfg(not(feature = "viewport"))]
        let (required, presented) = (false, false);
        let verified = self.evidence.is_none_or(|check| {
            check(&HostEvidence {
                candidate: self.step.candidate(&self.action),
                observation_json: self.receipt.json(),
                reason_json: self.receipt.reason_json(),
                #[cfg(feature = "viewport")]
                presentation: self.staged.as_ref().map(|f| (&f.request, &f.scene)),
            })
        });
        if !step_fsm::evidence_ready(required, presented, verified) {
            return Err(RolloutError::Evidence);
        }
        if self.cancel.requested() {
            return Err(RolloutError::Cancelled);
        }
        let slot = self.slot;
        let outcome = self.step.commit();
        // Publish the view before retiring any solver-owned evidence.
        #[cfg(feature = "viewport")]
        let old_displayed = mem::replace(&mut slot.displayed, self.staged);
        let old_receipt = slot.receipt.take();
        let installed = slot.receipt.insert(self.receipt);
        #[cfg(feature = "viewport")]
        drop(old_displayed);
        drop((outcome, old_receipt));
        Ok(installed)
    }
}

/// The host could not bind the operation to its proposed policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum BindError {
    /// Invalid author declaration.
    Definition(DefinitionError),
    /// The name differs from the explicit native allowlist entry.
    Identity,
    /// Authority the host lacks.
    Capabilities(wolves::CapabilitySet),
    /// The operation or its invocation budget is disabled.
    Policy,
    /// An explicit display grant needs at least one extractor.
    #[cfg(feature = "viewport")]
    EmptyViews,
    /// A requested registration could not be installed.
    Schedule(crate::ScheduleError),
    /// Exhausted budget or terminal state.
    Inactive,
}

impl fmt::Display for BindError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Definition(error) => return error.fmt(f),
            Self::Identity => "component identity mismatch",
            Self::Capabilities(_) => "missing component capabilities",
            Self::Policy => "component binding denied",
            #[cfg(feature = "viewport")]
            Self::EmptyViews => "empty viewport table",
            Self::Schedule(error) => return error.fmt(f),
            Self::Inactive => "environment cannot start a rollout",
        })
    }
}

impl core::error::Error for BindError {}

#[cfg(feature = "viewport")]
fn map_control_json_error<E>(error: finite_json::FiniteJsonError) -> RolloutError<E> {
    match error {
        finite_json::FiniteJsonError::Size => RolloutError::Size,
        finite_json::FiniteJsonError::Storage => RolloutError::Output,
        finite_json::FiniteJsonError::Output => RolloutError::Control,
    }
}

/// A failed attempt. Published state, receipt and scene are unchanged.
/// Host diagnostics and source chains never expose the private component error.
/// Matching `Compute` explicitly is reserved for trusted native code.
#[derive(Eq, PartialEq)]
#[non_exhaustive]
pub enum RolloutError<E> {
    /// The host refused to authorize seeded initialization.
    Bind(BindError),
    /// The step or work ceiling was reached.
    Budget,
    /// A message exceeded its byte ceiling.
    Size,
    /// Policy or structural JSON rejection.
    Admission,
    /// The operation requires data unchanged by masking.
    RedactedInput,
    /// The checked request failed schema validation.
    Input,
    /// Wrong owner or outdated revision.
    Stale,
    /// Unknown selector or out-of-range choice.
    Control,
    /// A cancelled attempt.
    Cancelled,
    /// No more actions permitted.
    Terminal,
    /// An environment failure.
    Compute(E),
    /// Missing or rejected pre-commit evidence.
    Evidence,
    /// The output failed encoding, policy inspection or schema validation.
    Output,
    /// A binary frame failed independent display admission.
    #[cfg(feature = "viewport")]
    Viewport(SceneError),
    /// No displayed frame or no remaining local capture grant.
    #[cfg(feature = "viewport")]
    Capture,
}

impl<E> From<StepError<E>> for RolloutError<E> {
    fn from(error: StepError<E>) -> Self {
        match error {
            StepError::Budget => Self::Budget,
            StepError::Terminal => Self::Terminal,
            StepError::Cancelled => Self::Cancelled,
            StepError::Environment(e) => Self::Compute(e),
            #[cfg(feature = "viewport")]
            StepError::NoFrame => Self::Viewport(SceneError::Unsupported),
        }
    }
}

impl<E> fmt::Display for RolloutError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Bind(_) => "rollout binding refused",
            Self::Budget => "rollout budget exhausted",
            Self::Size => "message exceeds byte limit",
            Self::Admission => "component request denied",
            Self::RedactedInput => "component requires unmodified input",
            Self::Input => "invalid component input",
            Self::Stale => "stale component revision",
            Self::Control => "invalid component selection",
            Self::Cancelled => "rollout cancelled",
            Self::Terminal => "episode is terminal",
            Self::Compute(_) => "component computation refused",
            Self::Evidence => "pre-commit evidence refused",
            Self::Output => "component result refused",
            #[cfg(feature = "viewport")]
            Self::Viewport(error) => return error.fmt(f),
            #[cfg(feature = "viewport")]
            Self::Capture => "frame capture denied",
        })
    }
}

// A component's private error can contain the unredacted input.
impl<E> fmt::Debug for RolloutError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<E> core::error::Error for RolloutError<E> {}
