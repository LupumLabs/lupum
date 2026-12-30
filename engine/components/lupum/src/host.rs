use alloc::{format, string::String, sync::Arc, vec::Vec};
use core::{fmt, mem};

use beowulf::PolicyEnforcer;
use serde::{Serialize, de::DeserializeOwned};
use wolves::{DataClassification, PolicyGrant, ToolPolicy, WolfgangConfig};

use crate::view::{Scene, ViewError};
#[cfg(feature = "viewport")]
use crate::viewport::{Action, Interaction, SceneError, ViewportPolicy, ViewportScene};
use crate::{Component, DefinitionError, Event, Limits, Manifest, Redactions, Step, Work};

#[cfg(feature = "rlvr")]
pub mod rlvr;

/// A local control lease. Two owners at the same step have different revisions.
#[derive(Clone, Debug)]
pub struct Revision(Arc<u16>);

impl Revision {
    /// One-based count of commits by this owner. The number alone grants no access.
    pub fn number(&self) -> u16 {
        *self.0
    }
}

impl PartialEq for Revision {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Revision {}

/// The last committed, policy-checked result. Sending it externally needs a separate grant.
pub struct Receipt {
    revision: Revision,
    json: String,
    #[cfg(feature = "rlvr")]
    scored: bool,
}

impl Receipt {
    /// Identity to present with a selector event.
    pub fn revision(&self) -> &Revision {
        &self.revision
    }

    /// Exact bytes from which the component drew its view.
    pub fn json(&self) -> &str {
        &self.json
    }
}

struct Accepted<S> {
    state: S,
    scene: Scene,
    receipt: Option<Receipt>,
}

/// Exclusive owner of one private state, receipt and displayed scene.
///
/// One rollout owns one invocation budget. The caller must allocate disjoint
/// budgets when composing multiple rollouts under a wider session ceiling.
pub struct Rollout<C: Component> {
    manifest: Manifest,
    policy: PolicyEnforcer,
    attempts: u16,
    remaining: u32,
    current: Accepted<C::State>,
    #[cfg(feature = "viewport")]
    display: Option<ViewportPolicy>,
}

impl<C: Component> Rollout<C> {
    /// Opt a specific trusted implementation into in-process execution.
    ///
    /// Supply an independently approved exact name. The resulting grant is
    /// restricted to that operation and its manifest. No fallback runs on denial.
    pub fn trusted_native(
        approved: &str,
        initial: C::State,
        host: &PolicyEnforcer,
        ceilings: Limits,
    ) -> Result<Self, BindError> {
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
            limits.steps = limits.steps.min(calls);
        }
        manifest.limits = limits;

        let mut child = PolicyGrant::deny_all(grant.principal.clone());
        child.capabilities = manifest.required;
        child.budget.max_tool_calls = Some(limits.steps);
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
        Ok(Self {
            manifest,
            policy,
            attempts: 0,
            remaining: limits.work,
            #[cfg(feature = "viewport")]
            display: None,
            current: Accepted {
                state: initial,
                scene: Scene::default(),
                receipt: None,
            },
        })
    }

    /// Bind an explicitly trusted native implementation with permission to
    /// publish binary display data. The grant is independent of JSON limits.
    #[cfg(feature = "viewport")]
    pub fn trusted_native_with_viewport(
        approved: &str,
        initial: C::State,
        host: &PolicyEnforcer,
        ceilings: Limits,
        display: ViewportPolicy,
    ) -> Result<Self, BindError> {
        let mut rollout = Self::trusted_native(approved, initial, host, ceilings)?;
        rollout.display = Some(display);
        Ok(rollout)
    }

    /// The admitted identity, capabilities and effective ceilings.
    pub fn manifest(&self) -> Manifest {
        self.manifest
    }

    /// Latest accepted result, if any.
    pub fn receipt(&self) -> Option<&Receipt> {
        self.current.receipt.as_ref()
    }

    /// The last scene accepted by the host.
    pub fn scene(&self) -> &Scene {
        &self.current.scene
    }

    /// Reserve one local capture of an exact committed frame. The borrow
    /// fixes its contents until the host has prepared the capture. Encoding,
    /// I/O and separate egress checks remain host responsibilities.
    #[cfg(feature = "viewport")]
    pub fn capture(
        &mut self,
        revision: &Revision,
    ) -> Result<&ViewportScene, RolloutError<C::Error>> {
        if self.receipt().map(Receipt::revision) != Some(revision) {
            return Err(RolloutError::Stale);
        }
        let scene = self.current.scene.viewport().ok_or(RolloutError::Capture)?;
        let grant = self.display.as_mut().ok_or(RolloutError::Capture)?;
        grant.captures = grant.captures.checked_sub(1).ok_or(RolloutError::Capture)?;
        Ok(scene)
    }

    /// Attempts left, including the cost of refusals and cancellations.
    pub fn steps_left(&self) -> u16 {
        self.manifest.limits.steps - self.attempts
    }

    /// Unspent work. Abandoning a proposal does not refund it.
    pub fn work_left(&self) -> u32 {
        self.remaining
    }
}

impl<C> Rollout<C>
where
    C: Component,
    C::Input: DeserializeOwned,
    C::Output: Serialize + DeserializeOwned,
{
    /// Admit a complete JSON request and stage its result.
    pub fn prepare(
        &mut self,
        json: &str,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        self.prepare_with_schema(json, |_| true)
    }

    /// Require the same host schema on the supplied object and its admitted
    /// form. Masking can change a token's JSON type. Only the admitted bytes
    /// reach the component's decoder, and both checks share one attempt.
    pub fn prepare_with_schema(
        &mut self,
        json: &str,
        accepts: impl Fn(&str) -> bool,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        let checked = self.admit(json)?;
        if !accepts(json) || (checked != json && !accepts(&checked)) {
            return Err(RolloutError::Input);
        }
        let input = serde_json::from_str(&checked).map_err(|_| RolloutError::Input)?;
        self.stage(Event::Run(&input))
    }

    /// Admit one bounded selector action against the exact displayed revision.
    pub fn select(
        &mut self,
        revision: &Revision,
        control: u8,
        option: u32,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        let json = format!("[{control},{option}]");
        if self.admit(&json)? != json {
            return Err(RolloutError::Admission);
        }
        if self.receipt().map(Receipt::revision) != Some(revision) {
            return Err(RolloutError::Stale);
        }
        let selector = self.scene().controls().get(usize::from(control));
        if selector.is_none_or(|c| option >= c.options) {
            return Err(RolloutError::Control);
        }
        self.stage(Event::Select { control, option })
    }

    /// Dispatch one typed renderer event. The input type explicitly opts in
    /// to local interactions, independently of its deserializable inputs.
    #[cfg(feature = "viewport")]
    pub fn interact(
        &mut self,
        revision: &Revision,
        control: u8,
        action: Action,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>>
    where
        C::Input: From<Interaction>,
    {
        let json = serde_json::to_string(&(control, action)).map_err(|_| RolloutError::Control)?;
        if self.admit(&json)? != json {
            return Err(RolloutError::Admission);
        }
        if self.receipt().map(Receipt::revision) != Some(revision) {
            return Err(RolloutError::Stale);
        }
        let scene = self.scene().viewport().ok_or(RolloutError::Control)?;
        let change = scene
            .interaction(control, action)
            .map_err(|_| RolloutError::Control)?;
        self.stage(Event::Run(&C::Input::from(change)))
    }

    fn admit(&mut self, json: &str) -> Result<String, RolloutError<C::Error>> {
        if self.steps_left() == 0 || self.remaining == 0 {
            return Err(RolloutError::Budget);
        }
        let prior = self.attempts;
        self.attempts += 1;
        self.remaining -= 1;
        if json.len() > self.manifest.limits.bytes {
            return Err(RolloutError::Size);
        }
        let permit = self
            .policy
            .enforce_tool_call(
                self.manifest.name,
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
            match self.manifest.redactions {
                Redactions::Refuse => return Err(RolloutError::RedactedInput),
                Redactions::Accept => {}
                Redactions::Text(fields) => {
                    check_text_edits(json, &checked, fields).ok_or(RolloutError::Input)?;
                }
            }
        }
        Ok(checked)
    }

    fn stage(
        &mut self,
        event: Event<'_, C::Input>,
    ) -> Result<PendingSettlement<'_, C>, RolloutError<C::Error>> {
        let mut work = Work {
            remaining: &mut self.remaining,
            exhausted: false,
        };
        let proposed = C::compute(&self.current.state, event, &mut work);
        if work.exhausted {
            return Err(RolloutError::Budget);
        }
        let Step {
            state,
            output,
            #[cfg(feature = "viewport")]
            viewport,
        } = proposed.map_err(RolloutError::Compute)?;
        let raw = serde_json::to_string(&output).map_err(|_| RolloutError::Output)?;
        drop(output);
        let cap = self.manifest.limits.bytes;
        if raw.len() > cap {
            return Err(RolloutError::Size);
        }
        let (json, report) = self
            .policy
            .enforce_json_output(&raw, cap, true)
            .map_err(|_| RolloutError::Output)?;
        if report.scan_truncated {
            return Err(RolloutError::Output);
        }
        let visible = serde_json::from_str(&json).map_err(|_| RolloutError::Output)?;
        #[cfg(feature = "viewport")]
        let display = if let Some(frame) = viewport {
            let policy = self
                .display
                .as_ref()
                .ok_or(RolloutError::Viewport(SceneError::Unsupported))?;
            // An independently produced scene cannot be reconciled with a
            // redacted summary. Reject both instead of leaking the original.
            if !report.redactions.is_empty() {
                return Err(RolloutError::Output);
            }
            let display = ViewportScene::decode(frame, policy).map_err(RolloutError::Viewport)?;
            for label in display.labels() {
                let raw = serde_json::to_string(label).map_err(|_| RolloutError::Output)?;
                let (_, inspection) = self
                    .policy
                    .enforce_json_output(&raw, 512, true)
                    .map_err(|_| RolloutError::Output)?;
                if inspection.scan_truncated || !inspection.redactions.is_empty() {
                    return Err(RolloutError::Output);
                }
            }
            Some(alloc::boxed::Box::new(display))
        } else {
            None
        };
        let scene = Scene::build(|frame| C::view(&visible, frame)).map_err(RolloutError::View)?;
        #[cfg(feature = "viewport")]
        let scene = {
            let mut scene = scene;
            scene.viewport = display;
            scene
        };
        // Each commit consumed a distinct attempt, bounded by u16::MAX.
        let number = self.receipt().map_or(1, |last| last.revision.number() + 1);
        let receipt = Receipt {
            revision: Revision(Arc::new(number)),
            json,
            #[cfg(feature = "rlvr")]
            scored: false,
        };
        Ok(PendingSettlement {
            owner: self,
            state,
            scene,
            receipt,
        })
    }
}

// Beowulf validated both documents, bounded nesting and preserved token order.
// Compare in lockstep so only string values can change, even with Serde JSON's
// arbitrary_precision and raw_value features. No second object tree is needed.
fn check_text_edits(mut raw: &str, mut checked: &str, fields: &[(&str, usize)]) -> Option<()> {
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
                limit = fields
                    .iter()
                    .filter(|(key, _)| *key == before)
                    .map(|(_, cap)| *cap)
                    .min();
            } else if before != after && before.len().max(after.len()) > limit? {
                return None;
            }
        } else {
            match byte {
                b'[' | b'{' => parents.push(limit),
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
/// Dropping the proposal cancels it, leaving the accepted slot untouched.
#[must_use = "commit after preparation and cleanup succeed, or drop to cancel"]
pub struct PendingSettlement<'a, C: Component> {
    owner: &'a mut Rollout<C>,
    state: C::State,
    scene: Scene,
    receipt: Receipt,
}

impl<'a, C: Component> PendingSettlement<'a, C> {
    /// Prepare a replacement off-screen. An empty update needs no replacement.
    pub fn replacement(&self) -> Option<&Scene> {
        (!self.scene.is_empty()).then_some(&self.scene)
    }

    /// Publish exactly once, after the host's last cancellation check.
    pub fn commit(self) -> &'a Receipt {
        let slot = &mut self.owner.current;
        let scene = if self.scene.is_empty() {
            mem::take(&mut slot.scene)
        } else {
            self.scene
        };
        // Install all fields before any component-owned destructor runs.
        let old = mem::replace(
            slot,
            Accepted {
                state: self.state,
                scene,
                receipt: Some(self.receipt),
            },
        );
        drop(old);
        slot.receipt.as_ref().expect("just installed a receipt")
    }
}

/// The host could not bind the operation to its proposed policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BindError {
    /// Invalid author declaration.
    Definition(DefinitionError),
    /// The name differs from the explicit native allowlist entry.
    Identity,
    /// Authority the host lacks.
    Capabilities(wolves::CapabilitySet),
    /// The operation or its invocation budget is disabled.
    Policy,
}

impl fmt::Display for BindError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Definition(error) => return error.fmt(f),
            Self::Identity => "component identity mismatch",
            Self::Capabilities(_) => "missing component capabilities",
            Self::Policy => "component binding denied",
        })
    }
}

impl core::error::Error for BindError {}

/// A failed attempt. Published state, receipt and scene are unchanged.
#[derive(Eq, PartialEq)]
#[non_exhaustive]
pub enum RolloutError<E> {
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
    /// Domain-specific refusal.
    Compute(E),
    /// The output failed encoding, policy inspection or schema validation.
    Output,
    /// No valid view could be prepared.
    View(ViewError),
    /// A binary frame failed independent display admission.
    #[cfg(feature = "viewport")]
    Viewport(SceneError),
    /// No displayed frame or no remaining local capture grant.
    #[cfg(feature = "viewport")]
    Capture,
}

impl<E> fmt::Display for RolloutError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Budget => "rollout budget exhausted",
            Self::Size => "message exceeds byte limit",
            Self::Admission => "component request denied",
            Self::RedactedInput => "component requires unmodified input",
            Self::Input => "invalid component input",
            Self::Stale => "stale component revision",
            Self::Control => "invalid component selection",
            Self::Compute(_) => "component computation refused",
            Self::Output => "component result refused",
            Self::View(error) => return error.fmt(f),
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
