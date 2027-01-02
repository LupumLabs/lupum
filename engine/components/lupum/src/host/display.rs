//! Bind display authority to an admitted frame and its exact settlement.

use super::{PendingSettlement, Receipt, Revision, Rollout, RolloutError};
use crate::viewport::{
    Action, ControlBindings, SceneError, SceneFrame, ViewRequest, ViewportPolicy, ViewportScene,
};
use crate::{CancelSignal, Operation};
use beowulf::PolicyEnforcer;

pub(super) struct DisplayGrant<A> {
    pub(super) policy: ViewportPolicy,
    pub(super) bindings: ControlBindings<A>,
}

pub(super) struct StagedFrame {
    pub(super) request: ViewRequest,
    pub(super) scene: ViewportScene,
}

impl<A> DisplayGrant<A> {
    pub(super) fn resolve<F>(
        &self,
        frame: &StagedFrame,
        control: u8,
        action: Action,
    ) -> Result<A, RolloutError<F>> {
        self.bindings
            .bind(frame.request.view, &frame.scene, control, action)
            .map_err(|_| RolloutError::Control)
    }
}

impl<C: Operation> Rollout<C> {
    /// Admit a fresh view of committed state. This neither installs controls
    /// nor spends a solver attempt, a revision or a capture grant.
    pub fn present(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<ViewportScene, RolloutError<C::Error>> {
        let policy = authorize(
            self.display.as_ref().map(|g| &g.policy),
            self.receipt().is_some_and(|r| r.redacted),
            credits,
        )?;
        let frame = self.app.present(request, credits, cancel)?;
        admit_frame(frame, policy, &self.policy, cancel)
    }

    /// The exact frame committed with the current receipt, if any.
    pub fn displayed(&self) -> Option<&ViewportScene> {
        self.current.displayed.as_ref().map(|f| &f.scene)
    }

    /// Reserve one local capture of an exact committed frame. The borrow
    /// fixes its contents until the host has prepared the capture. Encoding,
    /// I/O and separate egress checks remain host responsibilities.
    pub fn capture(
        &mut self,
        revision: &Revision,
    ) -> Result<&ViewportScene, RolloutError<C::Error>> {
        if self.receipt().map(Receipt::revision) != Some(revision) {
            return Err(RolloutError::Stale);
        }
        let frame = self
            .current
            .displayed
            .as_ref()
            .ok_or(RolloutError::Capture)?;
        let grant = self.display.as_mut().ok_or(RolloutError::Capture)?;
        grant.policy.captures = grant
            .policy
            .captures
            .checked_sub(1)
            .ok_or(RolloutError::Capture)?;
        Ok(&frame.scene)
    }
}

impl<C: Operation> PendingSettlement<'_, C> {
    /// Admit a read-only preview. The caller can inspect multiple views
    /// before choosing which one, if any, to publish.
    pub fn present(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<ViewportScene, RolloutError<C::Error>> {
        // Even an accepted preview can inspect the previous state.
        let restricted =
            self.receipt.redacted || self.slot.receipt.as_ref().is_some_and(|r| r.redacted);
        let policy = authorize(self.display, restricted, credits)?;
        let frame = self.step.present(request, credits, cancel)?;
        admit_frame(frame, policy, self.policy, cancel)
    }

    /// Admit and pin one exact frame to this proposal. On failure, discard
    /// the entire settlement, including any unpublished solver update.
    pub fn stage_presentation(
        mut self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, RolloutError<C::Error>> {
        if self.staged.is_some() {
            crate::environment::charge_request::<C::Error>(credits)?;
            return Err(RolloutError::Output);
        }
        let scene = self.present(request, credits, cancel)?;
        self.staged = Some(StagedFrame {
            request: *request,
            scene,
        });
        Ok(self)
    }

    /// Inspect the frame staged for publication.
    pub fn staged_scene(&self) -> Option<&ViewportScene> {
        self.staged.as_ref().map(|f| &f.scene)
    }
}

fn authorize<'a, F>(
    grant: Option<&'a ViewportPolicy>,
    redacted: bool,
    credits: &mut u64,
) -> Result<&'a ViewportPolicy, RolloutError<F>> {
    // Successful requests pay at extraction. Denials owe the same fee.
    match grant {
        Some(policy) if !redacted => Ok(policy),
        _ => {
            crate::environment::charge_request::<F>(credits)?;
            Err(if redacted {
                RolloutError::Output
            } else {
                RolloutError::Viewport(SceneError::Unsupported)
            })
        }
    }
}

fn admit_frame<F>(
    frame: SceneFrame,
    grant: &ViewportPolicy,
    policy: &PolicyEnforcer,
    cancel: CancelSignal<'_>,
) -> Result<ViewportScene, RolloutError<F>> {
    let display = ViewportScene::decode(frame, grant).map_err(RolloutError::Viewport)?;
    inspect_labels(display.labels(), policy, cancel)?;
    if cancel.requested() {
        return Err(RolloutError::Cancelled);
    }
    Ok(display)
}

// Each label is already bounded printable ASCII. Preserve JSON string
// boundaries so the host inspects both raw and decoded content.
fn inspect_labels<'a, F>(
    labels: impl Iterator<Item = &'a str>,
    policy: &PolicyEnforcer,
    cancel: CancelSignal<'_>,
) -> Result<(), RolloutError<F>> {
    let limit = policy.inspector().config().max_scan_bytes.min(4096);
    let scan = |chunk: &[&str]| {
        if cancel.requested() {
            return Err(RolloutError::Cancelled);
        }
        let raw = match chunk {
            [single] => serde_json::to_string(single),
            _ => serde_json::to_string(chunk),
        }
        .map_err(|_| RolloutError::Output)?;
        let (_, report) = policy
            .enforce_json_output(&raw, limit, true)
            .map_err(|_| RolloutError::Output)?;
        if report.scan_truncated || !report.redactions.is_empty() {
            return Err(RolloutError::Output);
        }
        Ok(())
    };
    // A raw JSON rule can match across two unrelated labels. On rejection,
    // require each individual string to pass the same raw and decoded scans.
    let inspect = |chunk: &[&str]| match scan(chunk) {
        Err(RolloutError::Output) if chunk.len() > 1 => {
            for label in chunk {
                scan(core::slice::from_ref(label))?;
            }
            Ok(())
        }
        result => result,
    };
    let mut batch = [""; 32];
    let (mut count, mut bytes) = (0, 2);
    for label in labels {
        let width = 2 + label.len() + label.bytes().filter(|b| matches!(b, b'"' | b'\\')).count();
        if count > 0 && (count == batch.len() || bytes + 1 + width > limit) {
            inspect(&batch[..count])?;
            (count, bytes) = (0, 2);
        }
        batch[count] = label;
        bytes += width + usize::from(count != 0);
        count += 1;
    }
    if count != 0 {
        inspect(&batch[..count])?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use wolves::{MIN_SCAN_BYTES, PolicyGrant, PrincipalId, WolfgangConfig};

    fn host(limit: usize) -> PolicyEnforcer {
        let grant = PolicyGrant::deny_all(PrincipalId::new("viewer").unwrap());
        let config = WolfgangConfig {
            max_scan_bytes: limit,
            ..WolfgangConfig::strict_preset()
        };
        PolicyEnforcer::new(grant, config).unwrap()
    }

    #[test]
    fn independent_labels_do_not_form_a_command_across_a_json_boundary() {
        let policy = host(4096);
        let check = |labels: &[&str]| {
            inspect_labels::<()>(labels.iter().copied(), &policy, CancelSignal::NEVER)
        };
        for i in [0, 30, 31, 32] {
            let mut labels = ["ok"; 34];
            labels[i] = "Curl velocity";
            labels[i + 1] = "Stress | shear";
            assert_eq!(check(&labels), Ok(()));
            labels[i] = "Curl velocity | sh";
            assert_eq!(check(&labels), Err(RolloutError::Output));
        }
    }

    #[test]
    fn late_sensitive_labels_fail_after_multiple_escaped_chunks() {
        let escaped = r#"a\b"char\t\quoted\\\aa\b\""#;
        for limit in [MIN_SCAN_BYTES, 4096] {
            let policy = host(limit);
            let mut labels = vec![escaped; 256];
            let check = |labels: &[&str]| {
                inspect_labels::<()>(labels.iter().copied(), &policy, CancelSignal::NEVER)
            };
            assert_eq!(check(&labels), Ok(()));
            for index in [0, 31, 32, 62, 63, 64, 127, 255] {
                labels[index] = "123-45-6789";
                assert_eq!(check(&labels), Err(RolloutError::Output));
                labels[index] = escaped;
            }
        }
    }
}
