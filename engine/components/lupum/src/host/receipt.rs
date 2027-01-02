//! Check every published field under one per-settlement byte ceiling.

use super::{PolicyEnforcer, Revision, RolloutError, TextEdits, check_text_edits};
use crate::{Operation, Proposal};
use alloc::string::String;
use serde::Serialize;

/// Local evidence approved by the host. Publication requires a separate grant.
#[non_exhaustive]
pub enum ReceiptOutcome {
    /// First measurement of a seeded environment, before any action.
    Reset {
        /// Checked initial observation.
        observation_json: String,
    },
    /// The solver committed its proposed delta.
    Accepted {
        /// Checked observation from the transition.
        observation_json: String,
    },
    /// A scorable decision that left the previous solver state intact.
    Refused {
        /// Checked domain reason. Infrastructure errors never reach this slot.
        reason_json: String,
        /// Checked observation returned with the refusal.
        observation_json: String,
    },
}

/// The last committed result. No raw solver data is retained in the receipt.
pub struct Receipt {
    revision: Revision,
    outcome: ReceiptOutcome,
    #[cfg(feature = "viewport")]
    pub(super) redacted: bool,
    #[cfg(feature = "rlvr")]
    pub(super) scored: bool,
}

impl Receipt {
    /// Identity for scoring and renderer events.
    pub fn revision(&self) -> &Revision {
        &self.revision
    }

    /// Inspect the decision before assigning a reward.
    pub fn outcome(&self) -> &ReceiptOutcome {
        &self.outcome
    }

    /// Exact observation bytes approved by the host for this revision.
    pub fn json(&self) -> &str {
        match &self.outcome {
            ReceiptOutcome::Reset { observation_json }
            | ReceiptOutcome::Accepted { observation_json }
            | ReceiptOutcome::Refused {
                observation_json, ..
            } => observation_json,
        }
    }

    /// Exact reason bytes, only for a refused action.
    pub fn reason_json(&self) -> Option<&str> {
        match &self.outcome {
            ReceiptOutcome::Refused { reason_json, .. } => Some(reason_json),
            ReceiptOutcome::Reset { .. } | ReceiptOutcome::Accepted { .. } => None,
        }
    }

    pub(super) fn reset<E>(
        revision: Revision,
        policy: &PolicyEnforcer,
        cap: usize,
        observation: &impl Serialize,
    ) -> Result<Self, RolloutError<E>> {
        let mut output = Output::new(policy, cap);
        let observation_json = output.checked(observation)?;
        Ok(output.finish(revision, ReceiptOutcome::Reset { observation_json }))
    }

    pub(super) fn prepare<C: Operation>(
        revision: Revision,
        policy: &PolicyEnforcer,
        cap: usize,
        proposal: &Proposal<C>,
        #[cfg(feature = "viewport")] current: Option<&Receipt>,
    ) -> Result<Self, RolloutError<C::Error>>
    where
        C::Observation: Serialize,
        C::Refusal: Serialize,
    {
        let mut output = Output::new(policy, cap);
        let outcome = match proposal {
            Proposal::Accepted { observation, .. } => ReceiptOutcome::Accepted {
                observation_json: output.checked(observation)?,
            },
            Proposal::Refused {
                reason,
                observation,
            } => {
                // A refusal keeps the state and any restriction on displaying it.
                #[cfg(feature = "viewport")]
                {
                    output.redacted = current.is_some_and(|prior| prior.redacted);
                }
                ReceiptOutcome::Refused {
                    reason_json: output.checked(reason)?,
                    observation_json: output.checked(observation)?,
                }
            }
        };
        Ok(output.finish(revision, outcome))
    }
}

struct Output<'a> {
    policy: &'a PolicyEnforcer,
    cap: usize,
    raw_left: usize,
    checked_left: usize,
    #[cfg(feature = "viewport")]
    redacted: bool,
}

pub(super) fn map_receipt_json_error<E>(
    error: super::finite_json::FiniteJsonError,
) -> RolloutError<E> {
    match error {
        super::finite_json::FiniteJsonError::Size => RolloutError::Size,
        super::finite_json::FiniteJsonError::Storage
        | super::finite_json::FiniteJsonError::Output => RolloutError::Output,
    }
}

impl<'a> Output<'a> {
    fn new(policy: &'a PolicyEnforcer, cap: usize) -> Self {
        Self {
            policy,
            cap,
            raw_left: cap,
            checked_left: cap,
            #[cfg(feature = "viewport")]
            redacted: false,
        }
    }

    // Neither shrinking nor expanding masks can buy space in the other budget.
    fn checked<E>(&mut self, value: &impl Serialize) -> Result<String, RolloutError<E>> {
        let raw = super::finite_json::to_finite_json(value, self.raw_left)
            .map_err(map_receipt_json_error)?;
        self.raw_left = self
            .raw_left
            .checked_sub(raw.len())
            .ok_or(RolloutError::Size)?;
        let (json, report) = self
            .policy
            .enforce_json_output(&raw, self.cap, true)
            .map_err(|error| match error {
                beowulf::JsonOutputError::TooLarge { .. } => RolloutError::Size,
                _ => RolloutError::Output,
            })?;
        if report.scan_truncated {
            return Err(RolloutError::Output);
        }
        self.checked_left = self
            .checked_left
            .checked_sub(json.len())
            .ok_or(RolloutError::Size)?;
        if !report.redactions.is_empty() {
            check_text_edits(&raw, &json, TextEdits::Values).ok_or(RolloutError::Output)?;
            #[cfg(feature = "viewport")]
            {
                self.redacted = true;
            }
        }
        Ok(json)
    }

    fn finish(self, revision: Revision, outcome: ReceiptOutcome) -> Receipt {
        Receipt {
            revision,
            outcome,
            #[cfg(feature = "viewport")]
            redacted: self.redacted,
            #[cfg(feature = "rlvr")]
            scored: false,
        }
    }
}
