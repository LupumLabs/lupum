//! Judge supplied evidence using the same bounded checks as an episode.

use super::{
    Canonical, EpisodeError, GateCheck, GateError, Rubric, Transcript, ValidatedName, Verdict,
    Verifier, rubric::Checks,
};
use crate::{CancelSignal, Environment, Outcome, StepContext, StepError, kernel::step_fsm};
use core::num::NonZeroU32;

/// Run a verifier directly on typed fixtures without constructing a solver.
///
/// Evidence and solver costs are supplied by the caller. A session cannot
/// authorize a state transition or certify that the solver produced them.
pub struct VerifierSession<'v, E: Environment, V: Verifier<E>> {
    verifier: &'v V,
    memory: <V as Verifier<E>>::Memory,
    gates: Checks,
    transcript: Transcript,
    max_record_bytes: NonZeroU32,
}

pub(super) struct Decision<M> {
    pub(super) verdict: Verdict,
    memory: M,
    transcript: Transcript,
    gates: Checks,
}

type Prepared<M, F, V> = Result<Decision<M>, EpisodeError<F, V>>;

impl<'v, E: Environment, V: Verifier<E>> VerifierSession<'v, E, V> {
    /// Bind an empty transcript to a task and seed and initialize verifier memory.
    pub fn new(
        task: &ValidatedName,
        seed: u64,
        verifier: &'v V,
        max_record_bytes: NonZeroU32,
    ) -> Self {
        Self {
            verifier,
            memory: V::Memory::default(),
            gates: Checks::new(),
            transcript: Transcript::start(task, seed),
            max_record_bytes,
        }
    }

    /// Memory from the latest successful verification or its initial value.
    pub fn memory(&self) -> &V::Memory {
        &self.memory
    }

    /// Checks from the latest recorded verdict, in submission order.
    pub fn checks(&self) -> &[GateCheck] {
        self.gates.records()
    }

    /// The task prefix including all recorded verdicts.
    pub fn transcript(&self) -> &Transcript {
        &self.transcript
    }

    /// Charge only recording and verification. Errors preserve the prefix,
    /// memory and checks while retaining incurred charges. A negative verdict
    /// is still a scored decision and advances the session.
    pub fn verify(
        &mut self,
        action: &E::Action,
        outcome: &Outcome<E>,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<Verdict, EpisodeError<E::Error, V::Error>>
    where
        E::Action: Canonical,
        E::Observation: Canonical,
        E::Certificate: Canonical,
        E::Refusal: Canonical,
    {
        let decision = self.prepare(action, outcome, credits, cancel)?;
        let verdict = decision.verdict;
        self.publish(decision);
        Ok(verdict)
    }

    pub(super) fn prepare(
        &self,
        action: &E::Action,
        outcome: &Outcome<E>,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Prepared<V::Memory, E::Error, V::Error>
    where
        E::Action: Canonical,
        E::Observation: Canonical,
        E::Certificate: Canonical,
        E::Refusal: Canonical,
    {
        let (record, _) = StepContext::run(credits, cancel, |ctx| {
            Ok(self
                .transcript
                .observe(action, outcome, self.max_record_bytes, ctx))
        })
        .map_err(EpisodeError::Step)?;
        let prefix = record.ok_or(EpisodeError::Record)?;
        let mut gates = Checks::new();
        let ((transcript, verdict, memory), verification) =
            StepContext::run(credits, cancel, |ctx| {
                self.verifier
                    .verify(
                        action,
                        outcome,
                        &prefix,
                        &self.memory,
                        &mut Rubric(&mut gates),
                        ctx,
                    )
                    .map(|(verdict, memory)| (prefix.score(verdict, &gates), verdict, memory))
                    .map_err(StepError::Environment)
            })
            .map_err(EpisodeError::Verification)?;
        if let Some(error) = gates.fault {
            return Err(EpisodeError::Gate(error));
        }
        if !step_fsm::valid_verdict(
            verdict.passed,
            gates.failed_hard,
            outcome.spent_work(),
            verification,
            verdict.cost_work,
        ) {
            return Err(if verdict.passed && gates.failed_hard != 0 {
                EpisodeError::Gate(GateError::Inconsistent)
            } else {
                EpisodeError::Cost
            });
        }
        Ok(Decision {
            gates,
            transcript,
            verdict,
            memory,
        })
    }

    pub(super) fn publish(&mut self, decision: Decision<V::Memory>) {
        self.transcript = decision.transcript;
        self.gates = decision.gates;
        // Drop old memory only after all new metadata is observable.
        drop(core::mem::replace(&mut self.memory, decision.memory));
    }
}
