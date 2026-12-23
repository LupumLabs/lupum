//! Commit-or-discard RAII settlement modeled on `marceline::settlement::PendingBatch`.
//!
//! Ensures staged host mutations created during a plugin call are committed only when both
//! plugin execution and host post-validation succeed, and automatically discarded if the
//! call fails, is rejected by host policy, or unwinds early.

/// Staged host work awaiting plugin completion and host validation.
///
/// An unsettled batch invokes its `discard` function automatically on [`Drop`].
#[must_use = "settle the batch or let it discard its work"]
pub struct PendingSettlement<Batch, Report> {
    batch: Option<Batch>,
    discard: fn(Batch) -> Report,
}

impl<Batch, Report> PendingSettlement<Batch, Report> {
    /// Takes ownership of staged host `batch` and its deterministic `discard` handler.
    pub const fn new(batch: Batch, discard: fn(Batch) -> Report) -> Self {
        Self {
            batch: Some(batch),
            discard,
        }
    }

    /// Commits `batch` only when both `plugin_result` is `Ok(())` and `host_rejection` is `None`.
    ///
    /// Host rejection takes precedence over plugin failure so host policy/validation errors
    /// are never masked by guest-reported failures.
    pub fn settle<Committed, Failure>(
        mut self,
        plugin_result: Result<(), Failure>,
        host_rejection: Option<Failure>,
        commit: impl FnOnce(Batch) -> Committed,
    ) -> Result<Committed, DiscardedSettlement<Failure, Report>> {
        match host_rejection.map_or(plugin_result, Err) {
            Ok(()) => Ok(commit(self.take_batch())),
            Err(failure) => Err(DiscardedSettlement {
                failure,
                report: self.discard(),
            }),
        }
    }

    /// Explicitly discards the staged batch and returns its host discard report.
    pub fn discard(mut self) -> Report {
        (self.discard)(self.take_batch())
    }

    fn take_batch(&mut self) -> Batch {
        self.batch
            .take()
            .expect("pending settlement owns its batch until settled or dropped")
    }
}

impl<Batch, Report> Drop for PendingSettlement<Batch, Report> {
    fn drop(&mut self) {
        if let Some(batch) = self.batch.take() {
            let _report = (self.discard)(batch);
        }
    }
}

/// Selected failure and host discard report produced when [`PendingSettlement::settle`] rejects.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiscardedSettlement<Failure, Report> {
    failure: Failure,
    report: Report,
}

impl<Failure, Report> DiscardedSettlement<Failure, Report> {
    /// Borrows the selected failure.
    pub fn failure(&self) -> &Failure {
        &self.failure
    }

    /// Borrows the host discard report.
    pub fn report(&self) -> &Report {
        &self.report
    }

    /// Consumes this wrapper and returns `(failure, report)`.
    pub fn into_parts(self) -> (Failure, Report) {
        (self.failure, self.report)
    }
}
