//! Full event support follows from legal replay and registry cardinality.

use super::{Configuration, replay::CheckedReplay};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IncompleteExecution {
    pub executed: usize,
    pub events: usize,
}

#[derive(Debug)]
pub(super) struct CompletedReplay<'word> {
    execution: CheckedReplay<'word>,
}

impl<'word> CompletedReplay<'word> {
    pub(super) fn check(
        configuration: Configuration<'_>,
        execution: CheckedReplay<'word>,
    ) -> Result<Self, IncompleteExecution> {
        let executed = execution.events().len();
        let events = configuration.tables().events.len();
        if executed != events {
            return Err(IncompleteExecution { executed, events });
        }
        Ok(Self { execution })
    }

    pub(super) fn events(&self) -> &'word [usize] {
        self.execution.events()
    }

    pub(super) fn into_prefix(self) -> CheckedReplay<'word> {
        self.execution
    }
}
