//! Run two named phases through one finite sequence plan and receipt journal.
//!
//! The phase boundary has the usual per-invocation limits. A pause at that
//! boundary retains the selected primitive and the first phase's returned
//! handle. A resume revalidates that handle and continues from the same cut.

use super::sequence;
use crate::desc::{
    self,
    prepared::{Limits, PrepareError},
};
use std::{collections::TryReserveError, fmt};
use vav::{
    owned::sequence as source,
    surface::{JoinedCaptured, JoinedNames, Stage},
};

/// The prepared sequence and name scopes from one admitted composition.
pub struct Prepared {
    sequence: sequence::Prepared,
    names: Box<JoinedNames>,
}

impl Prepared {
    /// Prepare one plan from the joined source and its shared captures.
    ///
    /// # Errors
    /// Tail-plan reservation refusal returns the captured source with its names.
    pub fn new(joined: JoinedCaptured) -> Result<Self, PreparationFailure> {
        let (source, names) = joined.into_parts();
        Self::from_parts(source, names)
    }

    fn from_parts(
        source: source::Captured,
        names: Box<JoinedNames>,
    ) -> Result<Self, PreparationFailure> {
        match sequence::Prepared::new(source) {
            Ok(sequence) => Ok(Self { sequence, names }),
            Err(failure) => Err(PreparationFailure { failure, names }),
        }
    }

    /// The exact ordered source and immutable captures compiled by the driver.
    pub fn source(&self) -> &source::Captured {
        self.sequence.source()
    }

    /// The phase scopes paired with this plan.
    pub fn names(&self) -> &JoinedNames {
        &self.names
    }

    /// Allocate one journal and start with the first phase's first call.
    ///
    /// # Errors
    /// Journal allocation failure retains this named plan and attempted handle
    /// before any store effects. Invocation preparation refusals are reported
    /// as [`Progress::Paused`].
    pub fn start(
        &self,
        store: &mut desc::Store,
        attempted: desc::Handle,
        limits: Limits,
    ) -> Result<Progress<'_>, StartFailure<'_>> {
        match self.sequence.start(store, attempted, limits) {
            Ok(progress) => Ok(self.report(progress)),
            Err(failure) => {
                let (error, _, attempted) = failure.into_parts();
                Err(StartFailure {
                    error,
                    prepared: self,
                    attempted,
                })
            }
        }
    }

    fn report<'p>(&'p self, progress: sequence::Progress<'p>) -> Progress<'p> {
        match progress {
            sequence::Progress::Paused { error, residual } => Progress::Paused {
                error,
                residual: Residual {
                    prepared: self,
                    residual,
                },
            },
            sequence::Progress::Stopped(execution) => Progress::Stopped(Execution {
                prepared: self,
                execution,
            }),
        }
    }

    fn stage(&self, invocation: usize) -> Stage<'_> {
        self.names
            .stage(invocation)
            .expect("driver stages belong to this joined plan")
    }
}

/// Plan preparation refusal retaining its original named captured source.
#[derive(Debug)]
pub struct PreparationFailure {
    failure: sequence::PreparationFailure,
    names: Box<JoinedNames>,
}

impl PreparationFailure {
    /// The actual tail-plan reservation refusal.
    pub fn error(&self) -> &TryReserveError {
        self.failure.error()
    }

    /// Try preparing the same source, names and captures again.
    ///
    /// # Errors
    /// Returns the original named captured source if reservation is refused again.
    pub fn retry(self) -> Result<Prepared, Self> {
        let (_, source) = self.failure.into_parts();
        Prepared::from_parts(source, self.names)
    }

    /// Recover the reservation error, exact captured source, and phase names.
    pub fn into_parts(self) -> (TryReserveError, source::Captured, JoinedNames) {
        let (error, source) = self.failure.into_parts();
        (error, source, *self.names)
    }
}

impl fmt::Display for PreparationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.failure.fmt(f)
    }
}

impl std::error::Error for PreparationFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.failure)
    }
}

/// Journal reservation refusal retaining the named plan before execution.
pub struct StartFailure<'p> {
    error: TryReserveError,
    prepared: &'p Prepared,
    attempted: desc::Handle,
}

impl<'p> StartFailure<'p> {
    /// The actual journal reservation error.
    pub fn error(&self) -> &TryReserveError {
        &self.error
    }

    /// Recover the same named plan and attempted handle with the error.
    ///
    /// ```
    /// use vave::{
    ///     continuation::two_phase::{Progress, StartFailure},
    ///     desc::{Store, prepared::Limits},
    /// };
    ///
    /// fn retry<'p>(failure: StartFailure<'p>, store: &mut Store, limits: Limits)
    ///     -> Result<Progress<'p>, StartFailure<'p>>
    /// {
    ///     let (_, prepared, attempted) = failure.into_parts();
    ///     prepared.start(store, attempted, limits)
    /// }
    /// ```
    pub fn into_parts(self) -> (TryReserveError, &'p Prepared, desc::Handle) {
        (self.error, self.prepared, self.attempted)
    }
}

impl fmt::Debug for StartFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StartFailure")
            .field("error", &self.error)
            .field("attempted", &self.attempted)
            .finish_non_exhaustive()
    }
}

impl fmt::Display for StartFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl std::error::Error for StartFailure<'_> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Paused or terminal progress, retaining the plan that supplies its names.
#[must_use = "inspect the named stop or retain the consuming residual"]
pub enum Progress<'p> {
    /// The next invocation did not commit.
    Paused {
        /// The actual preparation refusal.
        error: PrepareError,
        /// The exact unfinished cut and its committed journal prefix.
        residual: Residual<'p>,
    },
    /// An entered refusal, fault, or successful completion.
    Stopped(Execution<'p>),
}

/// An unfinished cut of the joined plan.
#[must_use = "resume the unfinished call or retain its receipts and attempted handle"]
pub struct Residual<'p> {
    prepared: &'p Prepared,
    residual: sequence::Residual<'p>,
}

impl<'p> Residual<'p> {
    /// The original named plan and its shared capture environment.
    pub fn prepared(&self) -> &'p Prepared {
        self.prepared
    }

    /// The phase and owner name bound by the pending invocation.
    pub fn stage(&self) -> Stage<'p> {
        self.prepared.stage(self.residual.stage())
    }

    /// Borrow the underlying driver report, including its pending call and receipts.
    pub fn sequence(&self) -> &sequence::Residual<'p> {
        &self.residual
    }

    /// Retry the same invocation and attempted handle under fresh limits.
    pub fn resume(self, store: &mut desc::Store, limits: Limits) -> Progress<'p> {
        self.prepared.report(self.residual.resume(store, limits))
    }
}

/// An entered stop of the joined plan with its complete committed journal.
#[must_use = "retain the execution through its reporting route"]
pub struct Execution<'p> {
    prepared: &'p Prepared,
    execution: sequence::Execution<'p>,
}

impl<'p> Execution<'p> {
    /// The original named plan and its shared capture environment.
    pub fn prepared(&self) -> &'p Prepared {
        self.prepared
    }

    /// The phase and owner name declared by the last entered invocation.
    pub fn stage(&self) -> Stage<'p> {
        self.prepared.stage(self.execution.stage())
    }

    /// Borrow the underlying driver result, including its stop, receipts and owner.
    pub fn sequence(&self) -> &sequence::Execution<'p> {
        &self.execution
    }
}
