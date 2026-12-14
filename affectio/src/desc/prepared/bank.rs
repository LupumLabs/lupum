//! Checked preparation from owned backing, with explicit return to the bank.
//!
//! Acquisition happens before entry. A prepared value or receipt borrows the
//! bank's vacant return slot until it is consumed. Dropping that owner releases
//! its buffers and leaves the bank unavailable; it is not a bank return.

use super::*;

/// The six typed buffers used by a nonfault preparation.
///
/// Fields must be empty when checked out. Their actual capacities are checked
/// against the admitted operation; excess capacity stays owned throughout.
pub struct Buffers {
    /// Private endpoint prefix, or the displaced prefix after receipt retirement.
    pub prefix: Vec<bool>,
    /// Local outcome trace.
    pub trace: Vec<Event>,
    /// Outer storage for the single returned packet.
    pub history: Vec<Packet>,
    /// Snapshot owned by that packet.
    pub view: Vec<bool>,
    /// Separately returned resource snapshot.
    pub resource: Vec<bool>,
    /// Cumulative trace, or the displaced trace after receipt retirement.
    pub cumulative: Vec<Event>,
}

/// A fixed role in the admitted buffer plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Endpoint prefix.
    Prefix,
    /// Local trace.
    Trace,
    /// Packet storage.
    History,
    /// Packet snapshot.
    View,
    /// Resource snapshot.
    Resource,
    /// Cumulative trace.
    Cumulative,
}

/// Backing could not satisfy a checked preparation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A prior owner was dropped or forgotten without returning the backing.
    Unavailable,
    /// A supplied buffer contains initialized values.
    Occupied(Role),
    /// A required buffer has insufficient actual capacity.
    Capacity {
        /// The requested buffer role.
        role: Role,
        /// Required capacity in elements.
        required: usize,
        /// Actual capacity in elements.
        available: usize,
    },
    /// An internal provider call did not match the admitted sequence.
    Sequence,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unavailable => f.write_str("bank backing was not returned"),
            Self::Occupied(role) => write!(f, "bank {role:?} is not empty"),
            Self::Capacity {
                role,
                required,
                available,
            } => {
                write!(
                    f,
                    "bank {role:?} needs {required} elements, has {available}"
                )
            }
            Self::Sequence => f.write_str("bank request differs from admitted sequence"),
        }
    }
}

impl core::error::Error for Error {}

/// Owned backing with one exclusively borrowed return slot.
///
/// A return after commit exchanges the two installed store buffers for the
/// displaced buffers. A later preparation checks their actual capacities anew.
/// A retained receipt holds the bank's exclusive return slot:
///
/// ```compile_fail,E0499
/// use affectio::desc::{Handle, Program, Store};
/// use affectio::desc::prepared::{bank::Bank, Limits};
/// fn reuse(bank: &mut Bank, store: &mut Store, program: &Program, handle: Handle) {
///     let limits = Limits { prefix: 10, trace: 20 };
///     let receipt = bank.prepare(store, program, handle, &[], limits).unwrap().commit();
///     let next = receipt.owner().unwrap();
///     let second = bank.prepare(store, program, next, &[], limits);
///     receipt.retire();
///     drop(second);
/// }
/// ```
pub struct Bank {
    buffers: Option<Buffers>,
}

impl Bank {
    /// Take custody of supplied buffers; validate them at preparation admission.
    #[must_use]
    pub const fn new(buffers: Buffers) -> Self {
        Self {
            buffers: Some(buffers),
        }
    }

    /// Recover available backing. A dropped or forgotten checkout leaves `None`.
    #[must_use]
    pub fn into_buffers(self) -> Option<Buffers> {
        self.buffers
    }

    /// Check the actual input and backing, then prepare without heap activity.
    ///
    /// Protocol admission retains the precedence of [`super::Prepared::new`].
    /// The exclusive store borrow fixes the admitted operation until commit.
    /// Faults use three buffers and retain the unused snapshot and packet backing.
    ///
    /// # Errors
    ///
    /// Admission or backing rejection leaves the store and bank unchanged.
    pub fn prepare<'store, 'bank>(
        &'bank mut self,
        store: &'store mut Store,
        program: &Program,
        handle: Handle,
        env: &[bool],
        limits: Limits,
    ) -> Result<Prepared<'store, 'bank>, PrepareError<Error>> {
        let admission = admit(store, program, handle, env, limits)?;
        let buffers = match &self.buffers {
            Some(buffers) => buffers,
            None => return Err(PrepareError::Storage(Error::Unavailable)),
        };
        buffers.check(&admission).map_err(PrepareError::Storage)?;
        let buffers = match self.buffers.take() {
            Some(buffers) => buffers,
            None => return Err(PrepareError::Storage(Error::Unavailable)),
        };
        let mut storage = Reservations::new(&admission, buffers);
        match super::prepare(store, program, handle, env, limits, &mut storage) {
            Ok(prepared) => Ok(Prepared {
                prepared,
                home: &mut self.buffers,
                remaining: storage.buffers,
            }),
            Err(error) => {
                self.buffers = Some(storage.buffers);
                Err(error)
            }
        }
    }
}

/// A complete private candidate and its exclusive bank return slot.
///
/// Use [`Self::cancel`] to restore backing. Dropping this value releases its
/// backing and leaves the bank unavailable while preserving the original store.
#[must_use = "commit or cancel to preserve the bank backing"]
pub struct Prepared<'store, 'bank> {
    prepared: super::Prepared<'store>,
    home: &'bank mut Option<Buffers>,
    remaining: Buffers,
}

impl<'bank> Prepared<'_, 'bank> {
    /// Publish the complete transition and transfer its bank return obligation.
    pub fn commit(self) -> Receipt<'bank> {
        let Self {
            prepared,
            home,
            remaining,
        } = self;
        Receipt {
            receipt: prepared.commit(),
            home,
            remaining,
        }
    }

    /// Discard the private candidate and restore empty backing without heap activity.
    pub fn cancel(self) {
        self.cancel_with(&mut NativeRetirement);
    }

    fn cancel_with<R: Retirement>(self, retirement: &mut R) {
        let Self {
            prepared,
            home,
            remaining,
        } = self;
        let super::Prepared {
            state,
            trace,
            outcome,
            ..
        } = prepared;
        *home = Some(remaining.reclaim(state, trace, outcome, retirement));
    }
}

/// A complete receipt whose backing returns through a consuming retirement.
///
/// Its data may be borrowed while retained. Retirement relinquishes those data;
/// it cannot revive a consumed protocol handle. Dropping releases the backing
/// and leaves the bank unavailable instead of restoring it.
///
/// ```compile_fail,E0382
/// use affectio::desc::prepared::bank::Receipt;
/// fn replay(receipt: Receipt<'_>) {
///     receipt.retire();
///     receipt.retire();
/// }
/// ```
#[must_use = "retain the receipt or retire it to restore the bank backing"]
pub struct Receipt<'bank> {
    receipt: super::Receipt,
    home: &'bank mut Option<Buffers>,
    remaining: Buffers,
}

impl Receipt<'_> {
    /// Borrow the actual complete source outcome.
    #[must_use]
    pub fn outcome(&self) -> &Outcome {
        self.receipt.outcome()
    }

    /// Inspect the returned generation; faults carry no current authority.
    #[must_use]
    pub const fn owner(&self) -> Option<Handle> {
        self.receipt.owner()
    }

    /// Relinquish the receipt and restore compatible empty buffers without heap activity.
    ///
    /// The bank receives the displaced prefix and cumulative trace. Buffers
    /// installed in the store remain store-owned, so capacity may differ on reuse.
    pub fn retire(self) {
        self.retire_with(&mut NativeRetirement);
    }

    fn retire_with<R: Retirement>(self, retirement: &mut R) {
        let Self {
            receipt,
            home,
            remaining,
        } = self;
        let super::Receipt {
            outcome,
            retired_state,
            retired_trace,
            ..
        } = receipt;
        *home = Some(remaining.reclaim(retired_state, retired_trace, outcome, retirement));
    }
}

impl Buffers {
    fn check(&self, admission: &Admission) -> Result<(), Error> {
        fn check<T>(values: &Vec<T>, role: Role, required: usize) -> Result<(), Error> {
            if !values.is_empty() {
                Err(Error::Occupied(role))
            } else if values.capacity() < required {
                Err(Error::Capacity {
                    role,
                    required,
                    available: values.capacity(),
                })
            } else {
                Ok(())
            }
        }
        let snapshots =
            admission.refusal.is_some() || admission.step.kind != Kind::FaultAfterAppend;
        check(&self.prefix, Role::Prefix, admission.prefix_length)?;
        check(&self.trace, Role::Trace, admission.event_count)?;
        check(&self.history, Role::History, usize::from(snapshots))?;
        check(
            &self.view,
            Role::View,
            if snapshots {
                admission.prefix_length
            } else {
                0
            },
        )?;
        check(
            &self.resource,
            Role::Resource,
            if snapshots {
                admission.prefix_length
            } else {
                0
            },
        )?;
        check(&self.cumulative, Role::Cumulative, admission.trace_length)
    }

    // Complete single-step outcomes have one packet/resource pair, or neither.
    fn reclaim<R: Retirement>(
        mut self,
        state: State,
        cumulative: Vec<Event>,
        outcome: Outcome,
        retirement: &mut R,
    ) -> Self {
        let Outcome {
            history,
            resource,
            trace,
            ..
        } = outcome;
        self.prefix = retirement.clear_booleans(state.prefix);
        self.cumulative = retirement.clear_events(cumulative);
        self.trace = retirement.clear_events(trace);
        let (history, packet) = retirement.detach_packet(history);
        if let Some(packet) = packet {
            self.view = retirement.clear_booleans(packet.view.prefix);
            self.history = history;
        }
        if let Some(resource) = resource {
            self.resource = retirement.clear_booleans(resource.prefix);
        }
        self
    }
}

// Native primitives retain backing. Detachment moves the sole child before its outer return.
trait Retirement {
    fn clear_booleans(&mut self, values: Vec<bool>) -> Vec<bool>;
    fn clear_events(&mut self, values: Vec<Event>) -> Vec<Event>;
    fn detach_packet(&mut self, values: Vec<Packet>) -> (Vec<Packet>, Option<Packet>);
}

struct NativeRetirement;

impl NativeRetirement {
    fn clear_copy<T: Copy>(mut values: Vec<T>) -> Vec<T> {
        values.clear();
        values
    }
}

impl Retirement for NativeRetirement {
    fn clear_booleans(&mut self, values: Vec<bool>) -> Vec<bool> {
        Self::clear_copy(values)
    }

    fn clear_events(&mut self, values: Vec<Event>) -> Vec<Event> {
        Self::clear_copy(values)
    }

    fn detach_packet(&mut self, mut values: Vec<Packet>) -> (Vec<Packet>, Option<Packet>) {
        let packet = values.pop();
        (values, packet)
    }
}

enum Stage {
    Prefix,
    Trace,
    History,
    View,
    Resource,
    Cumulative,
    Done,
}

struct Reservations {
    buffers: Buffers,
    stage: Stage,
    prefix_length: usize,
    event_count: usize,
    trace_length: usize,
    fault: bool,
}

impl Reservations {
    fn new(admission: &Admission, buffers: Buffers) -> Self {
        Self {
            buffers,
            stage: Stage::Prefix,
            prefix_length: admission.prefix_length,
            event_count: admission.event_count,
            trace_length: admission.trace_length,
            fault: admission.refusal.is_none() && admission.step.kind == Kind::FaultAfterAppend,
        }
    }
}

#[expect(
    clippy::mem_replace_with_default,
    reason = "the pinned extraction models explicit empty replacement"
)]
impl Reservation for Reservations {
    type Error = Error;

    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Error> {
        if length != self.prefix_length {
            return Err(Error::Sequence);
        }
        match self.stage {
            Stage::Prefix => {
                self.stage = Stage::Trace;
                Ok(mem::replace(&mut self.buffers.prefix, Vec::new()))
            }
            Stage::View => {
                self.stage = Stage::Resource;
                Ok(mem::replace(&mut self.buffers.view, Vec::new()))
            }
            Stage::Resource => {
                self.stage = Stage::Cumulative;
                Ok(mem::replace(&mut self.buffers.resource, Vec::new()))
            }
            _ => Err(Error::Sequence),
        }
    }

    fn events(&mut self, length: usize) -> Result<Vec<Event>, Error> {
        match self.stage {
            Stage::Trace => {
                if length != self.event_count {
                    return Err(Error::Sequence);
                }
                self.stage = if self.fault {
                    Stage::Cumulative
                } else {
                    Stage::History
                };
                Ok(mem::replace(&mut self.buffers.trace, Vec::new()))
            }
            Stage::Cumulative => {
                if length != self.trace_length {
                    return Err(Error::Sequence);
                }
                self.stage = Stage::Done;
                Ok(mem::replace(&mut self.buffers.cumulative, Vec::new()))
            }
            _ => Err(Error::Sequence),
        }
    }

    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Error> {
        if length != 1 {
            return Err(Error::Sequence);
        }
        match self.stage {
            Stage::History => {
                self.stage = Stage::View;
                Ok(mem::replace(&mut self.buffers.history, Vec::new()))
            }
            _ => Err(Error::Sequence),
        }
    }
}

#[allow(dead_code)]
fn bank_reservations_extraction_root(admission: &Admission, buffers: Buffers) -> Reservations {
    Reservations::new(admission, buffers)
}

#[allow(dead_code)]
fn bank_factory_extraction_root<'a>(
    store: &'a mut Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
    limits: Limits,
    storage: &mut Reservations,
) -> Result<super::Prepared<'a>, PrepareError<Error>> {
    super::prepare(store, program, handle, env, limits, storage)
}

#[allow(dead_code)]
fn bank_cancel_extraction_root<R: Retirement>(prepared: Prepared<'_, '_>, retirement: &mut R) {
    prepared.cancel_with(retirement);
}

#[allow(dead_code)]
fn bank_retire_extraction_root<R: Retirement>(receipt: Receipt<'_>, retirement: &mut R) {
    receipt.retire_with(retirement);
}

#[allow(dead_code)]
fn bank_commit_extraction_root<'bank>(prepared: Prepared<'_, 'bank>) -> Receipt<'bank> {
    prepared.commit()
}

#[cfg(test)]
mod tests;
