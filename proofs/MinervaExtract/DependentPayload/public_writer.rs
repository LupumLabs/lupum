//! Source consumer of the existing generated writer owners. Queue removal is
//! modeled acquisition evidence, not an assertion of external native authority.

use super::public_controller::{self as controller, Boundary, Control, ReplyCode, Request};
use super::{Packet, Produced, ReleaseOutcome, Uncertain, WriteOutcome, Written, protocol};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Key {
    pub occurrence: u32,
    pub epoch: u32,
}

enum Cell<'a> {
    Vacant,
    Ready {
        key: Key,
        slot: protocol::Slot,
        queued: Option<protocol::Event>,
        owner: Produced<'a>,
    },
    Held {
        key: Key,
    },
    Spent {
        key: Key,
        packet: Packet,
    },
    Written {
        key: Key,
        owner: Written<'a>,
    },
    Uncertain {
        key: Key,
        owner: Uncertain<'a>,
    },
}

/// Scalar borrows belong to the retained owners; this store has no self-reference.
#[must_use = "the store may retain unfinished writer ownership"]
pub struct Store<'a> {
    control: Control,
    next_occurrence: Option<u32>,
    cell0: Cell<'a>,
    cell1: Cell<'a>,
}

/// Non-Copy and non-Clone acquisition data; only this module can construct it.
#[must_use = "return or consume the actual acquired writer owner"]
pub struct HeldGrant<'a> {
    selected: bool,
    key: Key,
    event: protocol::Event,
    owner: Produced<'a>,
}

fn key(cell: &Cell<'_>) -> Option<Key> {
    match cell {
        Cell::Vacant => None,
        Cell::Ready { key, .. }
        | Cell::Held { key }
        | Cell::Spent { key, .. }
        | Cell::Written { key, .. }
        | Cell::Uncertain { key, .. } => Some(*key),
    }
}

fn cell<'view, 'owner>(store: &'view Store<'owner>, selected: bool) -> &'view Cell<'owner> {
    if selected { &store.cell1 } else { &store.cell0 }
}

fn vacant(cell: &Cell<'_>) -> bool {
    matches!(cell, Cell::Vacant)
}

fn available(cell: &Cell<'_>) -> bool {
    match cell {
        Cell::Ready {
            key,
            slot,
            queued: Some(event),
            ..
        } if event.value == key.occurrence && event.incarnation == key.epoch => {
            matches!(
                protocol::dispatch(*slot, event.incarnation, Some(key.epoch)),
                protocol::Decision::Ready
            )
        }
        _ => false,
    }
}

fn snapshot(store: &Store<'_>) -> controller::Store {
    match store.control {
        Control::Empty => controller::Store::Empty,
        Control::Only0 => controller::Store::Only0 {
            open0: available(&store.cell0),
        },
        Control::Only1 => controller::Store::Only1 {
            open1: available(&store.cell1),
        },
        Control::Both01 => controller::Store::Both01 {
            open0: available(&store.cell0),
            open1: available(&store.cell1),
        },
        Control::Both10 => controller::Store::Both10 {
            open0: available(&store.cell0),
            open1: available(&store.cell1),
        },
    }
}

fn equal_key(first: Option<Key>, second: Key) -> bool {
    match first {
        Some(first) => first.occurrence == second.occurrence && first.epoch == second.epoch,
        None => false,
    }
}

pub fn observe_use(store: &Store<'_>, query: Key) -> Option<Boundary> {
    controller::observe(
        snapshot(store),
        Request::Use {
            equal0: equal_key(key(&store.cell0), query),
            equal1: equal_key(key(&store.cell1), query),
        },
    )
}

enum Acquired<'a> {
    Granted(HeldGrant<'a>),
    Refused {
        cell: Cell<'a>,
        reason: protocol::Pending,
    },
    WrongOccurrence {
        cell: Cell<'a>,
        event: protocol::Event,
    },
    WrongPhase(Cell<'a>),
}

fn acquire(cell: Cell<'_>, selected: bool) -> Acquired<'_> {
    match cell {
        Cell::Ready {
            key,
            slot,
            mut queued,
            owner,
        } => match protocol::take(slot, &mut queued, key.epoch) {
            Ok(event) => {
                if event.value == key.occurrence && event.incarnation == key.epoch {
                    Acquired::Granted(HeldGrant {
                        selected,
                        key,
                        event,
                        owner,
                    })
                } else {
                    Acquired::WrongOccurrence {
                        cell: Cell::Ready {
                            key,
                            slot,
                            queued,
                            owner,
                        },
                        event,
                    }
                }
            }
            Err(reason) => Acquired::Refused {
                cell: Cell::Ready {
                    key,
                    slot,
                    queued,
                    owner,
                },
                reason,
            },
        },
        cell => Acquired::WrongPhase(cell),
    }
}

enum Consumed<'a> {
    Completed {
        key: Key,
        event: protocol::Event,
        packet: Packet,
    },
    ReleasedEarly {
        key: Key,
        event: protocol::Event,
        packet: Packet,
    },
    Retryable {
        key: Key,
        event: protocol::Event,
        owner: Written<'a>,
    },
    Uncertain {
        key: Key,
        event: protocol::Event,
        owner: Uncertain<'a>,
    },
}

fn consume(grant: HeldGrant<'_>) -> Consumed<'_> {
    let HeldGrant {
        key, event, owner, ..
    } = grant;
    match owner.write() {
        WriteOutcome::Written(written) => match written.release() {
            ReleaseOutcome::Released(packet) => Consumed::Completed { key, event, packet },
            ReleaseOutcome::Retryable(owner) => Consumed::Retryable { key, event, owner },
            ReleaseOutcome::Uncertain(owner) => Consumed::Uncertain { key, event, owner },
        },
        WriteOutcome::ReleasedEarly(packet) => Consumed::ReleasedEarly { key, event, packet },
        WriteOutcome::Uncertain(owner) => Consumed::Uncertain { key, event, owner },
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    WrongPhase,
    WrongOccurrence(protocol::Event),
    Acquire(protocol::Pending),
    WrongGrant,
    WrongCode,
    ReleasedEarly,
    Retryable,
    Uncertain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseReply {
    Unavailable(Key),
    Entered {
        code: ReplyCode,
        key: Key,
        event: protocol::Event,
    },
    Fault {
        code: ReplyCode,
        fault: Fault,
    },
    BadObservation,
}

#[must_use = "the result retains the store and any unfinished acquired ownership"]
pub struct UseResult<'a> {
    pub store: Store<'a>,
    pub reply: UseReply,
    pub held: Option<HeldGrant<'a>>,
}

fn replace_cell<'a>(store: Store<'a>, selected: bool, cell: Cell<'a>) -> (Cell<'a>, Store<'a>) {
    let Store {
        control,
        next_occurrence,
        cell0,
        cell1,
    } = store;
    if selected {
        (
            cell1,
            Store {
                control,
                next_occurrence,
                cell0,
                cell1: cell,
            },
        )
    } else {
        (
            cell0,
            Store {
                control,
                next_occurrence,
                cell0: cell,
                cell1,
            },
        )
    }
}

fn check_grant(cell: &Cell<'_>, selected: bool, grant: &HeldGrant<'_>) -> bool {
    match cell {
        Cell::Held { key } => {
            selected == grant.selected
                && key.occurrence == grant.key.occurrence
                && key.epoch == grant.key.epoch
                && grant.event.value == key.occurrence
                && grant.event.incarnation == key.epoch
        }
        _ => false,
    }
}

fn complete<'a>(
    store: Store<'a>,
    selected: bool,
    cell: Cell<'a>,
    reply: UseReply,
) -> UseResult<'a> {
    let (_held_marker, store) = replace_cell(store, selected, cell);
    UseResult {
        store,
        reply,
        held: None,
    }
}

fn finish<'a>(
    store: Store<'a>,
    selected: bool,
    code: ReplyCode,
    grant: HeldGrant<'a>,
) -> UseResult<'a> {
    if !check_grant(cell(&store, selected), selected, &grant) {
        return UseResult {
            store,
            reply: UseReply::Fault {
                code,
                fault: Fault::WrongGrant,
            },
            held: Some(grant),
        };
    }
    match consume(grant) {
        Consumed::Completed { key, event, packet } => complete(
            store,
            selected,
            Cell::Spent { key, packet },
            UseReply::Entered { code, key, event },
        ),
        Consumed::ReleasedEarly { key, packet, .. } => complete(
            store,
            selected,
            Cell::Spent { key, packet },
            UseReply::Fault {
                code,
                fault: Fault::ReleasedEarly,
            },
        ),
        Consumed::Retryable { key, owner, .. } => complete(
            store,
            selected,
            Cell::Written { key, owner },
            UseReply::Fault {
                code,
                fault: Fault::Retryable,
            },
        ),
        Consumed::Uncertain { key, owner, .. } => complete(
            store,
            selected,
            Cell::Uncertain { key, owner },
            UseReply::Fault {
                code,
                fault: Fault::Uncertain,
            },
        ),
    }
}

fn enter(store: Store<'_>, selected: bool, code: ReplyCode) -> UseResult<'_> {
    let (cell, store) = replace_cell(store, selected, Cell::Vacant);
    match acquire(cell, selected) {
        Acquired::Granted(grant) => {
            let (_vacant, store) = replace_cell(store, selected, Cell::Held { key: grant.key });
            finish(store, selected, code, grant)
        }
        Acquired::Refused { cell, reason } => {
            let (_vacant, store) = replace_cell(store, selected, cell);
            UseResult {
                store,
                reply: UseReply::Fault {
                    code,
                    fault: Fault::Acquire(reason),
                },
                held: None,
            }
        }
        Acquired::WrongOccurrence { cell, event } => {
            let (_vacant, store) = replace_cell(store, selected, cell);
            UseResult {
                store,
                reply: UseReply::Fault {
                    code,
                    fault: Fault::WrongOccurrence(event),
                },
                held: None,
            }
        }
        Acquired::WrongPhase(cell) => {
            let (_vacant, store) = replace_cell(store, selected, cell);
            UseResult {
                store,
                reply: UseReply::Fault {
                    code,
                    fault: Fault::WrongPhase,
                },
                held: None,
            }
        }
    }
}

impl<'a> Store<'a> {
    pub fn new() -> Self {
        Self {
            control: Control::Empty,
            next_occurrence: Some(0),
            cell0: Cell::Vacant,
            cell1: Cell::Vacant,
        }
    }

    pub fn control(&self) -> Control {
        self.control
    }

    pub fn next_occurrence(&self) -> Option<u32> {
        self.next_occurrence
    }

    pub fn packet(&self, selected: bool) -> Option<&Packet> {
        match cell(self, selected) {
            Cell::Vacant | Cell::Held { .. } => None,
            Cell::Ready { owner, .. } => Some(&owner.packet),
            Cell::Spent { packet, .. } => Some(packet),
            Cell::Written { owner, .. } => Some(&owner.packet),
            Cell::Uncertain { owner, .. } => Some(&owner.packet),
        }
    }

    /// Observation, selection, queue removal and use occur in this one source call.
    /// No saved descriptor, callback or intervening environment operation is accepted.
    pub fn use_query(self, query: Key) -> UseResult<'a> {
        let Some(boundary) = observe_use(&self, query) else {
            return UseResult {
                store: self,
                reply: UseReply::BadObservation,
                held: None,
            };
        };
        match controller::choose(boundary) {
            ReplyCode::Enter0 => enter(self, false, ReplyCode::Enter0),
            ReplyCode::Enter1 => enter(self, true, ReplyCode::Enter1),
            ReplyCode::Unavailable => UseResult {
                store: self,
                reply: UseReply::Unavailable(query),
                held: None,
            },
            code => UseResult {
                store: self,
                reply: UseReply::Fault {
                    code,
                    fault: Fault::WrongCode,
                },
                held: None,
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreparationError {
    Full,
    Exhausted,
    Inconsistent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstallReply {
    Kept { code: ReplyCode, key: Key },
    NotAdmitted(PreparationError),
}

#[must_use = "rejected installation returns the complete supplied owner"]
pub struct InstallResult<'a> {
    pub store: Store<'a>,
    pub reply: InstallReply,
    pub returned: Option<Produced<'a>>,
}

fn preparation(store: &Store<'_>) -> Result<u32, PreparationError> {
    match store.control {
        Control::Both01 | Control::Both10 => return Err(PreparationError::Full),
        _ => (),
    }
    match store.next_occurrence {
        Some(occurrence) => Ok(occurrence),
        None => Err(PreparationError::Exhausted),
    }
}

impl<'a> Store<'a> {
    /// Admission/identifier preparation precedes the protocol Return boundary.
    /// Exhaustion is not a reply code. Keys never recycle within this store lineage.
    pub fn install(self, epoch: u32, owner: Produced<'a>) -> InstallResult<'a> {
        let occurrence = match preparation(&self) {
            Ok(occurrence) => occurrence,
            Err(error) => {
                return InstallResult {
                    store: self,
                    reply: InstallReply::NotAdmitted(error),
                    returned: Some(owner),
                };
            }
        };
        let Some(boundary) = controller::observe(snapshot(&self), Request::Return) else {
            return InstallResult {
                store: self,
                reply: InstallReply::NotAdmitted(PreparationError::Inconsistent),
                returned: Some(owner),
            };
        };
        let code = controller::choose(boundary);
        let selected = match code {
            ReplyCode::Keep0 => false,
            ReplyCode::Keep1 => true,
            _ => {
                return InstallResult {
                    store: self,
                    reply: InstallReply::NotAdmitted(PreparationError::Inconsistent),
                    returned: Some(owner),
                };
            }
        };
        if !vacant(cell(&self, selected)) {
            return InstallResult {
                store: self,
                reply: InstallReply::NotAdmitted(PreparationError::Inconsistent),
                returned: Some(owner),
            };
        }
        let key = Key { occurrence, epoch };
        let (_vacant, mut store) = replace_cell(
            self,
            selected,
            Cell::Ready {
                key,
                slot: protocol::Slot::Active(epoch),
                queued: Some(protocol::Event {
                    incarnation: epoch,
                    value: occurrence,
                }),
                owner,
            },
        );
        store.control = controller::next_control(boundary);
        store.next_occurrence = occurrence.checked_add(1);
        InstallResult {
            store,
            reply: InstallReply::Kept { code, key },
            returned: None,
        }
    }
}

#[must_use = "the producer outcome retains every existing owner"]
pub enum ProduceResult<'a> {
    Installed(InstallResult<'a>),
    Refused {
        store: Store<'a>,
        error: super::continuation::Error,
    },
    NotAdmitted {
        store: Store<'a>,
        error: PreparationError,
    },
}

pub fn produce_install<'a>(
    store: Store<'a>,
    epoch: u32,
    input: super::collection::Input,
    capacity: usize,
    index: usize,
    remaining: &mut usize,
    scalar: &'a mut u32,
) -> ProduceResult<'a> {
    if let Err(error) = preparation(&store) {
        return ProduceResult::NotAdmitted { store, error };
    }
    match super::produce(input, capacity, index, remaining, scalar) {
        Ok(owner) => ProduceResult::Installed(store.install(epoch, owner)),
        Err(error) => ProduceResult::Refused { store, error },
    }
}

fn revoke_cell(cell: Cell<'_>) -> Cell<'_> {
    match cell {
        Cell::Ready {
            key,
            mut slot,
            mut queued,
            owner,
        } => {
            if protocol::retire(&mut slot, key.epoch) {
                queued = None;
            }
            Cell::Ready {
                key,
                slot,
                queued,
                owner,
            }
        }
        other => other,
    }
}

#[must_use = "maintenance retains enrolled ownership"]
pub struct MaintainResult<'a> {
    pub store: Store<'a>,
    pub code: ReplyCode,
}

impl<'a> Store<'a> {
    /// The private maintenance subset is not supplied to the public chooser.
    pub fn maintain(self, revoke0: bool, revoke1: bool) -> MaintainResult<'a> {
        let Store {
            control,
            next_occurrence,
            cell0,
            cell1,
        } = self;
        let mut store = Store {
            control,
            next_occurrence,
            cell0: if revoke0 { revoke_cell(cell0) } else { cell0 },
            cell1: if revoke1 { revoke_cell(cell1) } else { cell1 },
        };
        let boundary = Boundary::Maintaining(store.control);
        let code = controller::choose(boundary);
        store.control = controller::next_control(boundary);
        MaintainResult { store, code }
    }
}

/// Retirement transfers unfinished ownership to the caller for cancellation or
/// reconciliation. It does not silently drop or claim release of that owner.
#[must_use = "the removed cell may still own an unfinished writer"]
pub enum RemovedOwner<'a> {
    Pending {
        owner: Produced<'a>,
        slot: protocol::Slot,
        queued: Option<protocol::Event>,
    },
    Written(Written<'a>),
    Uncertain(Uncertain<'a>),
    Packet(Packet),
}

#[must_use = "handle the complete removed owner"]
pub struct Retired<'a> {
    pub key: Key,
    pub owner: RemovedOwner<'a>,
}

fn remove(cell: Cell<'_>) -> Result<Retired<'_>, Cell<'_>> {
    match cell {
        Cell::Ready {
            key,
            mut slot,
            queued,
            owner,
        } => {
            let _closed = protocol::retire(&mut slot, key.epoch);
            Ok(Retired {
                key,
                owner: RemovedOwner::Pending {
                    owner,
                    slot,
                    queued,
                },
            })
        }
        Cell::Spent { key, packet } => Ok(Retired {
            key,
            owner: RemovedOwner::Packet(packet),
        }),
        Cell::Written { key, owner } => Ok(Retired {
            key,
            owner: RemovedOwner::Written(owner),
        }),
        Cell::Uncertain { key, owner } => Ok(Retired {
            key,
            owner: RemovedOwner::Uncertain(owner),
        }),
        other => Err(other),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetireReply {
    Dropped(ReplyCode),
    Empty,
    Inconsistent,
}

#[must_use = "retirement returns both the remaining store and removed ownership"]
pub struct RetireResult<'a> {
    pub store: Store<'a>,
    pub reply: RetireReply,
    pub removed: Option<Retired<'a>>,
}

impl<'a> Store<'a> {
    pub fn retire_oldest(self) -> RetireResult<'a> {
        let Some(boundary) = controller::observe(snapshot(&self), Request::RetireOldest) else {
            return RetireResult {
                store: self,
                reply: RetireReply::Empty,
                removed: None,
            };
        };
        let code = controller::choose(boundary);
        let selected = match code {
            ReplyCode::Drop0 => false,
            ReplyCode::Drop1 => true,
            _ => {
                return RetireResult {
                    store: self,
                    reply: RetireReply::Inconsistent,
                    removed: None,
                };
            }
        };
        let (cell, mut store) = replace_cell(self, selected, Cell::Vacant);
        match remove(cell) {
            Ok(removed) => {
                store.control = controller::next_control(boundary);
                RetireResult {
                    store,
                    reply: RetireReply::Dropped(code),
                    removed: Some(removed),
                }
            }
            Err(cell) => {
                let (_vacant, store) = replace_cell(store, selected, cell);
                RetireResult {
                    store,
                    reply: RetireReply::Inconsistent,
                    removed: None,
                }
            }
        }
    }
}

impl<'a> HeldGrant<'a> {
    /// Return the original owner deliberately when a rejected grant needs cancellation.
    pub fn return_owner(self) -> (Key, protocol::Event, Produced<'a>) {
        (self.key, self.event, self.owner)
    }
}

#[cfg(test)]
#[path = "public_writer_tests.rs"]
mod tests;
