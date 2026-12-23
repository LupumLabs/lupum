use alloc::vec::Vec;

use minerva::metis::{Composer, DotFun, DotSet, Dotted};

use crate::core::{Owner, check_context, check_identity, check_state, ensure_count};
use crate::{
    Applied, ElementId, Error, Identity, Limits, ReceiveReceipt, Resource, SyncLimits,
    SyncResponse, Writer,
};

/// One declarative register operation in an atomic local batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegisterEdit<V> {
    /// Replaces exactly the versions observed when this operation executes.
    Assign(V),
    /// Removes exactly the observed versions, recording a fresh removal event.
    Clear,
}

/// A register read that does not choose between concurrent versions.
#[derive(Debug, PartialEq, Eq)]
pub enum RegisterRead<'a, V> {
    /// No version survives.
    Empty,
    /// Exactly one version survives.
    One {
        /// The scoped version identity.
        element: ElementId,
        /// Its stable value.
        value: &'a V,
    },
    /// Several versions survive; inspect `MultiValueRegister::versions` for all of them.
    Concurrent {
        /// Number of surviving bindings, including equal-valued concurrent writes.
        versions: usize,
    },
}

/// A scoped owned register delta or full causal state.
///
/// Fields are private. Checked kernel import establishes structural limits,
/// not truthful history, authentication, or historical binding consistency.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisterChange<V> {
    identity: Identity,
    state: Dotted<DotFun<V>>,
}

impl<V> RegisterChange<V> {
    /// The scope that must match the receiving owner.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// Immutable expert inspection of the actual kernel change.
    #[must_use]
    pub const fn kernel(&self) -> &Dotted<DotFun<V>> {
        &self.state
    }

    /// Consumes this envelope, deliberately separating routing identity and kernel state.
    #[must_use]
    pub fn into_kernel(self) -> (Identity, Dotted<DotFun<V>>) {
        (self.identity, self.state)
    }

    /// Imports an already covered kernel pair under explicit structural ceilings.
    ///
    /// The caller warrants this pair's causal context, provenance, and stable
    /// payload law. Receive additionally compares currently retained bindings.
    pub fn try_from_kernel(
        identity: Identity,
        state: Dotted<DotFun<V>>,
        limits: Limits,
    ) -> Result<Self, Error> {
        check_state(&state, state.store().len() as u128, limits)?;
        Ok(Self { identity, state })
    }

    /// Checks bounded raw parts before asking Minerva to establish causal coverage.
    ///
    /// Provenance, truthful context and stable values remain caller premises.
    pub fn try_from_parts(
        identity: Identity,
        store: DotFun<V>,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error>
    where
        V: Clone,
    {
        check_context(&context, limits)?;
        ensure_count(
            Resource::LiveBindings,
            store.len() as u128,
            limits.live_bindings,
        )?;
        let state = Dotted::try_new(store, context).map_err(|error| Error::UncoveredBinding {
            element: ElementId::new(identity, error.dot),
        })?;
        Ok(Self { identity, state })
    }
}

/// Reads a snapshot as a change, for a peer that merges it and resumes no writer.
impl<V> From<RegisterSnapshot<V>> for RegisterChange<V> {
    fn from(snapshot: RegisterSnapshot<V>) -> Self {
        Self {
            identity: snapshot.identity,
            state: snapshot.state,
        }
    }
}

/// A cloneable register record snapshot, granting no write authority.
///
/// Copying or restoring it does not justify duplicate writers or allocator
/// rollback. The caller must select the correct durable recovery state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisterSnapshot<V> {
    identity: Identity,
    state: Dotted<DotFun<V>>,
}

impl<V> RegisterSnapshot<V> {
    /// The snapshot's routing scope.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// The actual covered causal pair; no mutable kernel access is granted.
    #[must_use]
    pub const fn kernel(&self) -> &Dotted<DotFun<V>> {
        &self.state
    }

    /// Takes the record data without granting writer authority.
    #[must_use]
    pub fn into_kernel(self) -> (Identity, Dotted<DotFun<V>>) {
        (self.identity, self.state)
    }

    /// Imports covered record data; causal/provenance/value premises remain caller-owned.
    pub fn try_from_kernel(
        identity: Identity,
        state: Dotted<DotFun<V>>,
        limits: Limits,
    ) -> Result<Self, Error> {
        check_state(&state, state.store().len() as u128, limits)?;
        Ok(Self { identity, state })
    }

    /// Checks bounded raw record parts, without establishing recovery authority.
    pub fn try_from_parts(
        identity: Identity,
        store: DotFun<V>,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error>
    where
        V: Clone,
    {
        let change = RegisterChange::try_from_parts(identity, store, context, limits)?;
        Ok(Self {
            identity: change.identity,
            state: change.state,
        })
    }
}

/// Scoped causal knowledge produced by a register owner.
///
/// A claim supplies synchronization hints, not authentication, durability, or
/// delivery evidence. A stale underclaim can cause redundant transmission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisterClaim {
    identity: Identity,
    context: DotSet,
}

impl RegisterClaim {
    /// The claimant's object/domain/generation coordinates.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// Immutable expert inspection of the claimed causal knowledge.
    #[must_use]
    pub const fn context(&self) -> &DotSet {
        &self.context
    }

    /// Reconstitutes transport-neutral claim data under compact structural limits.
    ///
    /// This establishes neither claimed knowledge nor provenance. The caller
    /// warrants those facts before using the claim to omit support from a reply.
    /// Prefixes are checked by station/exception counts, never logical-dot walks.
    pub fn try_from_context(
        identity: Identity,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error> {
        check_context(&context, limits)?;
        Ok(Self { identity, context })
    }
}

/// An owned multi-value register with checked edits and synchronous admission.
///
/// Concurrent assignments survive together. Assignment supersedes the versions
/// currently observed by this owner; it never silently chooses a concurrent
/// winner. Values must remain stable, including through interior aliases.
/// The owner is not `Clone`; snapshots copy data without copying authority.
///
/// An edit supersedes everything its writer holds, so its change is the whole
/// state it leaves. A replica that receives the change shows no version that the
/// writer had observed, whichever earlier changes were lost. The change costs one
/// context row per station observed, and at most one value.
#[derive(Debug)]
pub struct MultiValueRegister<V> {
    owner: Owner<DotFun<V>>,
}

impl<V: Clone> MultiValueRegister<V> {
    /// Creates an empty independently scoped register with an asserted exclusive writer.
    #[must_use]
    pub fn new(identity: Identity, writer: Writer, limits: Limits) -> Self {
        Self {
            owner: Owner::new(identity, writer, limits),
        }
    }

    /// Resumes from caller-selected record data with a fresh exclusive-writer assertion.
    ///
    /// A copied snapshot does not make its old writer station safe to use twice.
    /// The caller must prevent concurrent use and restoration behind already
    /// published allocation. A new writer station can safely continue the same
    /// object under that station's independent exclusive assignment.
    pub fn resume(
        snapshot: RegisterSnapshot<V>,
        writer: Writer,
        limits: Limits,
    ) -> Result<Self, Error> {
        check_state(
            &snapshot.state,
            snapshot.state.store().len() as u128,
            limits,
        )?;
        Ok(Self {
            owner: Owner::adopt(snapshot.identity, writer, limits, snapshot.state),
        })
    }

    /// The object's routing coordinates.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.owner.identity
    }

    /// The station this owner is asserting exclusive use of.
    #[must_use]
    pub fn writer_station(&self) -> u32 {
        self.owner.composer.station()
    }

    /// This owner's retained-state entry-count ceilings.
    #[must_use]
    pub const fn limits(&self) -> Limits {
        self.owner.limits
    }

    /// Changes local entry-count policy after checking the retained state fits.
    ///
    /// Refused tightening preserves the old policy and state. Raising limits
    /// permits retry without snapshot recovery or a new writer assertion. This
    /// is not a replicated edit and allocates no event.
    pub fn set_limits(&mut self, limits: Limits) -> Result<(), Error> {
        check_state(self.kernel(), self.kernel().store().len() as u128, limits)?;
        self.owner.limits = limits;
        Ok(())
    }

    /// Borrows the actual causal kernel, without mutation capability.
    #[must_use]
    pub fn kernel(&self) -> &Dotted<DotFun<V>> {
        self.owner.composer.state()
    }

    /// Copies record data for caller-managed persistence or explicit recovery.
    #[must_use]
    pub fn snapshot(&self) -> RegisterSnapshot<V> {
        RegisterSnapshot {
            identity: self.identity(),
            state: self.kernel().clone(),
        }
    }

    /// Consumes the writable owner and exports a record snapshot.
    ///
    /// Minerva's composer exposes state by borrow, so this export clones its
    /// pair before dropping the owner. It establishes no durable handoff.
    #[must_use]
    pub fn into_snapshot(self) -> RegisterSnapshot<V> {
        self.snapshot()
    }

    /// Reads emptiness, one version, or surfaced concurrency without choosing a winner.
    #[must_use]
    pub fn read(&self) -> RegisterRead<'_, V> {
        let store = self.kernel().store();
        match store.len() {
            0 => RegisterRead::Empty,
            1 => match store.iter().next() {
                Some((dot, value)) => RegisterRead::One {
                    element: self.owner.element(dot),
                    value,
                },
                None => RegisterRead::Empty,
            },
            versions => RegisterRead::Concurrent { versions },
        }
    }

    /// Iterates every surviving version in kernel dot order, including equal-valued siblings.
    pub fn versions(&self) -> impl Iterator<Item = (ElementId, &V)> + '_ {
        let identity = self.identity();
        self.kernel()
            .store()
            .iter()
            .map(move |(dot, value)| (ElementId::new(identity, dot), value))
    }

    /// Assigns one value over all currently observed versions, publishing before returning.
    pub fn assign(&mut self, value: V) -> Result<Applied<RegisterChange<V>>, Error> {
        let next = self.owner.next_local_dot()?;
        self.owner.preflight_local_event(next, 1)?;
        let mut events = Vec::with_capacity(1);
        let seen = Dotted::from_context(self.kernel().context().clone());
        let (dot, mut state) = self
            .owner
            .composer
            .compose_super(|dot| DotFun::singleton(dot, value), DotFun::observed);
        // The edit displaced all that was live, so with all that was seen it is
        // the whole state. This merge does not clone the value.
        state.merge_from(&seen);
        events.push(self.owner.element(dot));
        Ok(Applied {
            change: RegisterChange {
                identity: self.identity(),
                state,
            },
            events,
        })
    }

    /// Removes observed versions and records a fresh context-only event, even when empty.
    pub fn clear(&mut self) -> Result<Applied<RegisterChange<V>>, Error> {
        let next = self.owner.next_local_dot()?;
        let mut observed = self.kernel().store().observed();
        self.owner.preflight_local_event(next, 0)?;
        let mut events = Vec::with_capacity(1);
        let (dot, _) = self.owner.composer.compose(|dot| {
            let _ = observed.insert(dot);
            (DotFun::new(), observed)
        });
        events.push(self.owner.element(dot));
        Ok(Applied {
            change: self.snapshot().into(),
            events,
        })
    }

    /// Atomically publishes a finite sequence of assignments and clears.
    ///
    /// Each operation observes earlier operations in this batch. Every
    /// intermediate candidate must fit the state ceilings. The method consumes
    /// at most `max_operations + 1` input items, refusing the extra item before
    /// editing it. No final IDs escape on refusal. Input-iterator side effects,
    /// payload cloning effects, and interior alias mutation are not rolled back.
    /// Atomicity covers this local owner, not other owners or distributed readers.
    /// The change is the state after the last edit, or empty for an empty batch.
    pub fn apply_batch(
        &mut self,
        edits: impl IntoIterator<Item = RegisterEdit<V>>,
        max_operations: usize,
    ) -> Result<Applied<RegisterChange<V>>, Error> {
        let mut candidate = self.owner.composer.clone();
        let mut events = Vec::new();
        for edit in edits {
            ensure_count(
                Resource::BatchOperations,
                events.len() as u128 + 1,
                max_operations,
            )?;
            Owner::next(&candidate)?;
            let (dot, _) = match edit {
                RegisterEdit::Assign(value) => {
                    candidate.compose_super(|dot| DotFun::singleton(dot, value), DotFun::observed)
                }
                RegisterEdit::Clear => {
                    let mut observed = candidate.state().store().observed();
                    candidate.compose(|dot| {
                        let _ = observed.insert(dot);
                        (DotFun::new(), observed)
                    })
                }
            };
            check_state(
                candidate.state(),
                candidate.state().store().len() as u128,
                self.limits(),
            )?;
            events.push(self.owner.element(dot));
        }
        let state = if events.is_empty() {
            Dotted::new()
        } else {
            candidate.state().clone()
        };
        self.owner.composer = candidate;
        Ok(Applied {
            change: RegisterChange {
                identity: self.identity(),
                state,
            },
            events,
        })
    }

    /// Copies this owner's scoped causal claim.
    #[must_use]
    pub fn claim(&self) -> RegisterClaim {
        RegisterClaim {
            identity: self.identity(),
            context: self.kernel().context().clone(),
        }
    }

    /// Answers a scoped claim using a bounded kernel delta or compact full-state fallback.
    ///
    /// Both modes have the merge meaning of the full current state for an
    /// honestly claimed peer. Output ceilings apply independently in both modes.
    /// Payload byte size and comparison/clone cost remain caller concerns.
    ///
    /// A [`Delta`](crate::SyncMode::Delta) is for the claimant alone, unlike the change of
    /// an edit. It leaves out versions that the claim covers, but names what they
    /// replaced. Another replica that merges it can lose a version without showing
    /// the one that replaced it, until it syncs by its own claim. A
    /// [`FullState`](crate::SyncMode::FullState) leaves nothing out and suits any replica.
    pub fn changes_since(
        &self,
        claim: &RegisterClaim,
        limits: SyncLimits,
    ) -> Result<SyncResponse<RegisterChange<V>>, Error> {
        let (state, mode) = self.owner.sync(
            claim.identity,
            &claim.context,
            self.kernel().store().len(),
            limits,
        )?;
        let change = RegisterChange::try_from_kernel(self.identity(), state, limits.output)?;
        Ok(SyncResponse { change, mode })
    }
}

impl<V: Clone + Eq> MultiValueRegister<V> {
    /// Checks and synchronously merges a register change, with inert refusal.
    ///
    /// Scope and input limits are checked before the writer frontier and retained
    /// bindings; merged-state limits are checked before publication. Claims
    /// ahead of this owner's writer frontier refuse as a recovery signal.
    /// The caller authenticates traffic and warrants truthful context and stable
    /// values. Comparisons detect disagreement only where both sides retain the
    /// same dot; removed historical values are not remembered by this frontend.
    pub fn receive(&mut self, change: &RegisterChange<V>) -> Result<ReceiveReceipt, Error> {
        check_identity(self.identity(), change.identity)?;
        check_state(
            &change.state,
            change.state.store().len() as u128,
            self.limits(),
        )?;
        self.owner.receive_frontier(change.state.context())?;
        for (dot, incoming) in change.state.store() {
            if self
                .kernel()
                .store()
                .get(dot)
                .is_some_and(|held| held != incoming)
            {
                return Err(Error::BindingConflict {
                    element: self.owner.element(dot),
                });
            }
        }
        let candidate = self.kernel().merge(&change.state);
        check_state(&candidate, candidate.store().len() as u128, self.limits())?;
        let changed = candidate != *self.kernel();
        self.owner.composer = Composer::adopt(self.writer_station(), candidate);
        Ok(ReceiveReceipt {
            identity: self.identity(),
            changed,
        })
    }
}
