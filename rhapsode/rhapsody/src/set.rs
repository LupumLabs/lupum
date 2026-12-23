use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use minerva::metis::{Composer, Dot, DotMap, DotSet, Dotted};

use crate::core::{Owner, check_context, check_identity, check_state, context_len, ensure_count};
use crate::{
    Applied, ElementId, Error, Identity, Limits, ReceiveReceipt, Resource, SyncLimits,
    SyncResponse, Writer,
};

type Kernel<K> = Dotted<DotMap<K, DotSet>>;

fn live_bindings<K>(state: &Kernel<K>) -> u128 {
    state
        .store()
        .iter()
        .map(|(_, dots)| context_len(dots))
        .sum()
}

fn bindings<'a, K: Ord + Clone>(
    identity: Identity,
    store: &'a DotMap<K, DotSet>,
    context: &DotSet,
    limits: Limits,
) -> Result<BTreeMap<Dot, &'a K>, Error> {
    check_context(context, limits)?;
    // Each canonical map key and each nonempty nested station row accounts
    // for at least one live binding. Refuse those lower bounds before walking
    // an oversized input, then count prefixes without enumerating their dots.
    ensure_count(
        Resource::LiveBindings,
        store.len() as u128,
        limits.live_bindings,
    )?;
    let mut live = 0;
    for (_, dots) in store {
        ensure_count(
            Resource::LiveBindings,
            live + dots.station_count() as u128,
            limits.live_bindings,
        )?;
        live += context_len(dots);
        ensure_count(Resource::LiveBindings, live, limits.live_bindings)?;
    }
    let mut found = BTreeMap::new();
    for (key, dots) in store {
        for dot in dots.dots() {
            if let Some(held) = found.insert(dot, key)
                && held != key
            {
                return Err(Error::BindingConflict {
                    element: ElementId::new(identity, dot),
                });
            }
        }
    }
    Ok(found)
}

/// One declarative observed-set operation in an atomic local batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SetEdit<K> {
    /// Adds a fresh presence binding, including when this key is already present.
    Insert(K),
    /// Removes additions observed under this key and records a fresh event.
    Remove(K),
}

/// A scoped owned observed-set delta or full causal state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetChange<K> {
    identity: Identity,
    state: Kernel<K>,
}

impl<K> SetChange<K> {
    /// The scope that must match a receiving owner.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// Borrows the actual covered kernel pair for expert inspection.
    #[must_use]
    pub const fn kernel(&self) -> &Kernel<K> {
        &self.state
    }

    /// Consumes the envelope, deliberately separating its identity from kernel state.
    #[must_use]
    pub fn into_kernel(self) -> (Identity, Kernel<K>) {
        (self.identity, self.state)
    }
}

impl<K: Ord + Clone> SetChange<K> {
    /// Imports covered kernel data, checking limits and retained cross-key dot uniqueness.
    ///
    /// The caller still warrants provenance, truthful causal context and stable
    /// key meanings. Receive compares incoming bindings with the owner's retained keys.
    pub fn try_from_kernel(
        identity: Identity,
        state: Kernel<K>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let _ = bindings(identity, state.store(), state.context(), limits)?;
        Ok(Self { identity, state })
    }

    /// Checks raw context representation and live cardinality before coverage enumeration.
    ///
    /// Even a compact nested live prefix must fit the live-binding cap. Minerva
    /// then establishes coverage over that bounded support. No authenticity or
    /// historical truth is inferred from these checks.
    pub fn try_from_parts(
        identity: Identity,
        store: DotMap<K, DotSet>,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error> {
        let _ = bindings(identity, &store, &context, limits)?;
        let state = Dotted::try_new(store, context).map_err(|error| Error::UncoveredBinding {
            element: ElementId::new(identity, error.dot),
        })?;
        Ok(Self { identity, state })
    }
}

/// Reads a snapshot as a change, for a peer that merges it and resumes no writer.
impl<K> From<SetSnapshot<K>> for SetChange<K> {
    fn from(snapshot: SetSnapshot<K>) -> Self {
        Self {
            identity: snapshot.identity,
            state: snapshot.state,
        }
    }
}

/// A cloneable observed-set record snapshot, granting no writer authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetSnapshot<K> {
    identity: Identity,
    state: Kernel<K>,
}

impl<K> SetSnapshot<K> {
    /// The snapshot's object/domain/generation coordinates.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// Immutable expert inspection of the covered kernel pair.
    #[must_use]
    pub const fn kernel(&self) -> &Kernel<K> {
        &self.state
    }

    /// Takes record data, without authorizing another writer.
    #[must_use]
    pub fn into_kernel(self) -> (Identity, Kernel<K>) {
        (self.identity, self.state)
    }
}

impl<K: Ord + Clone> SetSnapshot<K> {
    /// Imports covered record data under structural limits and cross-key uniqueness.
    ///
    /// This checks neither historical truth nor whether allocator rollback is safe.
    pub fn try_from_kernel(
        identity: Identity,
        state: Kernel<K>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let _ = bindings(identity, state.store(), state.context(), limits)?;
        Ok(Self { identity, state })
    }

    /// Checks bounded raw parts before coverage, without authorizing allocator recovery.
    pub fn try_from_parts(
        identity: Identity,
        store: DotMap<K, DotSet>,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error> {
        let change = SetChange::try_from_parts(identity, store, context, limits)?;
        Ok(Self {
            identity: change.identity,
            state: change.state,
        })
    }
}

/// Scoped causal knowledge copied from an observed-set owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetClaim {
    identity: Identity,
    context: DotSet,
}

impl SetClaim {
    /// The claim's routing scope.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// Immutable expert inspection of the claimed causal knowledge.
    #[must_use]
    pub const fn context(&self) -> &DotSet {
        &self.context
    }

    /// Reconstitutes a claim using station/exception preflight without prefix enumeration.
    ///
    /// Structural admission does not certify claimed knowledge, authenticity or
    /// provenance. The caller warrants this context before using it for sync.
    pub fn try_from_context(
        identity: Identity,
        context: DotSet,
        limits: Limits,
    ) -> Result<Self, Error> {
        check_context(&context, limits)?;
        Ok(Self { identity, context })
    }
}

/// An independently scoped observed-remove set with one asserted exclusive writer.
///
/// A key is present while any addition survives. Removal supersedes exactly the
/// additions observed by this owner, so concurrent unseen additions survive.
/// Keys must keep their meaning and ordering, including through interior aliases.
/// This writable owner is not `Clone`.
#[derive(Debug)]
pub struct ObservedSet<K> {
    owner: Owner<DotMap<K, DotSet>>,
}

impl<K: Ord + Clone> ObservedSet<K> {
    /// Creates an empty observed set with caller-assigned identity and exclusive writer.
    #[must_use]
    pub fn new(identity: Identity, writer: Writer, limits: Limits) -> Self {
        Self {
            owner: Owner::new(identity, writer, limits),
        }
    }

    /// Resumes caller-selected record data under an explicit exclusive-writer assertion.
    ///
    /// Cloning a snapshot does not authorize using its writer twice or restoring
    /// allocation behind published events. A new exclusively assigned station
    /// can continue the same object without reusing the old station's identities.
    pub fn resume(snapshot: SetSnapshot<K>, writer: Writer, limits: Limits) -> Result<Self, Error> {
        let _ = bindings(
            snapshot.identity,
            snapshot.state.store(),
            snapshot.state.context(),
            limits,
        )?;
        Ok(Self {
            owner: Owner::adopt(snapshot.identity, writer, limits, snapshot.state),
        })
    }

    /// This object's routing coordinates.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.owner.identity
    }

    /// The station this owner asserts exclusive use of.
    #[must_use]
    pub fn writer_station(&self) -> u32 {
        self.owner.composer.station()
    }

    /// This owner's retained-state entry-count ceilings.
    #[must_use]
    pub const fn limits(&self) -> Limits {
        self.owner.limits
    }

    /// Changes local entry-count policy if the retained state fits the new ceilings.
    ///
    /// Refused tightening preserves policy and state; increases support ordinary
    /// receive retries without reopening recovery or writer authority. No
    /// replicated event is allocated.
    pub fn set_limits(&mut self, limits: Limits) -> Result<(), Error> {
        check_state(self.kernel(), live_bindings(self.kernel()), limits)?;
        self.owner.limits = limits;
        Ok(())
    }

    /// Immutable expert inspection of the actual causal pair.
    #[must_use]
    pub fn kernel(&self) -> &Kernel<K> {
        self.owner.composer.state()
    }

    /// Copies record data for caller-owned persistence and recovery.
    #[must_use]
    pub fn snapshot(&self) -> SetSnapshot<K> {
        SetSnapshot {
            identity: self.identity(),
            state: self.kernel().clone(),
        }
    }

    /// Consumes the writable owner and exports record data.
    ///
    /// This clones Minerva's borrowed composer state before dropping the owner;
    /// it does not establish a durable or exclusive handoff.
    #[must_use]
    pub fn into_snapshot(self) -> SetSnapshot<K> {
        self.snapshot()
    }

    /// Whether at least one addition under `key` survives.
    #[must_use]
    pub fn contains(&self, key: &K) -> bool {
        self.kernel().store().get(key).is_some()
    }

    /// Iterates present keys in their stable ordering.
    pub fn iter(&self) -> impl Iterator<Item = &K> + '_ {
        self.kernel().store().iter().map(|(key, _)| key)
    }

    /// Number of present keys, which can be smaller than the surviving addition count.
    #[must_use]
    pub fn len(&self) -> usize {
        self.kernel().store().len()
    }

    /// Whether no key is present.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.kernel().store().is_empty()
    }

    /// Iterates the surviving scoped addition identities for a key.
    pub fn additions<'a>(&'a self, key: &'a K) -> impl Iterator<Item = ElementId> + 'a {
        let identity = self.identity();
        self.kernel()
            .store()
            .get(key)
            .into_iter()
            .flat_map(|dots| dots.dots())
            .map(move |dot| ElementId::new(identity, dot))
    }

    /// Adds one fresh presence binding and publishes its owned change and event receipt.
    ///
    /// A present key gains a further binding, which counts against
    /// [`Limits::live_bindings`] until the key is removed. To renew a key without
    /// growth, remove and insert it in one [`apply_batch`](Self::apply_batch).
    pub fn insert(&mut self, key: K) -> Result<Applied<SetChange<K>>, Error> {
        let next = self.owner.next_local_dot()?;
        let live_after = live_bindings(self.kernel()) + 1;
        self.owner.preflight_local_event(next, live_after)?;
        let mut events = Vec::with_capacity(1);
        let (dot, state) = self.owner.composer.compose(|dot| {
            let mut dots = DotSet::new();
            let _ = dots.insert(dot);
            (DotMap::singleton(key, dots), DotSet::new())
        });
        events.push(self.owner.element(dot));
        Ok(Applied {
            change: SetChange {
                identity: self.identity(),
                state,
            },
            events,
        })
    }

    /// Removes observed additions and records a fresh context-only event, even when absent.
    pub fn remove(&mut self, key: &K) -> Result<Applied<SetChange<K>>, Error> {
        let next = self.owner.next_local_dot()?;
        let mut observed = self.kernel().store().get(key).cloned().unwrap_or_default();
        let live_after = live_bindings(self.kernel()) - context_len(&observed);
        self.owner.preflight_local_event(next, live_after)?;
        let mut events = Vec::with_capacity(1);
        let (dot, state) = self.owner.composer.compose(|dot| {
            let _ = observed.insert(dot);
            (DotMap::new(), observed)
        });
        events.push(self.owner.element(dot));
        Ok(Applied {
            change: SetChange {
                identity: self.identity(),
                state,
            },
            events,
        })
    }

    /// Atomically publishes a bounded declarative sequence of inserts and removes.
    ///
    /// Operations observe earlier operations in this batch and each intermediate
    /// state must fit the owner limits. At most `max_operations + 1` input items
    /// are consumed, refusing the extra item before editing it. Final IDs are
    /// returned only after publication. Iterator, key-comparison, clone and
    /// interior-alias effects are outside rollback. No cross-owner or distributed
    /// transaction isolation is claimed.
    pub fn apply_batch(
        &mut self,
        edits: impl IntoIterator<Item = SetEdit<K>>,
        max_operations: usize,
    ) -> Result<Applied<SetChange<K>>, Error> {
        let mut candidate = self.owner.composer.clone();
        let mut change = Dotted::new();
        let mut events = Vec::new();
        for edit in edits {
            ensure_count(
                Resource::BatchOperations,
                events.len() as u128 + 1,
                max_operations,
            )?;
            Owner::next(&candidate)?;
            let (dot, delta) = match edit {
                SetEdit::Insert(key) => candidate.compose(|dot| {
                    let mut dots = DotSet::new();
                    let _ = dots.insert(dot);
                    (DotMap::singleton(key, dots), DotSet::new())
                }),
                SetEdit::Remove(key) => {
                    let mut observed = candidate
                        .state()
                        .store()
                        .get(&key)
                        .cloned()
                        .unwrap_or_default();
                    candidate.compose(|dot| {
                        let _ = observed.insert(dot);
                        (DotMap::new(), observed)
                    })
                }
            };
            check_state(
                candidate.state(),
                live_bindings(candidate.state()),
                self.limits(),
            )?;
            change.merge_from(&delta);
            events.push(self.owner.element(dot));
        }
        self.owner.composer = candidate;
        Ok(Applied {
            change: SetChange {
                identity: self.identity(),
                state: change,
            },
            events,
        })
    }

    /// Copies scoped causal knowledge for synchronization, without claiming durability.
    #[must_use]
    pub fn claim(&self) -> SetClaim {
        SetClaim {
            identity: self.identity(),
            context: self.kernel().context().clone(),
        }
    }

    /// Computes a bounded actual kernel delta or an observable compact full-state fallback.
    ///
    /// Output limits apply to both paths. The caller warrants the peer claim;
    /// generic key bytes and comparison/clone costs are not bounded here.
    /// A [`Delta`](crate::SyncMode::Delta) is for the claimant alone, since it leaves out
    /// additions that the claim covers. A [`FullState`](crate::SyncMode::FullState) leaves
    /// nothing out and suits any replica.
    pub fn changes_since(
        &self,
        claim: &SetClaim,
        limits: SyncLimits,
    ) -> Result<SyncResponse<SetChange<K>>, Error> {
        // Retained state already fits a usize binding ceiling, so this cast is exact.
        let live = live_bindings(self.kernel()) as usize;
        let (state, mode) = self
            .owner
            .sync(claim.identity, &claim.context, live, limits)?;
        let change = SetChange::try_from_kernel(self.identity(), state, limits.output)?;
        Ok(SyncResponse { change, mode })
    }

    /// Checks scope, resources, writer frontier and comparable retained keys before merge.
    ///
    /// Failure leaves owned records and allocation unchanged. Equal dots under
    /// different retained keys refuse; ordinary concurrent additions do not.
    /// Removed historical key bindings are not retained for comparison. Caller
    /// authentication, truthful context and exclusive writers remain premises.
    pub fn receive(&mut self, change: &SetChange<K>) -> Result<ReceiveReceipt, Error> {
        check_identity(self.identity(), change.identity)?;
        let incoming = bindings(
            self.identity(),
            change.state.store(),
            change.state.context(),
            self.limits(),
        )?;
        self.owner.receive_frontier(change.state.context())?;
        let held = bindings(
            self.identity(),
            self.kernel().store(),
            self.kernel().context(),
            self.limits(),
        )?;
        for (dot, key) in incoming {
            if held.get(&dot).is_some_and(|held| *held != key) {
                return Err(Error::BindingConflict {
                    element: self.owner.element(dot),
                });
            }
        }
        let candidate = self.kernel().merge(&change.state);
        check_state(&candidate, live_bindings(&candidate), self.limits())?;
        let changed = candidate != *self.kernel();
        self.owner.composer = Composer::adopt(self.writer_station(), candidate);
        Ok(ReceiveReceipt {
            identity: self.identity(),
            changed,
        })
    }
}
