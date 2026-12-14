//! Consuming exploration of a finite source through actual recorded row prefixes.

use intuit::{
    ClosedCone, Error, Formula, Judgement, Limits, Node, Refusal, RowPrefix, Rows, Truth,
};
use intuitif::{
    Catalog, CatalogError, CatalogLimits, Probe, Search, SearchUsage, Selection, SelectionError,
    StepOutcome,
};

use super::recorded_rows_runtime::{
    Inspect, InspectionError, Observation, Owner, Receipt, Record, SLOTS, SLOTS_PER_ROW, Source,
    Transition, WORLDS, same_target,
};

/// A finite caller policy. Each enabled row offers its proposed value for `p`.
/// False proposals may exhaust the local catalog while source rows remain open.
#[derive(Clone, Copy, Debug)]
pub struct Plan {
    pub enabled: [bool; WORLDS],
    pub proposed: [bool; WORLDS],
}

impl Plan {
    pub const fn optimistic() -> Self {
        Self {
            enabled: [true; WORLDS],
            proposed: [true; WORLDS],
        }
    }
}

/// Separate allowances for actual current construction, classification and search.
#[derive(Clone, Copy, Debug)]
pub struct RoundLimits {
    pub construction: Limits,
    /// Applied independently to root classification and any positive target check.
    pub evaluation: Limits,
    /// Applied to the actual recorded closed-cone check after no positive target.
    pub closure: Limits,
    pub admission: CatalogLimits,
    pub checker: Limits,
    pub search_work: usize,
}

/// Immutable projection of every source input, actual record and selected policy.
/// No caller-set exhaustion declarations enter this projection.
#[derive(Clone, Copy, Debug)]
pub struct Snapshot {
    source: Source,
    record: Record,
    plan: Plan,
    prefixes: [RowPrefix; WORLDS],
    entries: [Option<usize>; SLOTS],
    entry_count: usize,
    values: [bool; WORLDS],
    nodes: [Node; 1],
    reachable: [bool; WORLDS],
    probes: [Probe; WORLDS],
    actions: [Inspect; WORLDS],
    profiles: [bool; WORLDS],
    offer_count: usize,
}

/// Exact root reachability of the recorded prefixes on this three-vertex carrier.
/// Three bounded relaxation passes cover every simple path; loops and duplicate
/// occurrences remain in the row projection, without becoming new vertices.
fn recorded_reachable(owner: &Owner) -> [bool; WORLDS] {
    let mut reachable = [false; WORLDS];
    reachable[0] = true;
    let mut pass = 0;
    while pass < WORLDS {
        reachable = relax(owner, reachable);
        pass += 1;
    }
    reachable
}

fn relax(owner: &Owner, mut reachable: [bool; WORLDS]) -> [bool; WORLDS] {
    let mut source = 0;
    while source < WORLDS {
        reachable = relax_row(owner, reachable, source);
        source += 1;
    }
    reachable
}

fn relax_row(owner: &Owner, mut reachable: [bool; WORLDS], source: usize) -> [bool; WORLDS] {
    let slots = owner.source().slots();
    let cursors = owner.record().cursors();
    if reachable[source] {
        let mut slot = 0;
        while slot < cursors[source] {
            let entry = slots[source * SLOTS_PER_ROW + slot];
            reachable = relax_entry(reachable, entry);
            slot += 1;
        }
    }
    reachable
}

// Moving the whole accumulator through the helper ends each conditional array
// loan before the next loop iteration in the pinned borrow translation.
fn relax_entry(mut reachable: [bool; WORLDS], entry: Option<usize>) -> [bool; WORLDS] {
    if let Some(target) = entry {
        reachable[target] = true;
    }
    reachable
}

impl Snapshot {
    fn new(owner: &Owner, plan: Plan) -> Self {
        let mut snapshot = Self {
            source: owner.source(),
            record: owner.record(),
            plan,
            prefixes: [RowPrefix {
                end: 0,
                exhausted: false,
            }; WORLDS],
            entries: [None; SLOTS],
            entry_count: 0,
            values: owner.source().values(),
            nodes: [Node::Atom(0)],
            reachable: recorded_reachable(owner),
            probes: [Probe {
                source: 0,
                offset: 0,
            }; WORLDS],
            actions: [Inspect {
                source: 0,
                next_slot: 0,
            }; WORLDS],
            profiles: [false; WORLDS],
            offer_count: 0,
        };
        let mut source = 0;
        while source < WORLDS {
            snapshot = snapshot.append_row(source);
            source += 1;
        }
        snapshot
    }

    fn append_row(mut self, source: usize) -> Self {
        let cursors = self.record.cursors();
        let exhausted = self.record.exhausted();
        let slots = self.source.slots();
        let mut slot = 0;
        while slot < cursors[source] {
            self.entries[self.entry_count] = slots[source * SLOTS_PER_ROW + slot];
            self.entry_count += 1;
            slot += 1;
        }
        self.prefixes[source] = RowPrefix {
            end: self.entry_count,
            exhausted: exhausted[source],
        };
        if self.plan.enabled[source] && self.reachable[source] && !exhausted[source] {
            let index = self.offer_count;
            self.probes[index] = Probe {
                source,
                offset: index,
            };
            self.actions[index] = Inspect {
                source,
                next_slot: cursors[source],
            };
            self.profiles[index] = self.plan.proposed[source];
            self.offer_count += 1;
        }
        self
    }

    pub const fn source(&self) -> Source {
        self.source
    }
    pub const fn record(&self) -> Record {
        self.record
    }
    pub const fn plan(&self) -> Plan {
        self.plan
    }
    pub const fn prefixes(&self) -> &[RowPrefix; WORLDS] {
        &self.prefixes
    }
    pub fn entries(&self) -> &[Option<usize>] {
        &self.entries[..self.entry_count]
    }
    pub const fn values(&self) -> &[bool; WORLDS] {
        &self.values
    }
    pub const fn reachable(&self) -> &[bool; WORLDS] {
        &self.reachable
    }
    pub fn probes(&self) -> &[Probe] {
        &self.probes[..self.offer_count]
    }
    pub fn actions(&self) -> &[Inspect] {
        &self.actions[..self.offer_count]
    }
    pub fn profiles(&self) -> &[bool] {
        &self.profiles[..self.offer_count]
    }

    /// Check the complete logical projection against the actual retained owner.
    /// The fixed-size checks include inactive tails and derived offer association.
    /// Their structural bound is independent of the later Intuit call allowances.
    fn matches(&self, owner: &Owner) -> bool {
        let expected = Self::new(owner, self.plan);
        if !self.source.agrees(expected.source)
            || !self.record.agrees(expected.record)
            || self.entry_count != expected.entry_count
            || self.offer_count != expected.offer_count
        {
            return false;
        }
        let node = self.nodes[0];
        match node {
            Node::Atom(0) => {}
            _ => return false,
        }
        self.headers_match(&expected) && self.entries_match(&expected)
    }

    fn headers_match(&self, expected: &Self) -> bool {
        let mut source = 0;
        while source < WORLDS {
            if self.prefixes[source].end != expected.prefixes[source].end
                || self.prefixes[source].exhausted != expected.prefixes[source].exhausted
                || self.values[source] != expected.values[source]
                || self.reachable[source] != expected.reachable[source]
                || self.probes[source].source != expected.probes[source].source
                || self.probes[source].offset != expected.probes[source].offset
                || self.actions[source].source != expected.actions[source].source
                || self.actions[source].next_slot != expected.actions[source].next_slot
                || self.profiles[source] != expected.profiles[source]
            {
                return false;
            }
            source += 1;
        }
        true
    }

    fn entries_match(&self, expected: &Self) -> bool {
        let mut slot = 0;
        while slot < SLOTS {
            if !same_target(self.entries[slot], expected.entries[slot]) {
                return false;
            }
            slot += 1;
        }
        true
    }
}

/// Reached-phase allowances, including every invoked refused call.
/// Reports are observational; a caller charges each cumulative search once.
#[derive(Clone, Copy, Debug)]
pub struct PreparationUsage {
    construction_calls: usize,
    construction_work: usize,
    evaluation_calls: usize,
    evaluation_work: usize,
    closure_work: Option<usize>,
    admission_work: Option<usize>,
}

impl PreparationUsage {
    pub const fn construction_calls(self) -> usize {
        self.construction_calls
    }
    pub const fn construction_work(self) -> usize {
        self.construction_work
    }
    pub const fn evaluation_calls(self) -> usize {
        self.evaluation_calls
    }
    pub const fn evaluation_work(self) -> usize {
        self.evaluation_work
    }
    pub const fn closure_work(self) -> Option<usize> {
        self.closure_work
    }
    pub const fn admission_work(self) -> Option<usize> {
        self.admission_work
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreparationError {
    StaleSnapshot,
    Rows(Error),
    Reachability(Refusal),
    Valuation(Error),
    Formula(Error),
    Query(Error),
    Evaluation(Refusal),
    Closure(Error),
    Admission(CatalogError),
    /// An admitted projection disagreed with its recorded reachability or truth.
    Projection,
}

// Return an index rather than borrowed evidence from this bounded loop. The
// consuming phase constructs its target judgement after the loop has completed.
fn positive_target(
    snapshot: &Snapshot,
    access: &[bool],
) -> Result<Option<usize>, PreparationError> {
    let mut first = None;
    let mut target = 0;
    while target < WORLDS {
        if access[target] != snapshot.reachable[target] {
            return Err(PreparationError::Projection);
        }
        if first.is_none() && access[target] && snapshot.values[target] {
            first = Some(target);
        }
        target += 1;
    }
    Ok(first)
}

/// The live source-inspection owner between consuming phases.
#[derive(Debug)]
pub struct Continuation {
    owner: Owner,
}

impl Continuation {
    pub const fn new(owner: Owner) -> Self {
        Self { owner }
    }
    pub const fn source(&self) -> Source {
        self.owner.source()
    }
    pub const fn record(&self) -> Record {
        self.owner.record()
    }
    pub fn remaining_inspections(&self) -> usize {
        self.owner.remaining_inspections()
    }
    pub fn snapshot(&self, plan: Plan) -> Snapshot {
        Snapshot::new(&self.owner, plan)
    }
    pub fn into_owner(self) -> Owner {
        self.owner
    }

    /// Construct current evidence before offering one exact next-slot inspection.
    /// Every failure returns this owner and leaves all actual buffer effects visible.
    /// No evidence borrows evaluation scratch. Caller snapshot and closure storage
    /// remain immutable for the returned phase's lifetime.
    pub fn prepare<'m>(
        self,
        snapshot: &'m Snapshot,
        closure: &'m mut [bool],
        scratch: &mut [bool],
        limits: RoundLimits,
    ) -> PrepareOutcome<'m> {
        let mut usage = PreparationUsage {
            construction_calls: 0,
            construction_work: limits.construction.work,
            evaluation_calls: 0,
            evaluation_work: limits.evaluation.work,
            closure_work: None,
            admission_work: None,
        };
        if !snapshot.matches(&self.owner) {
            return PrepareOutcome::Failed {
                continuation: self,
                error: PreparationError::StaleSnapshot,
                usage,
            };
        }
        usage.construction_calls = 1;
        let rows = match Rows::new(&snapshot.prefixes, snapshot.entries(), limits.construction) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Rows(error),
                    usage,
                };
            }
        };
        usage.construction_calls = 2;
        let reachability = match rows.reachability(closure, limits.construction) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Reachability(error),
                    usage,
                };
            }
        };
        usage.construction_calls = 3;
        let presentation =
            match reachability.with_valuation(1, &snapshot.values, limits.construction) {
                Ok(value) => value,
                Err(error) => {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error: PreparationError::Valuation(error),
                        usage,
                    };
                }
            };
        usage.construction_calls = 4;
        let formula = match Formula::new(1, &snapshot.nodes, limits.construction) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Formula(error),
                    usage,
                };
            }
        };
        let subject = match presentation.frontier_query(formula, 0) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Query(error),
                    usage,
                };
            }
        };
        // Root zero selects the first row of the canonical matrix. The
        // admitted fixed carrier guarantees all three coordinates exist.
        let target =
            match positive_target(snapshot, subject.query().model().frame().accessibility()) {
                Ok(value) => value,
                Err(error) => {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error,
                        usage,
                    };
                }
            };
        if let Some(target) = target {
            let query = match subject.query().model().query(formula, target) {
                Ok(value) => value,
                Err(error) => {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error: PreparationError::Query(error),
                        usage,
                    };
                }
            };
            usage.evaluation_calls = 1;
            let target_judgement = match query.evaluate(scratch, limits.evaluation) {
                Ok(value) => value,
                Err(error) => {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error: PreparationError::Evaluation(error),
                        usage,
                    };
                }
            };
            if !target_judgement.is_forced() {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Projection,
                    usage,
                };
            }
            return PrepareOutcome::Reached(Reached {
                retained: self,
                snapshot,
                target_judgement,
                usage,
            });
        }
        usage.evaluation_calls = 1;
        let root_judgement = match subject.query().evaluate(scratch, limits.evaluation) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Evaluation(error),
                    usage,
                };
            }
        };
        usage.closure_work = Some(limits.closure.work);
        // Match the checker return directly: copying an intermediate borrowed
        // Option duplicates loan projectors in the pinned translator.
        match subject
            .observation()
            .reachability()
            .closed_cone(0, limits.closure)
        {
            Ok(Some(cone)) => {
                if !matches!(root_judgement.truth(), Truth::NegationForced) {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error: PreparationError::Projection,
                        usage,
                    };
                }
                return PrepareOutcome::CompleteAbsent(CompleteAbsent {
                    retained: self,
                    snapshot,
                    judgement: root_judgement,
                    cone,
                    usage,
                });
            }
            Ok(None) => {}
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Closure(error),
                    usage,
                };
            }
        }
        if snapshot.offer_count == 0 {
            return PrepareOutcome::NoOffers {
                continuation: self,
                snapshot,
                judgement: root_judgement,
                usage,
            };
        }
        usage.admission_work = Some(limits.admission.work);
        let catalog = match Catalog::new(
            subject,
            snapshot.probes(),
            snapshot.profiles(),
            limits.admission,
        ) {
            Ok(value) => value,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Admission(error),
                    usage,
                };
            }
        };
        PrepareOutcome::Ready(Prepared {
            retained: self,
            snapshot,
            judgement: root_judgement,
            usage,
            search: catalog.search(limits.checker, limits.search_work),
        })
    }
}

#[derive(Debug)]
pub enum PrepareOutcome<'m> {
    Ready(Prepared<'m>),
    Reached(Reached<'m>),
    CompleteAbsent(CompleteAbsent<'m>),
    /// Policy has no offers, while the actual root cone is still open.
    NoOffers {
        continuation: Continuation,
        snapshot: &'m Snapshot,
        judgement: Judgement<'m, 'm>,
        usage: PreparationUsage,
    },
    Failed {
        continuation: Continuation,
        error: PreparationError,
        usage: PreparationUsage,
    },
}

/// Current forcing at an actually recorded root-reachable vertex.
/// Its target-root judgement does not assert forcing at the original root.
#[derive(Debug)]
pub struct Reached<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    target_judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
}

impl<'m> Reached<'m> {
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    pub const fn root(&self) -> usize {
        0
    }
    pub const fn target_judgement(&self) -> Judgement<'m, 'm> {
        self.target_judgement
    }
    pub const fn usage(&self) -> PreparationUsage {
        self.usage
    }
    pub fn into_continuation(self) -> (Continuation, PreparationUsage) {
        (self.retained, self.usage)
    }
}

/// Current finite negation with actual End coverage of every reachable source.
/// This is complete only relative to this owner's admitted finite enumeration.
#[derive(Debug)]
pub struct CompleteAbsent<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    cone: ClosedCone<'m, 'm>,
    usage: PreparationUsage,
}

impl<'m> CompleteAbsent<'m> {
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    pub const fn judgement(&self) -> Judgement<'m, 'm> {
        self.judgement
    }
    pub const fn cone(&self) -> ClosedCone<'m, 'm> {
        self.cone
    }
    pub const fn usage(&self) -> PreparationUsage {
        self.usage
    }
    pub fn into_continuation(self) -> (Continuation, PreparationUsage) {
        (self.retained, self.usage)
    }
}

#[derive(Debug)]
pub struct Prepared<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    search: Search<'m, 'm, 'm, 'm, 'm>,
}

impl<'m> Prepared<'m> {
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    pub const fn judgement(&self) -> Judgement<'m, 'm> {
        self.judgement
    }
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }
    pub const fn search_usage(&self) -> SearchUsage {
        self.search.usage()
    }
    pub fn into_continuation(self) -> (Continuation, PreparationUsage, SearchUsage) {
        (self.retained, self.usage, self.search.usage())
    }
    pub fn step(self, scratch: &mut [bool]) -> ProbeOutcome<'m> {
        let Self {
            retained,
            snapshot,
            judgement,
            usage,
            search,
        } = self;
        match search.step(scratch) {
            Ok(StepOutcome::Continue(search)) => ProbeOutcome::Continue(Self {
                retained,
                snapshot,
                judgement,
                usage,
                search,
            }),
            Ok(StepOutcome::Selected(selection)) => {
                let action = snapshot.actions[selection.index()];
                ProbeOutcome::Selected(Pending {
                    retained,
                    snapshot,
                    judgement,
                    usage,
                    selection,
                    action,
                })
            }
            Ok(StepOutcome::NoMatch(search_usage)) => ProbeOutcome::NoMatch {
                continuation: retained,
                snapshot,
                judgement,
                preparation: usage,
                usage: search_usage,
            },
            Err(error) => ProbeOutcome::Failed {
                continuation: retained,
                snapshot,
                judgement,
                preparation: usage,
                error,
            },
        }
    }
}

#[derive(Debug)]
pub enum ProbeOutcome<'m> {
    Continue(Prepared<'m>),
    Selected(Pending<'m>),
    NoMatch {
        continuation: Continuation,
        snapshot: &'m Snapshot,
        judgement: Judgement<'m, 'm>,
        preparation: PreparationUsage,
        usage: SearchUsage,
    },
    Failed {
        continuation: Continuation,
        snapshot: &'m Snapshot,
        judgement: Judgement<'m, 'm>,
        preparation: PreparationUsage,
        error: SelectionError,
    },
}

/// One selected proposal, its exact inspection action and the sole live owner.
#[derive(Debug)]
pub struct Pending<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    selection: Selection<'m, 'm, 'm, 'm, 'm>,
    action: Inspect,
}

impl<'m> Pending<'m> {
    pub const fn action(&self) -> Inspect {
        self.action
    }
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    pub const fn judgement(&self) -> Judgement<'m, 'm> {
        self.judgement
    }
    pub const fn selection(&self) -> Selection<'m, 'm, 'm, 'm, 'm> {
        self.selection
    }
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }
    pub fn into_continuation(
        self,
    ) -> (
        Continuation,
        PreparationUsage,
        Selection<'m, 'm, 'm, 'm, 'm>,
    ) {
        (self.retained, self.usage, self.selection)
    }
    /// Read the actual next slot. A failed preflight restores this exact phase;
    /// success leaves the proposal historical and returns the real new record.
    pub fn observe(self, output: &mut [Observation], work: usize) -> ObservationOutcome<'m> {
        let Self {
            retained,
            snapshot,
            judgement,
            usage,
            selection,
            action,
        } = self;
        match retained.owner.inspect(action, output, work) {
            Transition::Failed { owner, error } => ObservationOutcome::Failed {
                pending: Self {
                    retained: Continuation::new(owner),
                    snapshot,
                    judgement,
                    usage,
                    selection,
                    action,
                },
                error,
            },
            Transition::Observed { owner, receipt } => ObservationOutcome::Observed {
                continuation: Continuation::new(owner),
                receipt,
                history: History {
                    snapshot,
                    judgement,
                    usage,
                    selection,
                    receipt,
                },
            },
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct History<'m> {
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    selection: Selection<'m, 'm, 'm, 'm, 'm>,
    receipt: Receipt,
}

impl<'m> History<'m> {
    /// Transport this historical classification to a fixed target presentation.
    /// The owner, receipt and selected observation remain historical; this call
    /// neither prepares the returned owner nor checks its current snapshot.
    pub fn check_transport<'t, 'p>(
        self,
        target: intuit::Model<'t>,
        world: usize,
        mapping: &'p [usize],
        limits: Limits,
    ) -> Result<intuit::TransportedClassification<'m, 'm, 't, 'p>, intuit::TransportError> {
        self.judgement
            .check_transport(target, world, mapping, limits)
    }

    pub const fn snapshot(self) -> &'m Snapshot {
        self.snapshot
    }
    pub const fn judgement(self) -> Judgement<'m, 'm> {
        self.judgement
    }
    pub const fn preparation_usage(self) -> PreparationUsage {
        self.usage
    }
    pub const fn selection(self) -> Selection<'m, 'm, 'm, 'm, 'm> {
        self.selection
    }
    pub const fn receipt(self) -> Receipt {
        self.receipt
    }
}

#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "The actual owner and exact historical evidence remain inline without allocation."
)]
pub enum ObservationOutcome<'m> {
    Observed {
        continuation: Continuation,
        receipt: Receipt,
        history: History<'m>,
    },
    Failed {
        pending: Pending<'m>,
        error: InspectionError,
    },
}
