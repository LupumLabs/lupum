//! A concrete consuming continuation over the owner's actual observations.
//!
//! Ordinary preparation evaluates an immutable snapshot of the retained owner.
//! An opt-in settled route transports actual false initial-Primary evidence into
//! a newly constructed current query. The policy offers unobserved coordinates.
//! It does not restrict the underlying owner's separate observation interface.

use intuit::{Error, Formula, Judgement, Limits, Node, Query, Refusal, RowPrefix, Rows, Truth};
use intuitif::{
    Catalog, CatalogError, CatalogLimits, Probe, Search, SearchUsage, Selection, SelectionError,
    StepOutcome,
};

use super::runtime::{Observation, Owner, Receipt, RuntimeRefusal, State, Transition};

const PREFIXES: [RowPrefix; 1] = [RowPrefix {
    end: 0,
    exhausted: false,
}];
const NODES: [Node; 3] = [Node::Atom(0), Node::Atom(1), Node::Or(0, 1)];
const PROBES: [Probe; 2] = [
    Probe {
        source: 0,
        offset: 0,
    },
    Probe {
        source: 0,
        offset: 2,
    },
];
const PROFILES: [bool; 4] = [true, false, false, true];

/// Independent allowances for the calls made during one preparation and search.
#[derive(Clone, Copy, Debug)]
pub struct RoundLimits {
    /// Limits supplied independently to rows, reachability, valuation, and formula.
    pub construction: Limits,
    /// Allowance for evaluating the actual snapshot before offering observations.
    pub evaluation: Limits,
    /// Allowance for admitting the complete remaining catalog.
    pub admission: CatalogLimits,
    /// Fixed allowance for each later candidate check.
    pub checker: Limits,
    /// Total conservative allowance for this fresh catalog search.
    pub search_work: usize,
}

/// An immutable recorded-state snapshot, with no owner or execution authority.
#[derive(Clone, Copy, Debug)]
pub struct Snapshot {
    state: State,
    values: [bool; 2],
    prefixes: [RowPrefix; 1],
    entries: [Option<usize>; 0],
    nodes: [Node; 3],
    probes: [Probe; 2],
    profiles: [bool; 4],
}

impl Snapshot {
    /// The complete observation record, preserving unknown versus observed false.
    pub const fn state(&self) -> State {
        self.state
    }

    /// Positional truth values for the fixed Primary-or-Replica formula.
    pub const fn values(&self) -> &[bool; 2] {
        &self.values
    }

    fn matches(&self, state: State) -> bool {
        same_record(self.state.primary, state.primary)
            && same_record(self.state.replica, state.replica)
    }
}

fn same_record(left: Option<bool>, right: Option<bool>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

/// Per-preparation reservations, including the allowances of refused calls.
///
/// Construction has up to four independently bounded calls. The work field is
/// the allowance of each call, not a multiplied total. Optional fields record
/// whether evaluation or admission was actually invoked. Callers accumulate
/// these reports and each search's separate usage across explicit retries.
#[derive(Clone, Copy, Debug)]
pub struct PreparationUsage {
    construction_calls: usize,
    construction_work: usize,
    evaluation_work: Option<usize>,
    admission_work: Option<usize>,
}

impl PreparationUsage {
    /// Number of budgeted construction calls actually invoked.
    pub const fn construction_calls(self) -> usize {
        self.construction_calls
    }
    /// Full work allowance reserved for each invoked construction call.
    pub const fn construction_work(self) -> usize {
        self.construction_work
    }
    /// Full evaluator allowance, including a refused evaluation.
    pub const fn evaluation_work(self) -> Option<usize> {
        self.evaluation_work
    }
    /// Full admission allowance, including a refused admission.
    pub const fn admission_work(self) -> Option<usize> {
        self.admission_work
    }
}

/// A preparation failure retaining its exact phase and underlying cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreparationError {
    /// The supplied full record differs from the actual owner's record.
    StaleSnapshot,
    /// Row admission failed.
    Rows(Error),
    /// Constructing recorded reachability failed.
    Reachability(Refusal),
    /// Admitting the actual valuation failed.
    Valuation(Error),
    /// Admitting the fixed formula failed.
    Formula(Error),
    /// Binding the actual query failed.
    Query(Error),
    /// Evaluating the actual finite snapshot was refused.
    Evaluation(Refusal),
    /// Admitting the remaining offered catalog failed.
    Admission(CatalogError),
}

/// The actual owner retained between bounded phases; cannot be copied or cloned.
#[derive(Debug)]
pub struct Continuation {
    owner: Owner,
}

impl Continuation {
    /// Retain the concrete owner; any already recorded coordinates stay recorded.
    pub const fn new(owner: Owner) -> Self {
        Self { owner }
    }
    /// The actual retained observation record.
    pub const fn state(&self) -> State {
        self.owner.state()
    }
    /// Copy immutable presentation data without copying owner authority.
    pub const fn snapshot(&self) -> Snapshot {
        let state = self.owner.state();
        Snapshot {
            state,
            values: state.valuation(),
            prefixes: PREFIXES,
            entries: [],
            nodes: NODES,
            probes: PROBES,
            profiles: PROFILES,
        }
    }
    /// Return the actual owner for a caller-selected stop or separate operation.
    pub fn into_owner(self) -> Owner {
        self.owner
    }

    /// Bind and evaluate the actual record, then admit its remaining offers.
    ///
    /// Full record agreement establishes presentation agreement, not physical
    /// owner identity. The snapshot and constructed closure remain immutable
    /// through returned evidence. Scratch may retain partial writes on refusal.
    /// Each failure returns this exact continuation and its phase reservations.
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
            evaluation_work: None,
            admission_work: None,
        };
        let state = self.owner.state();
        if !snapshot.matches(state) {
            return PrepareOutcome::Failed {
                continuation: self,
                error: PreparationError::StaleSnapshot,
                usage,
            };
        }
        usage.construction_calls = 1;
        let rows = match Rows::new(&snapshot.prefixes, &snapshot.entries, limits.construction) {
            Ok(rows) => rows,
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
            Ok(reachability) => reachability,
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
            match reachability.with_valuation(2, &snapshot.values, limits.construction) {
                Ok(presentation) => presentation,
                Err(error) => {
                    return PrepareOutcome::Failed {
                        continuation: self,
                        error: PreparationError::Valuation(error),
                        usage,
                    };
                }
            };
        usage.construction_calls = 4;
        let formula = match Formula::new(2, &snapshot.nodes, limits.construction) {
            Ok(formula) => formula,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Formula(error),
                    usage,
                };
            }
        };
        let subject = match presentation.frontier_query(formula, 0) {
            Ok(subject) => subject,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Query(error),
                    usage,
                };
            }
        };
        usage.evaluation_work = Some(limits.evaluation.work);
        let judgement = match subject.query().evaluate(scratch, limits.evaluation) {
            Ok(judgement) => judgement,
            Err(error) => {
                return PrepareOutcome::Failed {
                    continuation: self,
                    error: PreparationError::Evaluation(error),
                    usage,
                };
            }
        };
        if judgement.is_forced() {
            return PrepareOutcome::Forced {
                continuation: self,
                judgement,
                usage,
            };
        }
        let (probes, first) = match (state.primary, state.replica) {
            (None, None) => (&snapshot.probes[0..2], Observation::Primary),
            (None, Some(_)) => (&snapshot.probes[0..1], Observation::Primary),
            (Some(_), None) => (&snapshot.probes[1..2], Observation::Replica),
            (Some(_), Some(_)) => {
                return PrepareOutcome::NoOffers {
                    continuation: self,
                    judgement,
                    usage,
                };
            }
        };
        usage.admission_work = Some(limits.admission.work);
        let catalog = match Catalog::new(subject, probes, &snapshot.profiles, limits.admission) {
            Ok(catalog) => catalog,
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
            judgement,
            usage,
            first,
            search: catalog.search(limits.checker, limits.search_work),
        })
    }
}

/// Result of bounded actual-state preparation, returning the concrete owner.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Exact borrowed evidence and owner remain inline."
)]
pub enum PrepareOutcome<'m> {
    /// A fresh search against the actual retained record.
    Ready(Prepared<'m>),
    /// The goal is forced at this exact actual snapshot.
    Forced {
        continuation: Continuation,
        judgement: Judgement<'m, 'm>,
        usage: PreparationUsage,
    },
    /// Both coordinates were observed; the open-world goal remains unresolved.
    /// The exact finite-model judgement is retained, and no row is sealed.
    NoOffers {
        continuation: Continuation,
        judgement: Judgement<'m, 'm>,
        usage: PreparationUsage,
    },
    /// Preparation stopped with the owner, actual buffers, and phase usage.
    Failed {
        continuation: Continuation,
        error: PreparationError,
        usage: PreparationUsage,
    },
}

/// A fresh consuming search with the actual owner and snapshot evidence.
#[derive(Debug)]
pub struct Prepared<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    first: Observation,
    search: Search<'m, 'm, 'm, 'm, 'm>,
}

impl<'m> Prepared<'m> {
    /// The actual record frozen for this phase.
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    /// Exact actual finite-model evaluation preceding this search.
    pub const fn judgement(&self) -> Judgement<'m, 'm> {
        self.judgement
    }
    /// All preparation phase reservations.
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }
    /// Cumulative search reservations before the next attempt.
    pub const fn search_usage(&self) -> SearchUsage {
        self.search.usage()
    }

    /// Stop this search and recover its actual owner and all paid reservations.
    ///
    /// This supplies no no-match conclusion. A later preparation is a new run;
    /// the caller retains these reports in its cumulative retry ledger.
    pub fn into_continuation(self) -> (Continuation, PreparationUsage, SearchUsage) {
        let Self {
            retained,
            usage,
            search,
            ..
        } = self;
        (retained, usage, search.usage())
    }

    /// Consume this phase and invoke at most one actual catalog checker.
    pub fn step(self, scratch: &mut [bool]) -> ProbeOutcome<'m> {
        let Self {
            retained,
            snapshot,
            judgement,
            usage,
            first,
            search,
        } = self;
        match search.step(scratch) {
            Ok(StepOutcome::Continue(search)) => ProbeOutcome::Continue(Self {
                retained,
                snapshot,
                judgement,
                usage,
                first,
                search,
            }),
            Ok(StepOutcome::Selected(selection)) => {
                let action = match first {
                    Observation::Primary => {
                        if selection.index() == 0 {
                            Observation::Primary
                        } else {
                            Observation::Replica
                        }
                    }
                    Observation::Replica => Observation::Replica,
                };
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
                judgement,
                preparation: usage,
                usage: search_usage,
            },
            Err(error) => ProbeOutcome::Failed {
                continuation: retained,
                judgement,
                preparation: usage,
                error,
            },
        }
    }
}

/// One actual search result, distinct from runtime execution or receipts.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Exact borrowed evidence and owner remain inline."
)]
pub enum ProbeOutcome<'m> {
    /// A checker returned no witness; another admitted entry remains.
    Continue(Prepared<'m>),
    /// A proposal and its actual owner, ready for a bounded runtime observation.
    Selected(Pending<'m>),
    /// No offered profile supplied a witness.
    NoMatch {
        continuation: Continuation,
        judgement: Judgement<'m, 'm>,
        preparation: PreparationUsage,
        usage: SearchUsage,
    },
    /// A search failure, preserving the exact indexed error and reservations.
    Failed {
        continuation: Continuation,
        judgement: Judgement<'m, 'm>,
        preparation: PreparationUsage,
        error: SelectionError,
    },
}

/// Selected proposal and actual owner; capacity refusal returns this same phase.
#[derive(Debug)]
pub struct Pending<'m> {
    retained: Continuation,
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    selection: Selection<'m, 'm, 'm, 'm, 'm>,
    action: Observation,
}

impl<'m> Pending<'m> {
    /// Keep the successful actual observation and its exclusive owner together.
    /// Only this consuming operation can construct a settled package.
    pub fn observe_settled(self, output: &mut [bool]) -> SettlementOutcome<'m> {
        match self.observe(output) {
            ObservationOutcome::Observed {
                continuation: retained,
                receipt,
                history,
            } => SettlementOutcome::Observed(Settled {
                retained,
                receipt,
                history,
            }),
            ObservationOutcome::Refused { pending, reason } => {
                SettlementOutcome::Refused { pending, reason }
            }
        }
    }

    /// The concrete eligible action associated with the actual selected entry.
    pub const fn action(&self) -> Observation {
        self.action
    }
    /// The proposal's exact snapshot; this is not a runtime receipt.
    pub const fn snapshot(&self) -> &'m Snapshot {
        self.snapshot
    }
    /// The unchanged selected proposal and original subject-bound witness.
    pub const fn selection(&self) -> Selection<'m, 'm, 'm, 'm, 'm> {
        self.selection
    }
    /// Actual finite-model evidence preceding the proposed observation.
    pub const fn judgement(&self) -> Judgement<'m, 'm> {
        self.judgement
    }
    /// Preparation reservations retained across runtime capacity retries.
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }

    /// Abandon this proposal and recover its actual owner and paid evidence.
    ///
    /// The selection remains historical under its original subject. Recovery
    /// supplies no observation receipt, no-match conclusion, or refunded work.
    pub fn into_continuation(
        self,
    ) -> (
        Continuation,
        PreparationUsage,
        Selection<'m, 'm, 'm, 'm, 'm>,
    ) {
        let Self {
            retained,
            usage,
            selection,
            ..
        } = self;
        (retained, usage, selection)
    }

    /// Consume the actual owner and observe the selected concrete action.
    ///
    /// Success returns a continuation over the returned owner. Old query-bound
    /// evidence remains historical. Capacity refusal restores this same phase
    /// before writes, so retry consumes the returned owner and selected action.
    pub fn observe(self, output: &mut [bool]) -> ObservationOutcome<'m> {
        let Self {
            retained,
            snapshot,
            judgement,
            usage,
            selection,
            action,
        } = self;
        match retained.owner.observe(action, output) {
            Transition::Refused { owner, reason } => ObservationOutcome::Refused {
                pending: Self {
                    retained: Continuation::new(owner),
                    snapshot,
                    judgement,
                    usage,
                    selection,
                    action,
                },
                reason,
            },
            Transition::Observed { owner, receipt } => {
                let after = owner.state();
                ObservationOutcome::Observed {
                    continuation: Continuation::new(owner),
                    receipt,
                    history: History {
                        snapshot,
                        judgement,
                        usage,
                        selection,
                        action,
                        after,
                    },
                }
            }
        }
    }
}

/// Historical proposal/evaluation paired with an actual observation endpoint.
/// No preparation accepts this detached copy as live owner authority.
#[derive(Clone, Copy, Debug)]
pub struct History<'m> {
    snapshot: &'m Snapshot,
    judgement: Judgement<'m, 'm>,
    usage: PreparationUsage,
    selection: Selection<'m, 'm, 'm, 'm, 'm>,
    action: Observation,
    after: State,
}

impl<'m> History<'m> {
    /// Original immutable observation record.
    pub const fn snapshot(self) -> &'m Snapshot {
        self.snapshot
    }
    /// Exact evaluation at the original record.
    pub const fn judgement(self) -> Judgement<'m, 'm> {
        self.judgement
    }
    /// Preparation reservations for this observation's proposal.
    pub const fn preparation_usage(self) -> PreparationUsage {
        self.usage
    }
    /// Exact historical selection, including all search reservations.
    pub const fn selection(self) -> Selection<'m, 'm, 'm, 'm, 'm> {
        self.selection
    }
    /// The action actually observed.
    pub const fn action(self) -> Observation {
        self.action
    }
    /// Record from the actual returned owner.
    pub const fn returned_state(self) -> State {
        self.after
    }
}

/// Both runtime outcomes return the actual live owner through a consuming phase.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Exact borrowed evidence and owner remain inline."
)]
pub enum ObservationOutcome<'m> {
    /// An actual observation; preparing again binds its returned state afresh.
    Observed {
        continuation: Continuation,
        receipt: Receipt,
        history: History<'m>,
    },
    /// Capacity refusal before writes, retaining the same owner and proposal.
    Refused {
        pending: Pending<'m>,
        reason: RuntimeRefusal,
    },
}

/// Actual observation, origin evidence, and sole live owner; never caller assembled.
#[derive(Debug)]
pub struct Settled<'old> {
    retained: Continuation,
    receipt: Receipt,
    history: History<'old>,
}

/// Both actual runtime outcomes retain the concrete owner and output writeback.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Borrowed origin evidence remains inline."
)]
pub enum SettlementOutcome<'old> {
    Observed(Settled<'old>),
    Refused {
        pending: Pending<'old>,
        reason: RuntimeRefusal,
    },
}

/// Bounded rule checks, separate from invoked constructor and checker allowances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransportUsage {
    allowance: usize,
    checks: usize,
}

impl TransportUsage {
    pub const fn allowance(self) -> usize {
        self.allowance
    }
    pub const fn checks(self) -> usize {
        self.checks
    }

    fn spend(&mut self) -> bool {
        if self.checks >= self.allowance {
            false
        } else {
            self.checks += 1;
            true
        }
    }
}

/// Reuse refuses explicitly; no refusal silently invokes a fresh evaluator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApplicabilityError {
    Transport,
    NotLicensed,
    ChangedQuery,
    Preparation(PreparationError),
}

#[allow(
    clippy::match_like_matches_macro,
    reason = "Concrete owned projections keep the pinned extraction formulation uniform."
)]
fn initial_record(state: State) -> bool {
    match (state.primary, state.replica) {
        (None, None) => true,
        _ => false,
    }
}

fn false_primary_record(state: State) -> bool {
    match (state.primary, state.replica) {
        (Some(value), None) => !value,
        _ => false,
    }
}

fn primary_action(action: Observation) -> bool {
    match action {
        Observation::Primary => true,
        Observation::Replica => false,
    }
}

fn canonical_node(node: Node, position: usize) -> bool {
    match node {
        Node::Atom(atom) => position < 2 && atom == position,
        Node::Or(left, right) => position == 2 && left == 0 && right == 1,
        _ => false,
    }
}

// The fixed rule separates bounded groups so pinned lowering keeps each term shallow.
fn query_metadata_matches(origin: Query<'_, '_>, current: Query<'_, '_>) -> bool {
    origin.world() == current.world()
        && origin.required_cells() == current.required_cells()
        && origin.model().frame().worlds() == 1
        && current.model().frame().worlds() == 1
        && origin.model().atoms() == 2
        && current.model().atoms() == 2
        && origin.formula().atoms() == 2
        && current.formula().atoms() == 2
}

fn query_access_matches(origin: Query<'_, '_>, current: Query<'_, '_>) -> bool {
    let old_access = origin.model().frame().accessibility();
    let new_access = current.model().frame().accessibility();
    old_access.len() == 1 && new_access.len() == 1 && old_access[0] == new_access[0]
}

fn query_values_match(origin: Query<'_, '_>, current: Query<'_, '_>) -> bool {
    let old_values = origin.model().valuation();
    let new_values = current.model().valuation();
    old_values.len() == 2
        && new_values.len() == 2
        && old_values[0] == new_values[0]
        && old_values[1] == new_values[1]
}

fn query_program_matches(origin: Query<'_, '_>, current: Query<'_, '_>) -> bool {
    let old_nodes = origin.formula().nodes();
    let new_nodes = current.formula().nodes();
    old_nodes.len() == 3
        && new_nodes.len() == 3
        && canonical_node(old_nodes[0], 0)
        && canonical_node(new_nodes[0], 0)
        && canonical_node(old_nodes[1], 1)
        && canonical_node(new_nodes[1], 1)
        && canonical_node(old_nodes[2], 2)
        && canonical_node(new_nodes[2], 2)
}

fn snapshot_rows_match(origin: &Snapshot, current: &Snapshot) -> bool {
    origin.prefixes[0].end == current.prefixes[0].end
        && origin.prefixes[0].exhausted == current.prefixes[0].exhausted
}

impl<'old> Settled<'old> {
    pub const fn state(&self) -> State {
        self.retained.state()
    }
    pub const fn snapshot(&self) -> Snapshot {
        self.retained.snapshot()
    }
    pub const fn history(&self) -> History<'old> {
        self.history
    }
    pub const fn receipt(&self) -> Receipt {
        self.receipt
    }

    /// Recover the actual endpoint and historical paid reports for a fresh route.
    /// Unsupported observations use ordinary `Continuation::prepare` after this.
    pub fn into_continuation(self) -> (Continuation, History<'old>, Receipt) {
        (self.retained, self.history, self.receipt)
    }

    /// Reconstruct the current subject after actual false initial Primary.
    ///
    /// No evaluator or evaluator scratch is used. Origin and current snapshot /
    /// closure storage stay separately immutable for their respective lifetimes.
    /// Four construction allowances, query binding, current admission and later
    /// checking retain the ordinary preparation meanings. Seven bounded rule
    /// checks require their separate transport allowance, including refused calls.
    pub fn prepare_applicable<'current>(
        self,
        snapshot: &'current Snapshot,
        closure: &'current mut [bool],
        limits: RoundLimits,
        transport_allowance: usize,
    ) -> ApplicablePrepareOutcome<'old, 'current> {
        let mut usage = PreparationUsage {
            construction_calls: 0,
            construction_work: limits.construction.work,
            evaluation_work: None,
            admission_work: None,
        };
        let mut transport = TransportUsage {
            allowance: transport_allowance,
            checks: 0,
        };
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        let before = self.history.snapshot.state;
        let after = self.retained.state();
        if !initial_record(before)
            || !primary_action(self.history.action)
            || !false_primary_record(after)
            || !self.receipt.validate(after)
            || self.history.judgement.is_forced()
        {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::NotLicensed,
                usage,
                transport,
            };
        }
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !snapshot.matches(after) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Preparation(PreparationError::StaleSnapshot),
                usage,
                transport,
            };
        }
        usage.construction_calls = 1;
        let rows = match Rows::new(&snapshot.prefixes, &snapshot.entries, limits.construction) {
            Ok(rows) => rows,
            Err(error) => {
                return ApplicablePrepareOutcome::Failed {
                    settled: self,
                    error: ApplicabilityError::Preparation(PreparationError::Rows(error)),
                    usage,
                    transport,
                };
            }
        };
        usage.construction_calls = 2;
        let reachability = match rows.reachability(closure, limits.construction) {
            Ok(value) => value,
            Err(error) => {
                return ApplicablePrepareOutcome::Failed {
                    settled: self,
                    error: ApplicabilityError::Preparation(PreparationError::Reachability(error)),
                    usage,
                    transport,
                };
            }
        };
        usage.construction_calls = 3;
        let presentation =
            match reachability.with_valuation(2, &snapshot.values, limits.construction) {
                Ok(value) => value,
                Err(error) => {
                    return ApplicablePrepareOutcome::Failed {
                        settled: self,
                        error: ApplicabilityError::Preparation(PreparationError::Valuation(error)),
                        usage,
                        transport,
                    };
                }
            };
        usage.construction_calls = 4;
        let formula = match Formula::new(2, &snapshot.nodes, limits.construction) {
            Ok(value) => value,
            Err(error) => {
                return ApplicablePrepareOutcome::Failed {
                    settled: self,
                    error: ApplicabilityError::Preparation(PreparationError::Formula(error)),
                    usage,
                    transport,
                };
            }
        };
        let subject = match presentation.frontier_query(formula, 0) {
            Ok(value) => value,
            Err(error) => {
                return ApplicablePrepareOutcome::Failed {
                    settled: self,
                    error: ApplicabilityError::Preparation(PreparationError::Query(error)),
                    usage,
                    transport,
                };
            }
        };
        let origin = self.history.judgement.query();
        let current = subject.query();
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !query_metadata_matches(origin, current) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::ChangedQuery,
                usage,
                transport,
            };
        }
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !query_access_matches(origin, current) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::ChangedQuery,
                usage,
                transport,
            };
        }
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !query_values_match(origin, current) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::ChangedQuery,
                usage,
                transport,
            };
        }
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !query_program_matches(origin, current) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::ChangedQuery,
                usage,
                transport,
            };
        }
        if !transport.spend() {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::Transport,
                usage,
                transport,
            };
        }
        if !snapshot_rows_match(self.history.snapshot, snapshot) {
            return ApplicablePrepareOutcome::Failed {
                settled: self,
                error: ApplicabilityError::ChangedQuery,
                usage,
                transport,
            };
        }
        usage.admission_work = Some(limits.admission.work);
        let catalog = match Catalog::new(
            subject,
            &snapshot.probes[1..2],
            &snapshot.profiles,
            limits.admission,
        ) {
            Ok(value) => value,
            Err(error) => {
                return ApplicablePrepareOutcome::Failed {
                    settled: self,
                    error: ApplicabilityError::Preparation(PreparationError::Admission(error)),
                    usage,
                    transport,
                };
            }
        };
        ApplicablePrepareOutcome::Ready(ApplicablePrepared {
            settled: self,
            snapshot,
            current_query: current,
            usage,
            transport,
            search: catalog.search(limits.checker, limits.search_work),
        })
    }
}

#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Both immutable subject lifetimes remain inline."
)]
pub enum ApplicablePrepareOutcome<'old, 'current> {
    Ready(ApplicablePrepared<'old, 'current>),
    Failed {
        settled: Settled<'old>,
        error: ApplicabilityError,
        usage: PreparationUsage,
        transport: TransportUsage,
    },
}

/// Historical origin and fresh current catalog with the exclusive settled owner.
#[derive(Debug)]
pub struct ApplicablePrepared<'old, 'current> {
    settled: Settled<'old>,
    snapshot: &'current Snapshot,
    current_query: Query<'current, 'current>,
    usage: PreparationUsage,
    transport: TransportUsage,
    search: Search<'current, 'current, 'current, 'current, 'current>,
}

impl<'old, 'current> ApplicablePrepared<'old, 'current> {
    /// Current immutable record, separate from the retained origin snapshot.
    pub const fn snapshot(&self) -> &'current Snapshot {
        self.snapshot
    }
    /// Actual earlier evaluator answer, with its original query and paid work.
    pub const fn origin_judgement(&self) -> Judgement<'old, 'old> {
        self.settled.history.judgement
    }
    /// Newly constructed current query, without a new evaluator invocation.
    pub const fn current_query(&self) -> Query<'current, 'current> {
        self.current_query
    }
    /// Finite classification applicable through the checked query equality.
    pub const fn truth(&self) -> Truth {
        self.settled.history.judgement.truth()
    }
    /// Current constructor/admission allowances; evaluation is absent.
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }
    /// Separately bounded transport checks actually performed.
    pub const fn transport_usage(&self) -> TransportUsage {
        self.transport
    }
    /// Current search reservations, excluding the historical search.
    pub const fn search_usage(&self) -> SearchUsage {
        self.search.usage()
    }

    /// Stop without a new receipt or absence conclusion, retaining paid reports.
    pub fn into_settled(self) -> (Settled<'old>, PreparationUsage, TransportUsage, SearchUsage) {
        (
            self.settled,
            self.usage,
            self.transport,
            self.search.usage(),
        )
    }

    /// Invoke one fresh current checker with the returned scratch state.
    pub fn step(self, scratch: &mut [bool]) -> ApplicableProbeOutcome<'old, 'current> {
        let Self {
            settled,
            snapshot,
            current_query,
            usage,
            transport,
            search,
        } = self;
        match search.step(scratch) {
            Ok(StepOutcome::Continue(search)) => ApplicableProbeOutcome::Continue(Self {
                settled,
                snapshot,
                current_query,
                usage,
                transport,
                search,
            }),
            Ok(StepOutcome::Selected(selection)) => {
                ApplicableProbeOutcome::Selected(ApplicablePending {
                    settled,
                    snapshot,
                    current_query,
                    usage,
                    transport,
                    selection,
                })
            }
            Ok(StepOutcome::NoMatch(search_usage)) => ApplicableProbeOutcome::NoMatch {
                settled,
                current_query,
                preparation: usage,
                transport,
                usage: search_usage,
            },
            Err(error) => ApplicableProbeOutcome::Failed {
                settled,
                current_query,
                preparation: usage,
                transport,
                error,
            },
        }
    }
}

#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Both immutable subject lifetimes remain inline."
)]
pub enum ApplicableProbeOutcome<'old, 'current> {
    Continue(ApplicablePrepared<'old, 'current>),
    Selected(ApplicablePending<'old, 'current>),
    NoMatch {
        settled: Settled<'old>,
        current_query: Query<'current, 'current>,
        preparation: PreparationUsage,
        transport: TransportUsage,
        usage: SearchUsage,
    },
    Failed {
        settled: Settled<'old>,
        current_query: Query<'current, 'current>,
        preparation: PreparationUsage,
        transport: TransportUsage,
        error: SelectionError,
    },
}

/// The fresh selected Replica proposal, retaining origin separately from current.
#[derive(Debug)]
pub struct ApplicablePending<'old, 'current> {
    settled: Settled<'old>,
    snapshot: &'current Snapshot,
    current_query: Query<'current, 'current>,
    usage: PreparationUsage,
    transport: TransportUsage,
    selection: Selection<'current, 'current, 'current, 'current, 'current>,
}

impl<'old, 'current> ApplicablePending<'old, 'current> {
    /// Current immutable record used by the fresh selection.
    pub const fn snapshot(&self) -> &'current Snapshot {
        self.snapshot
    }
    /// Actual earlier evaluator answer, bound to the old immutable storage.
    pub const fn origin_judgement(&self) -> Judgement<'old, 'old> {
        self.settled.history.judgement
    }
    /// Current selection query, with its separate current storage borrow.
    pub const fn current_query(&self) -> Query<'current, 'current> {
        self.current_query
    }
    /// Transported classification, with no new evaluator receipt.
    pub const fn truth(&self) -> Truth {
        self.settled.history.judgement.truth()
    }
    /// The fixed current policy checks and observes Replica.
    pub const fn action(&self) -> Observation {
        Observation::Replica
    }
    /// Actual fresh current catalog entry and checker witness.
    pub const fn selection(&self) -> Selection<'current, 'current, 'current, 'current, 'current> {
        self.selection
    }
    /// Current preparation allowances retained across output-capacity retries.
    pub const fn preparation_usage(&self) -> PreparationUsage {
        self.usage
    }
    /// Paid transport checks retained across output-capacity retries.
    pub const fn transport_usage(&self) -> TransportUsage {
        self.transport
    }

    /// Return the exclusive settled owner and paid current selection.
    pub fn into_settled(
        self,
    ) -> (
        Settled<'old>,
        PreparationUsage,
        TransportUsage,
        Selection<'current, 'current, 'current, 'current, 'current>,
    ) {
        (self.settled, self.usage, self.transport, self.selection)
    }

    /// Consume the actual owner for Replica; refusal restores this entire phase.
    pub fn observe(self, output: &mut [bool]) -> ApplicableObservationOutcome<'old, 'current> {
        let Self {
            settled,
            snapshot,
            current_query,
            usage,
            transport,
            selection,
        } = self;
        let Settled {
            retained,
            history,
            receipt: origin_receipt,
        } = settled;
        match retained.owner.observe(Observation::Replica, output) {
            Transition::Refused { owner, reason } => ApplicableObservationOutcome::Refused {
                pending: Self {
                    settled: Settled {
                        retained: Continuation::new(owner),
                        history,
                        receipt: origin_receipt,
                    },
                    snapshot,
                    current_query,
                    usage,
                    transport,
                    selection,
                },
                reason,
            },
            Transition::Observed { owner, receipt } => {
                let after = owner.state();
                ApplicableObservationOutcome::Observed {
                    continuation: Continuation::new(owner),
                    receipt,
                    history: ApplicableHistory {
                        origin: history,
                        origin_receipt,
                        snapshot,
                        current_query,
                        usage,
                        transport,
                        selection,
                        after,
                    },
                }
            }
        }
    }
}

/// Current selection/observation history retains the actual older evaluator.
#[derive(Clone, Copy, Debug)]
pub struct ApplicableHistory<'old, 'current> {
    origin: History<'old>,
    origin_receipt: Receipt,
    snapshot: &'current Snapshot,
    current_query: Query<'current, 'current>,
    usage: PreparationUsage,
    transport: TransportUsage,
    selection: Selection<'current, 'current, 'current, 'current, 'current>,
    after: State,
}

impl<'old, 'current> ApplicableHistory<'old, 'current> {
    pub const fn origin(self) -> History<'old> {
        self.origin
    }
    pub const fn origin_receipt(self) -> Receipt {
        self.origin_receipt
    }
    pub const fn snapshot(self) -> &'current Snapshot {
        self.snapshot
    }
    pub const fn current_query(self) -> Query<'current, 'current> {
        self.current_query
    }
    pub const fn truth(self) -> Truth {
        self.origin.judgement.truth()
    }
    pub const fn preparation_usage(self) -> PreparationUsage {
        self.usage
    }
    pub const fn transport_usage(self) -> TransportUsage {
        self.transport
    }
    pub const fn selection(self) -> Selection<'current, 'current, 'current, 'current, 'current> {
        self.selection
    }
    pub const fn returned_state(self) -> State {
        self.after
    }
}

#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Both immutable subject lifetimes remain inline."
)]
pub enum ApplicableObservationOutcome<'old, 'current> {
    Observed {
        continuation: Continuation,
        receipt: Receipt,
        history: ApplicableHistory<'old, 'current>,
    },
    Refused {
        pending: ApplicablePending<'old, 'current>,
        reason: RuntimeRefusal,
    },
}
