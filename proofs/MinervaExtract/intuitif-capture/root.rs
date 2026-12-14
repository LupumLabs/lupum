//! Wiring-only roots for shipped Intuitif and the runnable retry example.
#![no_std]

use intuit::{FrontierQuery, FrontierWitness, Limits};
use intuitif::{
    Catalog, CatalogError, CatalogLimits, Probe, Search, SearchUsage, Selection, SelectionError,
    StepOutcome,
};

#[path = "../../../intuitif/examples/support/runtime.rs"]
pub mod runtime;

#[path = "../../../intuitif/examples/support/continuation.rs"]
pub mod continuation;

pub const fn continuation_new(owner: runtime::Owner) -> continuation::Continuation {
    continuation::Continuation::new(owner)
}

pub const fn continuation_state(value: &continuation::Continuation) -> runtime::State {
    value.state()
}

pub const fn continuation_snapshot(value: &continuation::Continuation) -> continuation::Snapshot {
    value.snapshot()
}

pub fn continuation_into_owner(value: continuation::Continuation) -> runtime::Owner {
    value.into_owner()
}

pub fn prepared_into_continuation(
    value: continuation::Prepared<'_>,
) -> (
    continuation::Continuation,
    continuation::PreparationUsage,
    SearchUsage,
) {
    value.into_continuation()
}

pub fn pending_into_continuation<'m>(
    value: continuation::Pending<'m>,
) -> (
    continuation::Continuation,
    continuation::PreparationUsage,
    Selection<'m, 'm, 'm, 'm, 'm>,
) {
    value.into_continuation()
}

pub const fn snapshot_state(value: &continuation::Snapshot) -> runtime::State {
    value.state()
}

pub const fn snapshot_values(value: &continuation::Snapshot) -> &[bool; 2] {
    value.values()
}

pub fn continuation_prepare<'m>(
    value: continuation::Continuation,
    snapshot: &'m continuation::Snapshot,
    closure: &'m mut [bool],
    scratch: &mut [bool],
    limits: continuation::RoundLimits,
) -> continuation::PrepareOutcome<'m> {
    value.prepare(snapshot, closure, scratch, limits)
}

pub fn prepared_step<'m>(
    value: continuation::Prepared<'m>,
    scratch: &mut [bool],
) -> continuation::ProbeOutcome<'m> {
    value.step(scratch)
}

pub fn pending_observe<'m>(
    value: continuation::Pending<'m>,
    output: &mut [bool],
) -> continuation::ObservationOutcome<'m> {
    value.observe(output)
}

pub const fn prepared_snapshot<'m>(
    value: &continuation::Prepared<'m>,
) -> &'m continuation::Snapshot {
    value.snapshot()
}
pub const fn prepared_judgement<'m>(
    value: &continuation::Prepared<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}
pub const fn prepared_preparation_usage(
    value: &continuation::Prepared<'_>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}
pub const fn prepared_search_usage(value: &continuation::Prepared<'_>) -> SearchUsage {
    value.search_usage()
}
pub const fn pending_action(value: &continuation::Pending<'_>) -> runtime::Observation {
    value.action()
}
pub const fn pending_snapshot<'m>(value: &continuation::Pending<'m>) -> &'m continuation::Snapshot {
    value.snapshot()
}
pub const fn pending_selection<'m>(
    value: &continuation::Pending<'m>,
) -> Selection<'m, 'm, 'm, 'm, 'm> {
    value.selection()
}
pub const fn pending_judgement<'m>(value: &continuation::Pending<'m>) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}
pub const fn pending_preparation_usage(
    value: &continuation::Pending<'_>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}
pub const fn history_snapshot(value: continuation::History<'_>) -> &continuation::Snapshot {
    value.snapshot()
}
pub const fn history_judgement<'m>(value: continuation::History<'m>) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}
pub const fn history_preparation_usage(
    value: continuation::History<'_>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}
pub const fn history_selection<'m>(
    value: continuation::History<'m>,
) -> Selection<'m, 'm, 'm, 'm, 'm> {
    value.selection()
}
pub const fn history_action(value: continuation::History<'_>) -> runtime::Observation {
    value.action()
}
pub const fn history_returned_state(value: continuation::History<'_>) -> runtime::State {
    value.returned_state()
}
pub const fn preparation_construction_calls(value: continuation::PreparationUsage) -> usize {
    value.construction_calls()
}
pub const fn preparation_construction_work(value: continuation::PreparationUsage) -> usize {
    value.construction_work()
}
pub const fn preparation_evaluation_work(value: continuation::PreparationUsage) -> Option<usize> {
    value.evaluation_work()
}
pub const fn preparation_admission_work(value: continuation::PreparationUsage) -> Option<usize> {
    value.admission_work()
}

pub fn runtime_observe(
    owner: runtime::Owner,
    observation: runtime::Observation,
    output: &mut [bool],
) -> runtime::Transition {
    owner.observe(observation, output)
}

pub const fn runtime_new(primary: [bool; 2], replica: bool) -> runtime::Owner {
    runtime::Owner::new(primary, replica)
}

pub const fn runtime_state(owner: &runtime::Owner) -> runtime::State {
    owner.state()
}

pub const fn runtime_valuation(state: runtime::State) -> [bool; 2] {
    state.valuation()
}

pub const fn runtime_validate(receipt: runtime::Receipt, state: runtime::State) -> bool {
    receipt.validate(state)
}

pub fn catalog<'r, 'm, 'f, 'c, 'v>(
    subject: FrontierQuery<'r, 'm, 'f>,
    probes: &'c [Probe],
    profiles: &'v [bool],
    limits: CatalogLimits,
) -> Result<Catalog<'r, 'm, 'f, 'c, 'v>, CatalogError> {
    Catalog::new(subject, probes, profiles, limits)
}

pub const fn search<'r, 'm, 'f, 'c, 'v>(
    catalog: Catalog<'r, 'm, 'f, 'c, 'v>,
    limits: Limits,
    work: usize,
) -> Search<'r, 'm, 'f, 'c, 'v> {
    catalog.search(limits, work)
}

pub fn step<'r, 'm, 'f, 'c, 'v>(
    search: Search<'r, 'm, 'f, 'c, 'v>,
    scratch: &mut [bool],
) -> Result<StepOutcome<'r, 'm, 'f, 'c, 'v>, SelectionError> {
    search.step(scratch)
}

pub const fn search_catalog<'r, 'm, 'f, 'c, 'v>(
    search: &Search<'r, 'm, 'f, 'c, 'v>,
) -> Catalog<'r, 'm, 'f, 'c, 'v> {
    search.catalog()
}

pub const fn search_usage(search: &Search<'_, '_, '_, '_, '_>) -> SearchUsage {
    search.usage()
}

pub const fn search_remaining_work(search: &Search<'_, '_, '_, '_, '_>) -> usize {
    search.remaining_work()
}

pub const fn catalog_subject<'r, 'm, 'f>(
    catalog: Catalog<'r, 'm, 'f, '_, '_>,
) -> FrontierQuery<'r, 'm, 'f> {
    catalog.subject()
}

pub const fn catalog_probes<'c>(catalog: Catalog<'_, '_, '_, 'c, '_>) -> &'c [Probe] {
    catalog.probes()
}

pub const fn catalog_profiles<'v>(catalog: Catalog<'_, '_, '_, '_, 'v>) -> &'v [bool] {
    catalog.profiles()
}

pub const fn catalog_admission_work(catalog: Catalog<'_, '_, '_, '_, '_>) -> usize {
    catalog.admission_work()
}

pub const fn catalog_full_scan_reservation(
    catalog: Catalog<'_, '_, '_, '_, '_>,
    check_limits: Limits,
) -> Result<usize, intuit::Refusal> {
    catalog.full_scan_reservation(check_limits)
}

pub const fn selection_catalog<'r, 'm, 'f, 'c, 'v>(
    selection: &Selection<'r, 'm, 'f, 'c, 'v>,
) -> Catalog<'r, 'm, 'f, 'c, 'v> {
    selection.catalog()
}

pub const fn selection_index(selection: &Selection<'_, '_, '_, '_, '_>) -> usize {
    selection.index()
}

pub const fn selection_probe<'c>(selection: &Selection<'_, '_, '_, 'c, '_>) -> &'c Probe {
    selection.probe()
}

pub const fn selection_witness<'r, 'm, 'f, 'v>(
    selection: &Selection<'r, 'm, 'f, '_, 'v>,
) -> FrontierWitness<'r, 'm, 'f, 'v> {
    selection.witness()
}

pub const fn selection_usage(selection: &Selection<'_, '_, '_, '_, '_>) -> SearchUsage {
    selection.usage()
}

pub const fn usage_attempts(usage: SearchUsage) -> usize {
    usage.attempts()
}

pub const fn usage_reserved_work(usage: SearchUsage) -> usize {
    usage.reserved_work()
}

pub fn pending_observe_settled<'old>(
    value: continuation::Pending<'old>,
    output: &mut [bool],
) -> continuation::SettlementOutcome<'old> {
    value.observe_settled(output)
}

pub fn settled_state<'old>(value: &continuation::Settled<'old>) -> runtime::State {
    value.state()
}

pub fn settled_snapshot<'old>(value: &continuation::Settled<'old>) -> continuation::Snapshot {
    value.snapshot()
}

pub fn settled_history<'old>(value: &continuation::Settled<'old>) -> continuation::History<'old> {
    value.history()
}

pub fn settled_receipt<'old>(value: &continuation::Settled<'old>) -> runtime::Receipt {
    value.receipt()
}

pub fn settled_prepare_applicable<'old, 'current>(
    value: continuation::Settled<'old>,
    snapshot: &'current continuation::Snapshot,
    closure: &'current mut [bool],
    limits: continuation::RoundLimits,
    transport: usize,
) -> continuation::ApplicablePrepareOutcome<'old, 'current> {
    value.prepare_applicable(snapshot, closure, limits, transport)
}

pub fn settled_into_continuation<'old>(
    value: continuation::Settled<'old>,
) -> (
    continuation::Continuation,
    continuation::History<'old>,
    runtime::Receipt,
) {
    value.into_continuation()
}

pub fn transport_allowance(value: continuation::TransportUsage) -> usize {
    value.allowance()
}

pub fn transport_checks(value: continuation::TransportUsage) -> usize {
    value.checks()
}

pub fn applicable_prepared_snapshot<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> &'current continuation::Snapshot {
    value.snapshot()
}

pub fn applicable_prepared_origin_judgement<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> intuit::Judgement<'old, 'old> {
    value.origin_judgement()
}

pub fn applicable_prepared_current_query<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> intuit::Query<'current, 'current> {
    value.current_query()
}

pub fn applicable_prepared_truth<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> intuit::Truth {
    value.truth()
}

pub fn applicable_prepared_preparation_usage<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}

pub fn applicable_prepared_transport_usage<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> continuation::TransportUsage {
    value.transport_usage()
}

pub fn applicable_prepared_search_usage<'old, 'current>(
    value: &continuation::ApplicablePrepared<'old, 'current>,
) -> SearchUsage {
    value.search_usage()
}

pub fn applicable_prepared_into_settled<'old, 'current>(
    value: continuation::ApplicablePrepared<'old, 'current>,
) -> (
    continuation::Settled<'old>,
    continuation::PreparationUsage,
    continuation::TransportUsage,
    SearchUsage,
) {
    value.into_settled()
}

pub fn applicable_prepared_step<'old, 'current>(
    value: continuation::ApplicablePrepared<'old, 'current>,
    scratch: &mut [bool],
) -> continuation::ApplicableProbeOutcome<'old, 'current> {
    value.step(scratch)
}

pub fn applicable_pending_snapshot<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> &'current continuation::Snapshot {
    value.snapshot()
}

pub fn applicable_pending_origin_judgement<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> intuit::Judgement<'old, 'old> {
    value.origin_judgement()
}

pub fn applicable_pending_current_query<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> intuit::Query<'current, 'current> {
    value.current_query()
}

pub fn applicable_pending_truth<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> intuit::Truth {
    value.truth()
}

pub fn applicable_pending_preparation_usage<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}

pub fn applicable_pending_transport_usage<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> continuation::TransportUsage {
    value.transport_usage()
}

pub fn applicable_pending_action<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> runtime::Observation {
    value.action()
}

pub fn applicable_pending_selection<'old, 'current>(
    value: &continuation::ApplicablePending<'old, 'current>,
) -> Selection<'current, 'current, 'current, 'current, 'current> {
    value.selection()
}

pub fn applicable_pending_into_settled<'old, 'current>(
    value: continuation::ApplicablePending<'old, 'current>,
) -> (
    continuation::Settled<'old>,
    continuation::PreparationUsage,
    continuation::TransportUsage,
    Selection<'current, 'current, 'current, 'current, 'current>,
) {
    value.into_settled()
}

pub fn applicable_pending_observe<'old, 'current>(
    value: continuation::ApplicablePending<'old, 'current>,
    output: &mut [bool],
) -> continuation::ApplicableObservationOutcome<'old, 'current> {
    value.observe(output)
}

pub fn applicable_history_origin<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> continuation::History<'old> {
    value.origin()
}

pub fn applicable_history_origin_receipt<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> runtime::Receipt {
    value.origin_receipt()
}

pub fn applicable_history_snapshot<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> &'current continuation::Snapshot {
    value.snapshot()
}

pub fn applicable_history_current_query<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> intuit::Query<'current, 'current> {
    value.current_query()
}

pub fn applicable_history_truth<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> intuit::Truth {
    value.truth()
}

pub fn applicable_history_preparation_usage<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> continuation::PreparationUsage {
    value.preparation_usage()
}

pub fn applicable_history_transport_usage<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> continuation::TransportUsage {
    value.transport_usage()
}

pub fn applicable_history_selection<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> Selection<'current, 'current, 'current, 'current, 'current> {
    value.selection()
}

pub fn applicable_history_returned_state<'old, 'current>(
    value: continuation::ApplicableHistory<'old, 'current>,
) -> runtime::State {
    value.returned_state()
}

#[path = "../../../intuitif/examples/support/recorded_rows_runtime.rs"]
pub mod recorded_rows_runtime;

#[path = "../../../intuitif/examples/support/recorded_rows.rs"]
pub mod recorded_rows;

pub fn rows_source(
    lengths: [usize; 3],
    slots: [Option<usize>; 6],
    values: [bool; 3],
) -> Result<recorded_rows_runtime::Source, recorded_rows_runtime::SourceError> {
    recorded_rows_runtime::Source::new(lengths, slots, values)
}

pub const fn rows_owner_new(source: recorded_rows_runtime::Source) -> recorded_rows_runtime::Owner {
    recorded_rows_runtime::Owner::new(source)
}

pub fn rows_owner_inspect(
    owner: recorded_rows_runtime::Owner,
    action: recorded_rows_runtime::Inspect,
    output: &mut [recorded_rows_runtime::Observation],
    work: usize,
) -> recorded_rows_runtime::Transition {
    owner.inspect(action, output, work)
}

pub const fn rows_continuation_new(
    owner: recorded_rows_runtime::Owner,
) -> recorded_rows::Continuation {
    recorded_rows::Continuation::new(owner)
}

pub fn rows_snapshot(
    value: &recorded_rows::Continuation,
    plan: recorded_rows::Plan,
) -> recorded_rows::Snapshot {
    value.snapshot(plan)
}

pub fn rows_prepare<'m>(
    value: recorded_rows::Continuation,
    snapshot: &'m recorded_rows::Snapshot,
    closure: &'m mut [bool],
    scratch: &mut [bool],
    limits: recorded_rows::RoundLimits,
) -> recorded_rows::PrepareOutcome<'m> {
    value.prepare(snapshot, closure, scratch, limits)
}

pub fn rows_step<'m>(
    value: recorded_rows::Prepared<'m>,
    scratch: &mut [bool],
) -> recorded_rows::ProbeOutcome<'m> {
    value.step(scratch)
}

pub fn rows_observe<'m>(
    value: recorded_rows::Pending<'m>,
    output: &mut [recorded_rows_runtime::Observation],
    work: usize,
) -> recorded_rows::ObservationOutcome<'m> {
    value.observe(output, work)
}

pub fn rows_transport<'m, 't, 'p>(
    history: recorded_rows::History<'m>,
    target: intuit::Model<'t>,
    world: usize,
    mapping: &'p [usize],
    limits: Limits,
) -> Result<intuit::TransportedClassification<'m, 'm, 't, 'p>, intuit::TransportError> {
    history.check_transport(target, world, mapping, limits)
}

pub fn rows_prepared_recover(
    value: recorded_rows::Prepared<'_>,
) -> (
    recorded_rows::Continuation,
    recorded_rows::PreparationUsage,
    SearchUsage,
) {
    value.into_continuation()
}

pub fn rows_pending_recover<'m>(
    value: recorded_rows::Pending<'m>,
) -> (
    recorded_rows::Continuation,
    recorded_rows::PreparationUsage,
    Selection<'m, 'm, 'm, 'm, 'm>,
) {
    value.into_continuation()
}

pub fn rows_reached_recover(
    value: recorded_rows::Reached<'_>,
) -> (recorded_rows::Continuation, recorded_rows::PreparationUsage) {
    value.into_continuation()
}

pub fn rows_absent_recover(
    value: recorded_rows::CompleteAbsent<'_>,
) -> (recorded_rows::Continuation, recorded_rows::PreparationUsage) {
    value.into_continuation()
}

pub const fn rows_source_lengths(value: recorded_rows_runtime::Source) -> [usize; 3] {
    value.lengths()
}

pub const fn rows_source_slots(value: recorded_rows_runtime::Source) -> [Option<usize>; 6] {
    value.slots()
}

pub const fn rows_source_values(value: recorded_rows_runtime::Source) -> [bool; 3] {
    value.values()
}

pub fn rows_source_agrees(
    value: recorded_rows_runtime::Source,
    other: recorded_rows_runtime::Source,
) -> bool {
    value.agrees(other)
}

pub const fn rows_record_cursors(value: recorded_rows_runtime::Record) -> [usize; 3] {
    value.cursors()
}

pub const fn rows_record_exhausted(value: recorded_rows_runtime::Record) -> [bool; 3] {
    value.exhausted()
}

pub fn rows_record_agrees(
    value: recorded_rows_runtime::Record,
    other: recorded_rows_runtime::Record,
) -> bool {
    value.agrees(other)
}

pub const fn rows_owner_source(
    value: &recorded_rows_runtime::Owner,
) -> recorded_rows_runtime::Source {
    value.source()
}

pub const fn rows_owner_record(
    value: &recorded_rows_runtime::Owner,
) -> recorded_rows_runtime::Record {
    value.record()
}

pub fn rows_owner_remaining(value: &recorded_rows_runtime::Owner) -> usize {
    value.remaining_inspections()
}

pub const fn rows_receipt_action(
    value: recorded_rows_runtime::Receipt,
) -> recorded_rows_runtime::Inspect {
    value.action()
}

pub const fn rows_receipt_observation(
    value: recorded_rows_runtime::Receipt,
) -> recorded_rows_runtime::Observation {
    value.observation()
}

pub const fn rows_receipt_before(
    value: recorded_rows_runtime::Receipt,
) -> recorded_rows_runtime::Record {
    value.before()
}

pub const fn rows_receipt_after(
    value: recorded_rows_runtime::Receipt,
) -> recorded_rows_runtime::Record {
    value.after()
}

pub const fn rows_receipt_source(
    value: recorded_rows_runtime::Receipt,
) -> recorded_rows_runtime::Source {
    value.source()
}

pub const fn rows_receipt_work(value: recorded_rows_runtime::Receipt) -> usize {
    value.work()
}

pub fn rows_receipt_validates(
    value: recorded_rows_runtime::Receipt,
    owner: &recorded_rows_runtime::Owner,
) -> bool {
    value.validates(owner)
}

pub const fn rows_plan_optimistic() -> recorded_rows::Plan {
    recorded_rows::Plan::optimistic()
}

pub const fn rows_continuation_source(
    value: &recorded_rows::Continuation,
) -> recorded_rows_runtime::Source {
    value.source()
}

pub const fn rows_continuation_record(
    value: &recorded_rows::Continuation,
) -> recorded_rows_runtime::Record {
    value.record()
}

pub fn rows_continuation_remaining(value: &recorded_rows::Continuation) -> usize {
    value.remaining_inspections()
}

pub fn rows_continuation_into_owner(
    value: recorded_rows::Continuation,
) -> recorded_rows_runtime::Owner {
    value.into_owner()
}

pub const fn rows_snapshot_source(
    value: &recorded_rows::Snapshot,
) -> recorded_rows_runtime::Source {
    value.source()
}

pub const fn rows_snapshot_record(
    value: &recorded_rows::Snapshot,
) -> recorded_rows_runtime::Record {
    value.record()
}

pub const fn rows_snapshot_plan(value: &recorded_rows::Snapshot) -> recorded_rows::Plan {
    value.plan()
}

pub const fn rows_snapshot_prefixes<'m>(
    value: &'m recorded_rows::Snapshot,
) -> &'m [intuit::RowPrefix; 3] {
    value.prefixes()
}

pub fn rows_snapshot_entries<'m>(value: &'m recorded_rows::Snapshot) -> &'m [Option<usize>] {
    value.entries()
}

pub const fn rows_snapshot_values<'m>(value: &'m recorded_rows::Snapshot) -> &'m [bool; 3] {
    value.values()
}

pub const fn rows_snapshot_reachable<'m>(value: &'m recorded_rows::Snapshot) -> &'m [bool; 3] {
    value.reachable()
}

pub fn rows_snapshot_probes<'m>(value: &'m recorded_rows::Snapshot) -> &'m [Probe] {
    value.probes()
}

pub fn rows_snapshot_actions<'m>(
    value: &'m recorded_rows::Snapshot,
) -> &'m [recorded_rows_runtime::Inspect] {
    value.actions()
}

pub fn rows_snapshot_profiles<'m>(value: &'m recorded_rows::Snapshot) -> &'m [bool] {
    value.profiles()
}

pub const fn rows_usage_construction_calls(value: recorded_rows::PreparationUsage) -> usize {
    value.construction_calls()
}

pub const fn rows_usage_construction_work(value: recorded_rows::PreparationUsage) -> usize {
    value.construction_work()
}

pub const fn rows_usage_evaluation_calls(value: recorded_rows::PreparationUsage) -> usize {
    value.evaluation_calls()
}

pub const fn rows_usage_evaluation_work(value: recorded_rows::PreparationUsage) -> usize {
    value.evaluation_work()
}

pub const fn rows_usage_closure_work(value: recorded_rows::PreparationUsage) -> Option<usize> {
    value.closure_work()
}

pub const fn rows_usage_admission_work(value: recorded_rows::PreparationUsage) -> Option<usize> {
    value.admission_work()
}

pub const fn rows_prepared_snapshot<'m>(
    value: &recorded_rows::Prepared<'m>,
) -> &'m recorded_rows::Snapshot {
    value.snapshot()
}

pub const fn rows_prepared_judgement<'m>(
    value: &recorded_rows::Prepared<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}

pub const fn rows_prepared_preparation_usage(
    value: &recorded_rows::Prepared<'_>,
) -> recorded_rows::PreparationUsage {
    value.preparation_usage()
}

pub const fn rows_prepared_search_usage(value: &recorded_rows::Prepared<'_>) -> SearchUsage {
    value.search_usage()
}

pub const fn rows_pending_action(
    value: &recorded_rows::Pending<'_>,
) -> recorded_rows_runtime::Inspect {
    value.action()
}

pub const fn rows_pending_snapshot<'m>(
    value: &recorded_rows::Pending<'m>,
) -> &'m recorded_rows::Snapshot {
    value.snapshot()
}

pub const fn rows_pending_judgement<'m>(
    value: &recorded_rows::Pending<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}

pub const fn rows_pending_selection<'m>(
    value: &recorded_rows::Pending<'m>,
) -> Selection<'m, 'm, 'm, 'm, 'm> {
    value.selection()
}

pub const fn rows_pending_preparation_usage(
    value: &recorded_rows::Pending<'_>,
) -> recorded_rows::PreparationUsage {
    value.preparation_usage()
}

pub const fn rows_history_snapshot<'m>(
    value: recorded_rows::History<'m>,
) -> &'m recorded_rows::Snapshot {
    value.snapshot()
}

pub const fn rows_history_judgement<'m>(
    value: recorded_rows::History<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}

pub const fn rows_history_preparation_usage(
    value: recorded_rows::History<'_>,
) -> recorded_rows::PreparationUsage {
    value.preparation_usage()
}

pub const fn rows_history_selection<'m>(
    value: recorded_rows::History<'m>,
) -> Selection<'m, 'm, 'm, 'm, 'm> {
    value.selection()
}

pub const fn rows_history_receipt(
    value: recorded_rows::History<'_>,
) -> recorded_rows_runtime::Receipt {
    value.receipt()
}

pub const fn rows_reached_snapshot<'m>(
    value: &recorded_rows::Reached<'m>,
) -> &'m recorded_rows::Snapshot {
    value.snapshot()
}

pub const fn rows_reached_root(value: &recorded_rows::Reached<'_>) -> usize {
    value.root()
}

pub const fn rows_reached_judgement<'m>(
    value: &recorded_rows::Reached<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.target_judgement()
}

pub const fn rows_reached_usage(
    value: &recorded_rows::Reached<'_>,
) -> recorded_rows::PreparationUsage {
    value.usage()
}

pub const fn rows_absent_snapshot<'m>(
    value: &recorded_rows::CompleteAbsent<'m>,
) -> &'m recorded_rows::Snapshot {
    value.snapshot()
}

pub const fn rows_absent_judgement<'m>(
    value: &recorded_rows::CompleteAbsent<'m>,
) -> intuit::Judgement<'m, 'm> {
    value.judgement()
}

pub const fn rows_absent_cone<'m>(
    value: &recorded_rows::CompleteAbsent<'m>,
) -> intuit::ClosedCone<'m, 'm> {
    value.cone()
}

pub const fn rows_absent_usage(
    value: &recorded_rows::CompleteAbsent<'_>,
) -> recorded_rows::PreparationUsage {
    value.usage()
}
