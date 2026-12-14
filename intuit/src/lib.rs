//! Bounded intuitionistic forcing over finite information preorders.
//!
//! A [`Frame`] validates a complete reflexive, transitive accessibility table.
//! A [`Model`] adds persistent atomic valuations. A [`Formula`] validates a
//! flat expression graph whose operands precede their users. [`Model::query`]
//! binds these to a selected world. [`Query::evaluate`] computes every
//! subformula from earlier results using caller storage.
//!
//! Tables are borrowed immutably. A [`Judgement`] retains its checked [`Query`],
//! so its meaning survives reuse of evaluation scratch.
//! Missing resource capacity returns a refusal, never a logical answer.
//! [`Rows`] validates flat row partitions and target indices. Its exhaustion
//! flags remain caller declarations, requiring separate callback provenance.
//! [`Rows::reachability`] constructs their exact recorded preorder in caller
//! storage. [`Reachability::closed_cone`] checks exhaustion over a selected
//! future cone, retaining the source presentation in a [`ClosedCone`].
//! [`Reachability::with_valuation`] binds these rows to a [`Presentation`].
//! [`Completion`] checks a proposed extension of an observation.
//! [`CompletionQuery::refute`] tests a universal [`Claim`] against that candidate.
//! [`Presentation::frontier_query`] binds a universal-negation question.
//! [`FrontierQuery::check`] checks one classical frontier witness for its failure.
//! [`FrontierQuery::dense_layout`] admits exact dense certificate dimensions.
//! Its [`DenseLayout`] retains the query and grants no logical answer.
//! [`DenseSignature`] and [`DenseAssignment`] select bounded raw words from that
//! layout and read atomic or implication coordinates in the original storage.
//! [`DenseSignature::decode`] reconstructs the DAG into borrowed [`DenseValues`]
//! without assuming local laws or realizability.
//! [`DenseValues::validate_local`] checks local laws and retains the immutable
//! decoded view in [`DenseLocalValues`]; realizability remains separate.
//! [`DenseCertificate::validate_exclusions`] checks ranked impossibility evidence
//! with one shared allowance and returns [`DenseExclusions`].
//! [`DenseLayout::saturate`] produces complete exclusions in caller storage;
//! [`DenseSaturation`] distinguishes a settled remainder from a partial table.
//! [`Formula::cnf_layout`] sizes a shared classical encoding.
//! [`Formula::encode_cnf`] writes it into caller-owned clause ends and literals.
//! The returned [`Cnf`] retains the formula and exact initialized prefixes.
//! Encoding alone grants no universal result.
//! [`FrontierQuery::boundary_formula`] writes the boundary question as one
//! classical formula over the boundary bits; [`DenseSaturation::boundary_formula`]
//! and [`DenseExclusions::boundary_formula`] add their exclusion records.
//! [`BoundaryFormula::certify`] encodes it, replays a hinted refutation, and
//! returns a [`BoundaryConclusion`] without a dense case table.
//!
//! Accessibility points toward increasing information. Implication quantifies
//! over every accessible world, including the current world. Neither cycles
//! nor an empty frame are invalid; an empty frame has no selectable world.
//! Finite evaluation is relative to the supplied table. Refutations retain the
//! exact observation and completion policy. Applying either to an external
//! transition system requires separate identity and outgoing-coverage evidence.
//!
//! All operations are synchronous and allocation-free. Work limits bound
//! charged operations, not elapsed time. Input and scratch ownership,
//! scheduling, and external model identity remain with the caller.
//!
//! ```
//! use intuit::{Formula, Frame, Limits, Model, Node, Truth};
//!
//! let limits = Limits { worlds: 2, atoms: 1, nodes: 1, cells: 4, work: 100 };
//! let frame = Frame::new(2, &[true, true, false, true], limits)?;
//! let model = Model::new(frame, 1, &[false, true], limits)?;
//! let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
//! let query = model.query(formula, 0)?;
//! assert_eq!(query.required_cells(), 2);
//! let result = query.evaluate(&mut [false; 2], limits)?;
//! assert_eq!(result.truth(), Truth::Neither);
//! assert!(!result.is_forced());
//! assert!(!result.is_negation_forced());
//! # Ok::<(), intuit::Error>(())
//! ```

#![deny(clippy::all)]
#![deny(clippy::dbg_macro)]
#![deny(clippy::cargo)]
#![deny(clippy::nursery)]
#![deny(clippy::pedantic)]
#![deny(missing_docs)]
#![forbid(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(unused_results)]
#![no_std]

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}

mod cnf;
mod completion;
mod dense;
mod error;
mod evaluate;
mod formula;
mod frame;
mod frontier;
mod model;
mod presentation;
mod query;
mod reachability;
mod rows;
mod rup;
mod symbolic;
mod transport;

use error::{Budget, bound, product, shape};

pub use cnf::{Cnf, CnfBuffer, CnfLayout, EncodingError, Literal};
pub use completion::{Claim, Completion, CompletionQuery, Refutation};
pub use dense::{
    BoundaryConclusion, BoundaryError, BoundaryFormula, BoundaryLayout, BoundaryProof,
    BoundaryScratch, DenseAssignment, DenseCaseOutcome, DenseCertificate, DenseClaim,
    DenseConclusion, DenseCounterassignment, DenseCoverage, DenseError, DenseExclusion,
    DenseExclusions, DenseLayout, DenseLocalValues, DenseReason, DenseRejection, DenseRows,
    DenseSaturation, DenseSignature, DenseTable, DenseValues,
};
pub use error::{Error, LimitKind, Limits, Matrix, Refusal, Rejection};
pub use evaluate::{Judgement, Truth};
pub use formula::{Formula, Node};
pub use frame::Frame;
pub use frontier::{
    CoverError, CoverRejection, FrontierBuffer, FrontierCover, FrontierLayout, FrontierProof,
    FrontierProofs, FrontierQuery, FrontierTables, FrontierWitness, MaterializationError,
    NegationBuffer, NegationError, NegationOutcome, NegationRejection, NegationScratch, ProofTable,
    UniversalNegation,
};
pub use model::Model;
pub use presentation::Presentation;
pub use query::Query;
pub use reachability::{ClosedCone, Reachability};
pub use rows::{RowPrefix, Rows};
pub use rup::{RupBuffer, RupError, RupProof, RupRefutation, RupRejection, RupStep, RupTable};
pub use symbolic::{
    SymbolicAnswer, SymbolicArtifact, SymbolicCandidate, SymbolicCutoff, SymbolicError,
    SymbolicParent, SymbolicPhase, SymbolicRejection, SymbolicTable,
};
pub use transport::{TransportError, TransportRejection, TransportedClassification};

// Each extraction root delegates to one public operation and its work envelope.
#[allow(dead_code)]
fn intuit_dense_profile_extraction_root<'r, 'm, 'f>(
    rows: DenseRows<'r, 'm, 'f, '_>,
    world: usize,
    limits: Limits,
) -> Result<Option<DenseSignature<'r, 'm, 'f>>, Refusal> {
    rows.profile(world, limits)
}

#[allow(dead_code)]
fn intuit_dense_reconstruct_extraction_root<'r, 'm, 'f, 's>(
    assignment: DenseAssignment<'r, 'm, 'f>,
    scratch: &'s mut [bool],
    limits: Limits,
) -> Result<DenseRows<'r, 'm, 'f, 's>, Refusal> {
    assignment.reconstruct(scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_rows_assignment_extraction_root<'r, 'm, 'f>(
    rows: DenseRows<'r, 'm, 'f, '_>,
) -> DenseAssignment<'r, 'm, 'f> {
    rows.assignment()
}

#[allow(dead_code)]
const fn intuit_dense_rows_values_extraction_root<'s>(
    rows: DenseRows<'_, '_, '_, 's>,
) -> &'s [bool] {
    rows.values()
}

#[allow(dead_code)]
const fn intuit_dense_rows_work_extraction_root(rows: DenseRows<'_, '_, '_, '_>) -> usize {
    rows.work()
}

#[allow(dead_code)]
const fn intuit_dense_rows_value_extraction_root(
    rows: DenseRows<'_, '_, '_, '_>,
    world: usize,
    node: usize,
) -> Option<bool> {
    rows.value(world, node)
}

#[allow(dead_code)]
fn intuit_dense_validate_exclusions_extraction_root<'r, 'm, 'f, 'p>(
    certificate: &DenseCertificate<'r, 'm, 'f, 'p>,
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Option<DenseExclusions<'r, 'm, 'f, 'p>>, Refusal> {
    certificate.validate_exclusions(scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_exclusions_certificate_extraction_root<'r, 'm, 'f, 'p>(
    checked: &DenseExclusions<'r, 'm, 'f, 'p>,
) -> DenseCertificate<'r, 'm, 'f, 'p> {
    checked.certificate()
}

#[allow(dead_code)]
const fn intuit_dense_exclusions_work_extraction_root(
    checked: &DenseExclusions<'_, '_, '_, '_>,
) -> usize {
    checked.work()
}

#[allow(dead_code)]
fn intuit_dense_local_extraction_root<'r, 'm, 'f, 's>(
    decoded: DenseValues<'r, 'm, 'f, 's>,
    limits: Limits,
) -> Result<Option<DenseLocalValues<'r, 'm, 'f, 's>>, Refusal> {
    decoded.validate_local(limits)
}

#[allow(dead_code)]
const fn intuit_dense_local_values_extraction_root<'r, 'm, 'f, 's>(
    local: DenseLocalValues<'r, 'm, 'f, 's>,
) -> DenseValues<'r, 'm, 'f, 's> {
    local.decoded()
}

#[allow(dead_code)]
const fn intuit_dense_local_work_extraction_root(local: DenseLocalValues<'_, '_, '_, '_>) -> usize {
    local.work()
}

#[allow(dead_code)]
fn intuit_dense_certificate_extraction_root<'r, 'm, 'f, 'p>(
    layout: DenseLayout<'r, 'm, 'f>,
    exclusions: &'p [Option<DenseExclusion>],
    reasons: &'p [DenseReason],
    limits: Limits,
) -> Result<DenseCertificate<'r, 'm, 'f, 'p>, DenseError> {
    layout.certificate(exclusions, reasons, limits)
}

#[allow(dead_code)]
const fn intuit_dense_certificate_layout_extraction_root<'r, 'm, 'f>(
    certificate: &DenseCertificate<'r, 'm, 'f, '_>,
) -> DenseLayout<'r, 'm, 'f> {
    certificate.layout()
}

#[allow(dead_code)]
const fn intuit_dense_exclusions_extraction_root<'p>(
    certificate: &DenseCertificate<'_, '_, '_, 'p>,
) -> &'p [Option<DenseExclusion>] {
    certificate.exclusions()
}

#[allow(dead_code)]
const fn intuit_dense_reasons_extraction_root<'p>(
    certificate: &DenseCertificate<'_, '_, '_, 'p>,
) -> &'p [DenseReason] {
    certificate.reasons()
}

#[allow(dead_code)]
const fn intuit_dense_admission_work_extraction_root(
    certificate: &DenseCertificate<'_, '_, '_, '_>,
) -> usize {
    certificate.admission_work()
}

#[allow(dead_code)]
fn intuit_dense_decode_extraction_root<'r, 'm, 'f, 's>(
    signature: DenseSignature<'r, 'm, 'f>,
    scratch: &'s mut [bool],
    limits: Limits,
) -> Result<DenseValues<'r, 'm, 'f, 's>, Refusal> {
    signature.decode(scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_values_signature_extraction_root<'r, 'm, 'f>(
    decoded: DenseValues<'r, 'm, 'f, '_>,
) -> DenseSignature<'r, 'm, 'f> {
    decoded.signature()
}

#[allow(dead_code)]
const fn intuit_dense_values_extraction_root<'s>(
    decoded: DenseValues<'_, '_, '_, 's>,
) -> &'s [bool] {
    decoded.values()
}

#[allow(dead_code)]
const fn intuit_dense_decode_work_extraction_root(decoded: DenseValues<'_, '_, '_, '_>) -> usize {
    decoded.work()
}

#[allow(dead_code)]
const fn intuit_dense_signature_layout_extraction_root<'r, 'm, 'f>(
    signature: DenseSignature<'r, 'm, 'f>,
) -> DenseLayout<'r, 'm, 'f> {
    signature.layout()
}

#[allow(dead_code)]
const fn intuit_dense_signature_index_extraction_root(
    signature: DenseSignature<'_, '_, '_>,
) -> usize {
    signature.index()
}

#[allow(dead_code)]
const fn intuit_dense_assignment_layout_extraction_root<'r, 'm, 'f>(
    assignment: DenseAssignment<'r, 'm, 'f>,
) -> DenseLayout<'r, 'm, 'f> {
    assignment.layout()
}

#[allow(dead_code)]
const fn intuit_dense_assignment_index_extraction_root(
    assignment: DenseAssignment<'_, '_, '_>,
) -> usize {
    assignment.index()
}

#[allow(dead_code)]
const fn intuit_dense_signature_extraction_root<'r, 'm, 'f>(
    layout: DenseLayout<'r, 'm, 'f>,
    index: usize,
) -> Option<DenseSignature<'r, 'm, 'f>> {
    layout.signature(index)
}

#[allow(dead_code)]
const fn intuit_dense_assignment_extraction_root<'r, 'm, 'f>(
    layout: DenseLayout<'r, 'm, 'f>,
    index: usize,
) -> Option<DenseAssignment<'r, 'm, 'f>> {
    layout.assignment(index)
}

#[allow(dead_code)]
const fn intuit_dense_atom_extraction_root(
    signature: DenseSignature<'_, '_, '_>,
    atom: usize,
) -> Option<bool> {
    signature.atom(atom)
}

#[allow(dead_code)]
fn intuit_dense_implication_extraction_root(
    signature: DenseSignature<'_, '_, '_>,
    node: usize,
    limits: Limits,
) -> Result<Option<bool>, Refusal> {
    signature.implication(node, limits)
}

#[allow(dead_code)]
fn intuit_dense_boundary_extraction_root(
    assignment: DenseAssignment<'_, '_, '_>,
    world: usize,
    node: usize,
    limits: Limits,
) -> Result<Option<bool>, Refusal> {
    assignment.implication(world, node, limits)
}

#[allow(dead_code)]
fn intuit_dense_layout_extraction_root<'r, 'm, 'f>(
    query: FrontierQuery<'r, 'm, 'f>,
    limits: Limits,
) -> Result<DenseLayout<'r, 'm, 'f>, Refusal> {
    query.dense_layout(limits)
}

#[allow(dead_code)]
fn intuit_covered_negation_extraction_root<'r, 'm, 'f>(
    encoding: Cnf<'f, '_>,
    cover: FrontierCover<'r, 'm, '_>,
    proofs: FrontierProofs<'_>,
    scratch: NegationScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<NegationOutcome<'r, 'm, 'f>, NegationError> {
    encoding.check_covered_negation(cover, proofs, scratch, limits)
}

#[allow(dead_code)]
fn intuit_cover_extraction_root<'r, 'm, 'c>(
    observation: Presentation<'r, 'm>,
    world: usize,
    mapping: &'c [Option<usize>],
    limits: Limits,
) -> Result<FrontierCover<'r, 'm, 'c>, CoverError> {
    observation.check_cover(world, mapping, limits)
}

#[allow(dead_code)]
fn intuit_negation_extraction_root<'r, 'm, 'f>(
    encoding: Cnf<'f, '_>,
    observation: Presentation<'r, 'm>,
    world: usize,
    proofs: FrontierProofs<'_>,
    scratch: NegationScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<NegationOutcome<'r, 'm, 'f>, NegationError> {
    encoding.check_negation(observation, world, proofs, scratch, limits)
}

#[allow(dead_code)]
fn intuit_rup_proof_extraction_root<'f, 'b, 'p>(
    encoding: Cnf<'f, 'b>,
    steps: &'p [RupStep],
    literals: &'p [Literal],
    hints: &'p [usize],
    limits: Limits,
) -> Result<RupProof<'f, 'b, 'p>, RupError> {
    encoding.rup_proof(steps, literals, hints, limits)
}

#[allow(dead_code)]
fn intuit_rup_check_extraction_root<'f, 'b, 'a>(
    proof: RupProof<'f, 'b, '_>,
    assumptions: &'a [bool],
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
    limits: Limits,
) -> Result<RupRefutation<'f, 'b, 'a>, RupError> {
    proof.check(assumptions, assignments, trail, limits)
}

#[allow(dead_code)]
fn intuit_cnf_layout_extraction_root(
    formula: Formula<'_>,
    limits: Limits,
) -> Result<CnfLayout, Refusal> {
    formula.cnf_layout(limits)
}

#[allow(dead_code)]
fn intuit_cnf_encode_extraction_root<'f, 'b>(
    formula: Formula<'f>,
    ends: &'b mut [usize],
    literals: &'b mut [Literal],
    limits: Limits,
) -> Result<Cnf<'f, 'b>, EncodingError> {
    formula.encode_cnf(ends, literals, limits)
}

#[allow(dead_code)]
fn intuit_rows_extraction_root<'a>(
    prefixes: &'a [RowPrefix],
    entries: &'a [Option<usize>],
    limits: Limits,
) -> Result<Rows<'a>, Error> {
    Rows::new(prefixes, entries, limits)
}

#[allow(dead_code)]
fn intuit_reachability_extraction_root<'r, 's>(
    rows: Rows<'r>,
    storage: &'s mut [bool],
    limits: Limits,
) -> Result<Reachability<'r, 's>, Refusal> {
    rows.reachability(storage, limits)
}

#[allow(dead_code)]
fn intuit_closed_cone_extraction_root<'r, 's>(
    closure: Reachability<'r, 's>,
    world: usize,
    limits: Limits,
) -> Result<Option<ClosedCone<'r, 's>>, Error> {
    closure.closed_cone(world, limits)
}

#[allow(dead_code)]
fn intuit_presentation_extraction_root<'r, 'm>(
    closure: Reachability<'r, 'm>,
    atoms: usize,
    values: &'m [bool],
    limits: Limits,
) -> Result<Presentation<'r, 'm>, Error> {
    closure.with_valuation(atoms, values, limits)
}

#[allow(dead_code)]
fn intuit_completion_extraction_root<'r, 'm, 'e>(
    observation: Presentation<'r, 'm>,
    candidate: Presentation<'r, 'm>,
    embedding: &'e [usize],
    limits: Limits,
) -> Result<Completion<'r, 'm, 'e>, Error> {
    Completion::new(observation, candidate, embedding, limits)
}

#[allow(dead_code)]
fn intuit_completion_query_extraction_root<'r, 'm, 'e, 'f>(
    checked: Completion<'r, 'm, 'e>,
    formula: Formula<'f>,
    world: usize,
) -> Result<CompletionQuery<'r, 'm, 'e, 'f>, Error> {
    checked.query(formula, world)
}

#[allow(dead_code)]
fn intuit_refute_extraction_root<'r, 'm, 'e, 'f>(
    query: &CompletionQuery<'r, 'm, 'e, 'f>,
    claim: Claim,
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Option<Refutation<'r, 'm, 'e, 'f>>, Refusal> {
    query.refute(claim, scratch, limits)
}

#[allow(dead_code)]
fn intuit_frame_extraction_root(
    worlds: usize,
    access: &[bool],
    limits: Limits,
) -> Result<Frame<'_>, Error> {
    Frame::new(worlds, access, limits)
}

#[allow(dead_code)]
fn intuit_model_extraction_root<'a>(
    frame: Frame<'a>,
    atoms: usize,
    values: &'a [bool],
    limits: Limits,
) -> Result<Model<'a>, Error> {
    Model::new(frame, atoms, values, limits)
}

#[allow(dead_code)]
fn intuit_formula_extraction_root(
    atoms: usize,
    nodes: &[Node],
    limits: Limits,
) -> Result<Formula<'_>, Error> {
    Formula::new(atoms, nodes, limits)
}

#[allow(dead_code)]
fn intuit_evaluate_extraction_root<'m, 'f>(
    query: Query<'m, 'f>,
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Judgement<'m, 'f>, Refusal> {
    query.evaluate(scratch, limits)
}

#[allow(dead_code)]
fn intuit_query_extraction_root<'m, 'f>(
    model: Model<'m>,
    formula: Formula<'f>,
    world: usize,
) -> Result<Query<'m, 'f>, Error> {
    model.query(formula, world)
}

#[allow(dead_code)]
fn intuit_frontier_query_extraction_root<'r, 'm, 'f>(
    observation: Presentation<'r, 'm>,
    formula: Formula<'f>,
    world: usize,
) -> Result<FrontierQuery<'r, 'm, 'f>, Error> {
    observation.frontier_query(formula, world)
}

#[allow(dead_code)]
fn intuit_frontier_check_extraction_root<'r, 'm, 'f, 'v>(
    query: FrontierQuery<'r, 'm, 'f>,
    source: usize,
    values: &'v [bool],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Option<FrontierWitness<'r, 'm, 'f, 'v>>, Error> {
    query.check(source, values, scratch, limits)
}

#[allow(dead_code)]
fn intuit_frontier_layout_extraction_root(
    witness: FrontierWitness<'_, '_, '_, '_>,
) -> Result<FrontierLayout, Refusal> {
    witness.layout()
}

#[allow(dead_code)]
fn intuit_frontier_materialize_extraction_root<'r, 'm, 'f, 'v, 'b>(
    witness: FrontierWitness<'r, 'm, 'f, 'v>,
    prefixes: &'b mut [RowPrefix],
    entries: &'b mut [Option<usize>],
    valuation: &'b mut [bool],
    embedding: &'b mut [usize],
    limits: Limits,
) -> Result<FrontierTables<'r, 'm, 'f, 'v, 'b>, MaterializationError> {
    witness.materialize(prefixes, entries, valuation, embedding, limits)
}

#[allow(dead_code)]
fn intuit_dense_validate_cases_extraction_root<'r, 'm, 'f, 'p>(
    exclusions: &DenseExclusions<'r, 'm, 'f, 'p>,
    claim: DenseClaim,
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Option<DenseConclusion<'r, 'm, 'f, 'p>>, Refusal> {
    exclusions.validate_cases(claim, reconstruction, scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_claim_extraction_root(claim: DenseClaim) -> Claim {
    claim.claim()
}

#[allow(dead_code)]
const fn intuit_dense_conclusion_exclusions_extraction_root<'r, 'm, 'f, 'p>(
    conclusion: &DenseConclusion<'r, 'm, 'f, 'p>,
) -> DenseExclusions<'r, 'm, 'f, 'p> {
    conclusion.exclusions()
}

#[allow(dead_code)]
const fn intuit_dense_conclusion_claim_extraction_root(
    conclusion: &DenseConclusion<'_, '_, '_, '_>,
) -> DenseClaim {
    conclusion.claim()
}

#[allow(dead_code)]
const fn intuit_dense_conclusion_work_extraction_root(
    conclusion: &DenseConclusion<'_, '_, '_, '_>,
) -> usize {
    conclusion.work()
}

#[allow(dead_code)]
fn intuit_dense_saturate_extraction_root<'r, 'm, 'f, 'p>(
    layout: DenseLayout<'r, 'm, 'f>,
    storage: &'p mut [Option<DenseExclusion>],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<DenseSaturation<'r, 'm, 'f, 'p>, Refusal> {
    layout.saturate(storage, scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_saturation_layout_extraction_root<'r, 'm, 'f>(
    settled: &DenseSaturation<'r, 'm, 'f, '_>,
) -> DenseLayout<'r, 'm, 'f> {
    settled.layout()
}

#[allow(dead_code)]
const fn intuit_dense_saturation_exclusions_extraction_root<'p>(
    settled: &DenseSaturation<'_, '_, '_, 'p>,
) -> &'p [Option<DenseExclusion>] {
    settled.exclusions()
}

#[allow(dead_code)]
const fn intuit_dense_saturation_removed_extraction_root(
    settled: &DenseSaturation<'_, '_, '_, '_>,
) -> usize {
    settled.removed()
}

#[allow(dead_code)]
const fn intuit_dense_saturation_work_extraction_root(
    settled: &DenseSaturation<'_, '_, '_, '_>,
) -> usize {
    settled.work()
}

#[allow(dead_code)]
fn intuit_boundary_layout_extraction_root(
    subject: FrontierQuery<'_, '_, '_>,
    limits: Limits,
) -> Result<BoundaryLayout, Refusal> {
    subject.boundary_layout(limits)
}

#[allow(dead_code)]
fn intuit_boundary_formula_extraction_root<'r, 'm, 'f, 's>(
    subject: FrontierQuery<'r, 'm, 'f>,
    claim: DenseClaim,
    storage: &'s mut [Node],
    limits: Limits,
) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
    subject.boundary_formula(claim, storage, limits)
}

#[allow(dead_code)]
fn intuit_boundary_settled_layout_extraction_root(
    settled: &DenseSaturation<'_, '_, '_, '_>,
    limits: Limits,
) -> Result<BoundaryLayout, Refusal> {
    settled.boundary_layout(limits)
}

#[allow(dead_code)]
fn intuit_boundary_settled_formula_extraction_root<'r, 'm, 'f, 's>(
    settled: &DenseSaturation<'r, 'm, 'f, '_>,
    claim: DenseClaim,
    storage: &'s mut [Node],
    limits: Limits,
) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
    settled.boundary_formula(claim, storage, limits)
}

#[allow(dead_code)]
fn intuit_boundary_validated_formula_extraction_root<'r, 'm, 'f, 's>(
    checked: &DenseExclusions<'r, 'm, 'f, '_>,
    claim: DenseClaim,
    storage: &'s mut [Node],
    limits: Limits,
) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
    checked.boundary_formula(claim, storage, limits)
}

#[allow(dead_code)]
fn intuit_boundary_certify_extraction_root<'r, 'm, 'f>(
    boundary: &BoundaryFormula<'r, 'm, 'f, '_>,
    proof: BoundaryProof<'_>,
    assumptions: &[bool],
    scratch: BoundaryScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<BoundaryConclusion<'r, 'm, 'f>, BoundaryError> {
    boundary.certify(proof, assumptions, scratch, limits)
}

#[allow(dead_code)]
const fn intuit_boundary_formula_nodes_extraction_root<'s>(
    boundary: &BoundaryFormula<'_, '_, '_, 's>,
) -> Formula<'s> {
    boundary.formula()
}

#[allow(dead_code)]
const fn intuit_boundary_formula_layout_extraction_root(
    boundary: &BoundaryFormula<'_, '_, '_, '_>,
) -> BoundaryLayout {
    boundary.layout()
}

#[allow(dead_code)]
const fn intuit_boundary_conclusion_claim_extraction_root(
    conclusion: &BoundaryConclusion<'_, '_, '_>,
) -> DenseClaim {
    conclusion.claim()
}

#[allow(dead_code)]
fn intuit_dense_produce_cases_extraction_root<'r, 'm, 'f, 'e, 'p>(
    settled: DenseSaturation<'r, 'm, 'f, 'e>,
    claim: DenseClaim,
    reasons: &'p mut [DenseReason],
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<DenseCaseOutcome<'r, 'm, 'f, 'e, 'p>, Refusal> {
    settled.produce_cases(claim, reasons, reconstruction, scratch, limits)
}

#[allow(dead_code)]
const fn intuit_dense_coverage_saturation_extraction_root<'r, 'm, 'f, 'e>(
    covered: &DenseCoverage<'r, 'm, 'f, 'e, '_>,
) -> DenseSaturation<'r, 'm, 'f, 'e> {
    covered.saturation()
}

#[allow(dead_code)]
const fn intuit_dense_coverage_reasons_extraction_root<'p>(
    covered: &DenseCoverage<'_, '_, '_, '_, 'p>,
) -> &'p [DenseReason] {
    covered.reasons()
}

#[allow(dead_code)]
const fn intuit_dense_coverage_claim_extraction_root(
    covered: &DenseCoverage<'_, '_, '_, '_, '_>,
) -> DenseClaim {
    covered.claim()
}

#[allow(dead_code)]
const fn intuit_dense_coverage_work_extraction_root(
    covered: &DenseCoverage<'_, '_, '_, '_, '_>,
) -> usize {
    covered.work()
}

#[allow(dead_code)]
const fn intuit_dense_counterassignment_saturation_extraction_root<'r, 'm, 'f, 'e>(
    counter: &DenseCounterassignment<'r, 'm, 'f, 'e>,
) -> DenseSaturation<'r, 'm, 'f, 'e> {
    counter.saturation()
}

#[allow(dead_code)]
const fn intuit_dense_counterassignment_assignment_extraction_root<'r, 'm, 'f>(
    counter: &DenseCounterassignment<'r, 'm, 'f, '_>,
) -> DenseAssignment<'r, 'm, 'f> {
    counter.assignment()
}

#[allow(dead_code)]
const fn intuit_dense_counterassignment_claim_extraction_root(
    counter: &DenseCounterassignment<'_, '_, '_, '_>,
) -> DenseClaim {
    counter.claim()
}

#[allow(dead_code)]
const fn intuit_dense_counterassignment_work_extraction_root(
    counter: &DenseCounterassignment<'_, '_, '_, '_>,
) -> usize {
    counter.work()
}

#[cfg(test)]
mod tests;

#[allow(dead_code)]
fn intuit_symbolic_check_extraction_root<'w, 'd, 'f, 'c>(
    formula: Formula<'f>,
    weights: &'w [usize],
    demands: &'d [usize],
    evidence: SymbolicCandidate<'c>,
    limits: Limits,
) -> Result<SymbolicArtifact<'w, 'd, 'f, 'c>, SymbolicError> {
    formula.check_symbolic(weights, demands, evidence, limits)
}

#[allow(dead_code)]
fn intuit_symbolic_query_extraction_root<'w, 'd, 'f, 'c>(
    artifact: SymbolicArtifact<'w, 'd, 'f, 'c>,
    node: usize,
    mask: usize,
    credit: usize,
    limits: Limits,
) -> Result<SymbolicAnswer<'w, 'd, 'f, 'c>, SymbolicError> {
    artifact.query(node, mask, credit, limits)
}

#[allow(dead_code)]
const fn intuit_symbolic_formula_extraction_root<'f>(
    artifact: SymbolicArtifact<'_, '_, 'f, '_>,
) -> Formula<'f> {
    artifact.formula()
}

#[allow(dead_code)]
const fn intuit_symbolic_weights_extraction_root<'w>(
    artifact: SymbolicArtifact<'w, '_, '_, '_>,
) -> &'w [usize] {
    artifact.weights()
}

#[allow(dead_code)]
const fn intuit_symbolic_demands_extraction_root<'d>(
    artifact: SymbolicArtifact<'_, 'd, '_, '_>,
) -> &'d [usize] {
    artifact.demands()
}

#[allow(dead_code)]
const fn intuit_symbolic_phase_extraction_root(
    artifact: SymbolicArtifact<'_, '_, '_, '_>,
) -> SymbolicPhase {
    artifact.phase()
}

#[allow(dead_code)]
const fn intuit_symbolic_modulus_extraction_root(
    artifact: SymbolicArtifact<'_, '_, '_, '_>,
) -> usize {
    artifact.modulus()
}

#[allow(dead_code)]
const fn intuit_symbolic_delta_extraction_root(
    artifact: SymbolicArtifact<'_, '_, '_, '_>,
) -> usize {
    artifact.delta()
}

#[allow(dead_code)]
const fn intuit_symbolic_masks_extraction_root(
    artifact: SymbolicArtifact<'_, '_, '_, '_>,
) -> usize {
    artifact.masks()
}

#[allow(dead_code)]
const fn intuit_symbolic_minima_extraction_root<'c>(
    artifact: SymbolicArtifact<'_, '_, '_, 'c>,
) -> &'c [usize] {
    artifact.minima()
}

#[allow(dead_code)]
const fn intuit_symbolic_parents_extraction_root<'c>(
    artifact: SymbolicArtifact<'_, '_, '_, 'c>,
) -> &'c [Option<SymbolicParent>] {
    artifact.parents()
}

#[allow(dead_code)]
const fn intuit_symbolic_cutoffs_extraction_root<'c>(
    artifact: SymbolicArtifact<'_, '_, '_, 'c>,
) -> &'c [SymbolicCutoff] {
    artifact.cutoffs()
}

#[allow(dead_code)]
const fn intuit_symbolic_work_extraction_root(artifact: SymbolicArtifact<'_, '_, '_, '_>) -> usize {
    artifact.work()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_artifact_extraction_root<'w, 'd, 'f, 'c>(
    answer: SymbolicAnswer<'w, 'd, 'f, 'c>,
) -> SymbolicArtifact<'w, 'd, 'f, 'c> {
    answer.artifact()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_node_extraction_root(
    answer: SymbolicAnswer<'_, '_, '_, '_>,
) -> usize {
    answer.node()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_mask_extraction_root(
    answer: SymbolicAnswer<'_, '_, '_, '_>,
) -> usize {
    answer.mask()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_credit_extraction_root(
    answer: SymbolicAnswer<'_, '_, '_, '_>,
) -> usize {
    answer.credit()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_is_forced_extraction_root(
    answer: SymbolicAnswer<'_, '_, '_, '_>,
) -> bool {
    answer.is_forced()
}

#[allow(dead_code)]
const fn intuit_symbolic_answer_work_extraction_root(
    answer: SymbolicAnswer<'_, '_, '_, '_>,
) -> usize {
    answer.work()
}

#[allow(dead_code)]
const fn intuit_judgement_query_extraction_root<'m, 'f>(
    judgement: Judgement<'m, 'f>,
) -> Query<'m, 'f> {
    judgement.query()
}

#[allow(dead_code)]
fn intuit_transport_extraction_root<'s, 'f, 't, 'p>(
    origin: Judgement<'s, 'f>,
    target: Model<'t>,
    world: usize,
    mapping: &'p [usize],
    limits: Limits,
) -> Result<TransportedClassification<'s, 'f, 't, 'p>, TransportError> {
    origin.check_transport(target, world, mapping, limits)
}

#[allow(dead_code)]
const fn intuit_transport_origin_extraction_root<'s, 'f>(
    transported: TransportedClassification<'s, 'f, '_, '_>,
) -> Judgement<'s, 'f> {
    transported.origin()
}

#[allow(dead_code)]
const fn intuit_transport_target_extraction_root<'t, 'f>(
    transported: TransportedClassification<'_, 'f, 't, '_>,
) -> Query<'t, 'f> {
    transported.target()
}

#[allow(dead_code)]
const fn intuit_transport_mapping_extraction_root<'p>(
    transported: TransportedClassification<'_, '_, '_, 'p>,
) -> &'p [usize] {
    transported.mapping()
}

#[allow(dead_code)]
const fn intuit_transport_truth_extraction_root(
    transported: TransportedClassification<'_, '_, '_, '_>,
) -> Truth {
    transported.truth()
}

#[allow(dead_code)]
const fn intuit_transport_work_extraction_root(
    transported: TransportedClassification<'_, '_, '_, '_>,
) -> usize {
    transported.work()
}
