//! Extraction wiring for Vav's pure checked fragments.

#![allow(dead_code)]

#[path = "../../vav/src/boolean/agda.rs"]
mod agda;
#[path = "../../vav/src/boolean/encoding/check.rs"]
mod check;
#[path = "../../vav/src/boolean/core.rs"]
mod core;
#[path = "../../vav/src/boolean/encoding.rs"]
mod encoding;
#[path = "../../vav/src/boolean/program.rs"]
mod program;
#[path = "../../vav/src/boolean/substitution.rs"]
mod substitution;
#[path = "../../vav/src/boolean/term.rs"]
mod term;
use encoding::Quotation;
use program::Program;
use term::Term;

mod boolean {
    pub use crate::encoding::{CheckedBytes, Quotation};
    pub use crate::program::Program;
    pub(crate) use crate::substitution;
    pub use crate::term::Term;
}

#[path = "../../vav/src/assignment.rs"]
mod assignment;
#[path = "../../vav/src/finite.rs"]
mod finite;
#[path = "../../vav/src/owned.rs"]
mod owned;
#[path = "../../vav/src/record.rs"]
mod record;
#[path = "../../vav/src/sequence_family.rs"]
mod sequence_family;
#[path = "../../vav/src/vector.rs"]
mod vector;

fn family_new<'s>(
    source: &'s owned::sequence::Captured,
    even: finite::Code,
    odd: finite::Code,
    max_profile_entries: usize,
) -> Result<sequence_family::Family<'s>, sequence_family::Refusal> {
    sequence_family::Family::new(source, even, odd, max_profile_entries)
}

fn family_error(refusal: &sequence_family::Refusal) -> sequence_family::Error {
    refusal.error()
}

fn family_parts(
    refusal: sequence_family::Refusal,
) -> (sequence_family::Error, finite::Code, finite::Code) {
    refusal.into_parts()
}

fn family_source<'s>(family: &sequence_family::Family<'s>) -> &'s owned::sequence::Captured {
    family.source()
}

fn family_rows<'f, 's>(family: &'f sequence_family::Family<'s>) -> (&'f [bool], &'f [bool]) {
    family.rows()
}

fn family_collapsed(family: &sequence_family::Family<'_>) -> bool {
    family.collapsed()
}

fn family_bound_source<'f, 's, W>(
    bound: &sequence_family::BoundNormal<'f, 's, W>,
) -> &'s owned::sequence::Captured {
    bound.source()
}

fn family_bound_family<'f, 's, W>(
    bound: &sequence_family::BoundNormal<'f, 's, W>,
) -> &'f sequence_family::Family<'s> {
    bound.family()
}

fn family_bound_witness<'f, 's, W>(bound: &sequence_family::BoundNormal<'f, 's, W>) -> &'f W {
    bound.witness()
}

fn family_bound_count<W>(bound: &sequence_family::BoundNormal<'_, '_, W>) -> usize {
    bound.count()
}

fn family_bound_normal<W>(bound: &sequence_family::BoundNormal<'_, '_, W>) -> finite::Normal {
    bound.normal()
}

fn family_bound_decode<W>(
    bound: &sequence_family::BoundNormal<'_, '_, W>,
) -> Result<finite::Value, finite::Error> {
    bound.decode()
}

fn finite_budget(nodes: usize, depth: usize) -> Result<finite::Budget, finite::Error> {
    finite::Budget::new(nodes, depth)
}

fn finite_max_budget() -> finite::Budget {
    finite::Budget::MAX
}

fn finite_fin(width: usize, budget: finite::Budget) -> Result<finite::Code, finite::Error> {
    finite::Code::fin(width, budget)
}

fn finite_sum(
    left: finite::Code,
    right: finite::Code,
    budget: finite::Budget,
) -> Result<finite::Code, finite::JoinRefusal> {
    finite::Code::sum(left, right, budget)
}

fn finite_product(
    left: finite::Code,
    right: finite::Code,
    budget: finite::Budget,
) -> Result<finite::Code, finite::JoinRefusal> {
    finite::Code::product(left, right, budget)
}

fn finite_width(code: &finite::Code) -> usize {
    code.width()
}

fn finite_nodes(code: &finite::Code) -> usize {
    code.nodes()
}

fn finite_depth(code: &finite::Code) -> usize {
    code.depth()
}

fn finite_index(code: &finite::Code, rank: usize) -> Result<finite::Normal, finite::Error> {
    code.index(rank)
}

fn finite_normalize(
    code: &finite::Code,
    value: &finite::Value,
) -> Result<finite::Normal, finite::Error> {
    code.normalize(value)
}

fn finite_decode(
    code: &finite::Code,
    normal: &finite::Normal,
) -> Result<finite::Value, finite::Error> {
    code.decode(normal)
}

fn finite_normal_width(normal: &finite::Normal) -> usize {
    normal.width()
}

fn finite_normal_rank(normal: &finite::Normal) -> usize {
    normal.rank()
}

fn finite_join_error(refusal: &finite::JoinRefusal) -> finite::Error {
    refusal.error()
}

fn finite_join_parts(refusal: finite::JoinRefusal) -> (finite::Error, finite::Code, finite::Code) {
    refusal.into_parts()
}

fn lower_term(expression: &core::Expression, arity: usize) -> Term {
    Term::lower(expression, arity)
}

fn check_encoding<'a>(
    lowered: &'a Term,
    arity: usize,
    bytes: &'a [u8],
) -> Result<encoding::CheckedBytes<'a>, check::EncodingError> {
    lowered.check_bytes(arity, bytes)
}

fn admit_assignment(
    condition: encoding::CheckedBytes<'_>,
    lengths: assignment::Lengths,
) -> Result<assignment::Declaration<'_>, assignment::Error> {
    assignment::Declaration::new(condition, lengths)
}

fn parameters_assignment(declaration: &assignment::Declaration<'_>) -> usize {
    declaration.parameters()
}

fn lengths_assignment(declaration: &assignment::Declaration<'_>) -> assignment::Lengths {
    declaration.lengths()
}

fn condition_assignment<'a>(
    declaration: &assignment::Declaration<'a>,
) -> encoding::CheckedBytes<'a> {
    declaration.condition()
}

fn bytes_encoding(condition: encoding::CheckedBytes<'_>) -> &[u8] {
    condition.as_bytes()
}

fn quote_encoding(term: Term, bytes: Vec<u8>) -> Result<encoding::Quotation, check::EncodingError> {
    encoding::Quotation::new(term, bytes)
}

fn source_quotation(quotation: &encoding::Quotation) -> &Program {
    quotation.source()
}

fn bytes_quotation(quotation: &encoding::Quotation) -> encoding::CheckedBytes<'_> {
    quotation.checked_bytes()
}

fn lower_source(source: &Program) -> Term {
    source.lower()
}

fn arity_source(source: &Program) -> usize {
    source.arity()
}

fn substitute_assignment(
    declaration: &assignment::Declaration<'_>,
    parameters: usize,
    replacements: &[Term],
) -> Result<assignment::Quotation, assignment::SubstitutionError> {
    declaration.substitute(parameters, replacements)
}

fn limits_assignment() -> (usize, usize) {
    (assignment::MAX_OUTPUT_NODES, assignment::MAX_OUTPUT_DEPTH)
}

fn condition_quoted_assignment(quotation: &assignment::Quotation) -> &encoding::Quotation {
    quotation.condition()
}

fn declaration_quoted_assignment(quotation: &assignment::Quotation) -> assignment::Declaration<'_> {
    quotation.declaration()
}

fn admit_owned(source: owned::Source) -> Result<owned::Program, owned::Error> {
    owned::Program::admit(source)
}

fn reindex_owned(
    program: owned::Program,
    source_arity: u8,
    substitution: &[owned::Pure],
) -> Result<owned::Program, owned::ReindexError> {
    program.reindex(source_arity, substitution)
}

fn arity_owned(program: owned::Program) -> u8 {
    program.arity()
}

fn first_owned(program: owned::Program) -> (owned::Operation, owned::Pure) {
    program.first()
}

fn then_owned(program: owned::Program) -> (owned::Operation, owned::Body) {
    program.then()
}

fn quote_assignment(
    condition: encoding::Quotation,
    lengths: assignment::Lengths,
) -> Result<assignment::Quotation, assignment::Error> {
    assignment::Quotation::new(condition, lengths)
}

fn value_record(source: program::Program) -> Result<record::Body, record::Error> {
    record::Body::value(source)
}

fn first_record(arity: usize) -> Result<record::Body, record::Error> {
    record::Body::first(arity)
}

fn last_record(arity: usize) -> Result<record::Body, record::Error> {
    record::Body::last(arity)
}

fn branch_record(
    condition: record::Body,
    yes: record::Body,
    no: record::Body,
) -> Result<record::Body, record::Error> {
    record::Body::branch(condition, yes, no)
}

fn admit_record(
    assignment: assignment::Quotation,
    body: record::Body,
) -> Result<record::Program, record::Error> {
    record::Program::new(assignment, body)
}

fn bind_record<'a, W>(
    program: &'a record::Program,
    witness: &'a W,
    readout: bool,
    captures: &'a [bool],
) -> Result<record::Record<'a, W>, record::Error> {
    program.bind(witness, readout, captures)
}

fn bind_boolean_record<'a>(
    program: &'a record::Program,
    witness: &'a bool,
    captures: &'a [bool],
) -> Result<record::Record<'a, bool>, record::Error> {
    program.bind_boolean(witness, captures)
}

fn get_record<W>(record: &record::Record<'_, W>, index: usize) -> Option<bool> {
    record.get(index)
}

fn length_record<W>(record: &record::Record<'_, W>) -> usize {
    record.len()
}

fn witness_record<'a, W>(record: &'a record::Record<'_, W>) -> &'a W {
    record.witness()
}

fn substitute_record(
    program: &record::Program,
    parameters: usize,
    replacements: &[Term],
) -> Result<record::Program, record::SubstitutionError> {
    program.substitute(parameters, replacements)
}

fn admit_record_continuation(
    empty: bool,
    nonempty: encoding::Quotation,
) -> Result<record::continuation::Continuation, record::continuation::ScopeError> {
    record::continuation::Continuation::new(empty, nonempty)
}

fn apply_record_continuation<W>(
    continuation: &record::continuation::Continuation,
    record: &record::Record<'_, W>,
) -> bool {
    continuation.apply(record)
}

fn empty_record_continuation(continuation: &record::continuation::Continuation) -> bool {
    continuation.empty()
}

fn body_record_continuation(
    continuation: &record::continuation::Continuation,
) -> &encoding::Quotation {
    continuation.nonempty()
}

fn admit_owned_record(
    first: owned::Operation,
    argument: owned::Pure,
    template: record::Program,
    consumer: record::continuation::Continuation,
    then: owned::Operation,
) -> Result<owned::continuation::Program, owned::continuation::Error> {
    owned::continuation::Program::new(first, argument, template, consumer, then)
}

fn capture_owned_record(
    program: owned::continuation::Program,
    captures: Vec<bool>,
) -> Result<owned::continuation::Captured, owned::continuation::Error> {
    program.capture(captures)
}

fn first_captured_record(source: &owned::continuation::Captured) -> (owned::Operation, bool) {
    source.first()
}

fn source_captured_record(source: &owned::continuation::Captured) -> &owned::continuation::Program {
    source.program()
}

fn then_owned_record(program: &owned::continuation::Program) -> owned::Operation {
    program.then()
}

fn bind_captured_record<'a, W>(
    source: &'a owned::continuation::Captured,
    witness: &'a W,
    readout: bool,
) -> record::Record<'a, W> {
    source.bind(witness, readout)
}

fn select_captured_record<W>(
    source: &owned::continuation::Captured,
    witness: &W,
    readout: bool,
) -> bool {
    source.select(witness, readout)
}

fn inspect_owned_record(
    source: &owned::continuation::Program,
) -> (
    (owned::Operation, owned::Pure),
    &record::Program,
    &record::continuation::Continuation,
    owned::Operation,
) {
    (
        source.first(),
        source.template(),
        source.consumer(),
        source.then(),
    )
}

fn captures_captured_record(source: &owned::continuation::Captured) -> &[bool] {
    source.captures()
}

fn substitute_owned_record(
    source: owned::continuation::Program,
    parameters: usize,
    replacements: &[Term],
) -> Result<owned::continuation::Program, owned::continuation::SubstitutionError> {
    source.substitute(parameters, replacements)
}

fn admit_vector(
    length: usize,
    values: Vec<bool>,
) -> Result<vector::Environment, vector::LengthError> {
    vector::Environment::new(length, values)
}

fn inspect_vector(environment: &vector::Environment) -> (usize, bool, &[bool]) {
    (
        environment.len(),
        environment.is_empty(),
        environment.values(),
    )
}

fn admit_vector_site(body: encoding::Quotation) -> Result<vector::Program, vector::ScopeError> {
    vector::Program::new(body)
}

fn capture_vector_site(
    program: vector::Program,
    environment: vector::Environment,
) -> vector::Captured {
    program.capture(environment)
}

fn inspect_vector_site(
    captured: &vector::Captured,
) -> (&encoding::Quotation, &vector::Environment) {
    (captured.source().body(), captured.environment())
}

fn apply_vector_site(captured: &vector::Captured, index: usize) -> Option<vector::Application<'_>> {
    captured.apply(index)
}

fn inspect_vector_application<'a>(
    application: &vector::Application<'a>,
) -> (&'a vector::Captured, usize, bool) {
    (
        application.captured(),
        application.index(),
        application.value(),
    )
}

#[path = "../../vav/src/telescope.rs"]
mod telescope;

fn admit_telescope(
    fields: Vec<telescope::Field>,
) -> Result<telescope::Context, telescope::ContextError> {
    telescope::Context::new(fields)
}

fn inspect_telescope(context: &telescope::Context) -> &[telescope::Field] {
    context.fields()
}

fn capture_telescope(
    context: &telescope::Context,
    values: Vec<telescope::Value>,
) -> Result<telescope::Environment<'_>, telescope::Error> {
    telescope::Environment::new(context, values)
}

fn inspect_telescope_environment<'a, 'c>(
    environment: &'a telescope::Environment<'c>,
) -> (&'c telescope::Context, &'a [telescope::Value]) {
    (environment.context(), environment.values())
}

fn admit_telescope_substitution<'s, 't>(
    source: &'s telescope::Context,
    target: &'t telescope::Context,
    terms: Vec<telescope::substitution::Term>,
) -> Result<telescope::substitution::Substitution<'s, 't>, telescope::substitution::Error> {
    telescope::substitution::Substitution::new(source, target, terms)
}

fn inspect_telescope_substitution<'a, 's, 't>(
    substitution: &'a telescope::substitution::Substitution<'s, 't>,
) -> (
    &'s telescope::Context,
    &'t telescope::Context,
    &'a [telescope::substitution::Term],
) {
    (
        substitution.source(),
        substitution.target(),
        substitution.terms(),
    )
}

fn apply_telescope_substitution<'t>(
    substitution: &telescope::substitution::Substitution<'_, 't>,
    environment: &telescope::Environment<'_>,
    copied_entries: usize,
) -> Result<telescope::Environment<'t>, telescope::substitution::ExpansionError> {
    substitution.apply(environment, copied_entries)
}

fn compose_telescope_substitution<'s, 't>(
    after: &telescope::substitution::Substitution<'_, 't>,
    before: &telescope::substitution::Substitution<'s, '_>,
    copied_entries: usize,
) -> Result<telescope::substitution::Substitution<'s, 't>, telescope::substitution::ExpansionError>
{
    after.compose(before, copied_entries)
}

fn identity_telescope_substitution(
    context: &telescope::Context,
) -> telescope::substitution::Substitution<'_, '_> {
    telescope::substitution::Substitution::identity(context)
}

fn apply_term(lowered: &Term, inputs: &[bool]) -> Result<bool, term::ArityError> {
    lowered.apply(inputs)
}

#[path = "../../vav/src/quiver/charging.rs"]
mod quiver_charging;

fn charge_telescope_literal_entries(
    terms: &[telescope::substitution::Term],
    copied_entries: usize,
) -> Result<usize, telescope::substitution::ExpansionError> {
    quiver_charging::charge_literal_entries(terms, copied_entries)
}

#[path = "../../vav/src/quiver/composition.rs"]
mod quiver_composition;

fn compose_owned_telescope_substitution<'c>(
    generator: &telescope::substitution::Substitution<'c, 'c>,
    accumulated: telescope::substitution::Substitution<'c, 'c>,
    allowance: usize,
) -> Result<
    telescope::substitution::Substitution<'c, 'c>,
    (
        telescope::substitution::Substitution<'c, 'c>,
        telescope::substitution::ExpansionError,
    ),
> {
    quiver_composition::compose_owned(generator, accumulated, allowance)
}

extern crate self as potentia;

#[path = "../../potentia/src/error.rs"]
mod potentia_error;
pub use potentia_error::Endpoint;

#[path = "../../vav/src/quiver/error.rs"]
mod quiver_error;
use quiver_charging as charging;
use quiver_composition as composition;
use quiver_error as error;

#[path = "../../vav/src/quiver/iteration.rs"]
mod quiver_iteration;

fn advance_telescope_substitution<'c>(
    generator: &telescope::substitution::Substitution<'c, 'c>,
    accumulated: telescope::substitution::Substitution<'c, 'c>,
    entry_allowance: usize,
    position: usize,
    arrow_index: usize,
) -> (
    telescope::substitution::Substitution<'c, 'c>,
    Result<usize, quiver_error::InterpretError>,
) {
    quiver_iteration::advance(
        generator,
        accumulated,
        entry_allowance,
        position,
        arrow_index,
    )
}
