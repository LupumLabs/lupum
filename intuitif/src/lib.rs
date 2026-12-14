//! Deterministic selection from a finite catalog of frontier proposals.
//!
//! A [`Catalog`] binds caller-owned [`Probe`] entries to one Intuit
//! [`FrontierQuery`](intuit::FrontierQuery). Admission validates every entry's
//! source and positional vocabulary. [`Catalog::search`] starts a consuming
//! [`Search`]; each step checks one entry with Intuit in caller order.
//!
//! Search reserves one step unit and the entire per-check work
//! allowance before each attempt, including attempts returning no witness or
//! an error. [`SearchUsage`] reports these reservations, not evaluator work.
//! A [`StepOutcome::NoMatch`] says only that this catalog supplied no
//! witness. Resource refusal establishes no logical answer.
//!
//! A selected probe is a proposal for an observation. It grants no execution
//! authority and records no external action. Its witness establishes compatible
//! future truth, not forcing at the observed root or a Belle derivation.
//! Runtime owners must check evidence against their actual returned state.
//!
//! All operations are synchronous, allocation-free, and independent of external
//! effects. Evaluation scratch may retain partial writes after refusal and can
//! be deliberately reused for retry; no result borrows it.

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

mod catalog;
mod error;
mod select;

pub use catalog::{Catalog, CatalogLimits, Probe};
pub use error::{CatalogError, SelectionError};
pub use select::{Search, SearchUsage, Selection, StepOutcome};

// Extraction roots delegate to the production operations and their accessors.
#[allow(dead_code)]
const fn intuitif_catalog_extraction_root<'r, 'm, 'f, 'c, 'v>(
    subject: intuit::FrontierQuery<'r, 'm, 'f>,
    probes: &'c [Probe],
    profiles: &'v [bool],
    limits: CatalogLimits,
) -> Result<Catalog<'r, 'm, 'f, 'c, 'v>, CatalogError> {
    Catalog::new(subject, probes, profiles, limits)
}

#[allow(dead_code)]
const fn intuitif_search_extraction_root<'r, 'm, 'f, 'c, 'v>(
    catalog: Catalog<'r, 'm, 'f, 'c, 'v>,
    check_limits: intuit::Limits,
    work: usize,
) -> Search<'r, 'm, 'f, 'c, 'v> {
    catalog.search(check_limits, work)
}

#[allow(dead_code)]
fn intuitif_step_extraction_root<'r, 'm, 'f, 'c, 'v>(
    search: Search<'r, 'm, 'f, 'c, 'v>,
    scratch: &mut [bool],
) -> Result<StepOutcome<'r, 'm, 'f, 'c, 'v>, SelectionError> {
    search.step(scratch)
}

#[allow(dead_code)]
const fn intuitif_search_catalog_extraction_root<'r, 'm, 'f, 'c, 'v>(
    search: &Search<'r, 'm, 'f, 'c, 'v>,
) -> Catalog<'r, 'm, 'f, 'c, 'v> {
    search.catalog()
}

#[allow(dead_code)]
const fn intuitif_search_usage_extraction_root(search: &Search<'_, '_, '_, '_, '_>) -> SearchUsage {
    search.usage()
}

#[allow(dead_code)]
const fn intuitif_search_remaining_work_extraction_root(
    search: &Search<'_, '_, '_, '_, '_>,
) -> usize {
    search.remaining_work()
}

#[allow(dead_code)]
const fn intuitif_catalog_subject_extraction_root<'r, 'm, 'f>(
    catalog: Catalog<'r, 'm, 'f, '_, '_>,
) -> intuit::FrontierQuery<'r, 'm, 'f> {
    catalog.subject()
}

#[allow(dead_code)]
const fn intuitif_catalog_probes_extraction_root<'c>(
    catalog: Catalog<'_, '_, '_, 'c, '_>,
) -> &'c [Probe] {
    catalog.probes()
}

#[allow(dead_code)]
const fn intuitif_catalog_profiles_extraction_root<'v>(
    catalog: Catalog<'_, '_, '_, '_, 'v>,
) -> &'v [bool] {
    catalog.profiles()
}

#[allow(dead_code)]
const fn intuitif_catalog_admission_work_extraction_root(
    catalog: Catalog<'_, '_, '_, '_, '_>,
) -> usize {
    catalog.admission_work()
}

#[allow(dead_code)]
const fn intuitif_selection_catalog_extraction_root<'r, 'm, 'f, 'c, 'v>(
    selection: &Selection<'r, 'm, 'f, 'c, 'v>,
) -> Catalog<'r, 'm, 'f, 'c, 'v> {
    selection.catalog()
}

#[allow(dead_code)]
const fn intuitif_selection_index_extraction_root(
    selection: &Selection<'_, '_, '_, '_, '_>,
) -> usize {
    selection.index()
}

#[allow(dead_code)]
const fn intuitif_selection_probe_extraction_root<'c>(
    selection: &Selection<'_, '_, '_, 'c, '_>,
) -> &'c Probe {
    selection.probe()
}

#[allow(dead_code)]
const fn intuitif_selection_witness_extraction_root<'r, 'm, 'f, 'v>(
    selection: &Selection<'r, 'm, 'f, '_, 'v>,
) -> intuit::FrontierWitness<'r, 'm, 'f, 'v> {
    selection.witness()
}

#[allow(dead_code)]
const fn intuitif_selection_usage_extraction_root(
    selection: &Selection<'_, '_, '_, '_, '_>,
) -> SearchUsage {
    selection.usage()
}

#[allow(dead_code)]
const fn intuitif_usage_attempts_extraction_root(usage: SearchUsage) -> usize {
    usage.attempts()
}

#[allow(dead_code)]
const fn intuitif_usage_reserved_work_extraction_root(usage: SearchUsage) -> usize {
    usage.reserved_work()
}

#[cfg(test)]
mod tests;
