//! A protected shared-policy observation interpreted in the fixed eight-world Intuit model.
//!
//! This native adapter assumes designated crate-private issuance, sequential
//! memory, and no uncontrolled interior mutation, unsafe aliases or external
//! writers. Executing it does not establish general compiler or extraction
//! adequacy, unique external authority, or external effect completion.

use super::shared_bounds::{HistoricalClass, Observation, SharedBounds};
use intuit::{Error, Formula, Frame, Judgement, Limits, Model, Node, Refusal};

// World order: Z0, Z1, Z2, L0, L1, R0, R1, B. These are the shared-policy
// tables of Minerva.Verification.Issy.SharedBoundsFrame, not a component product.
const ACCESS: [bool; 64] = [
    true, false, false, false, false, false, false, false, true, true, false, true, false, true,
    false, false, true, true, true, true, true, true, true, true, false, false, false, true, false,
    false, false, false, false, false, false, true, true, false, false, true, false, false, false,
    false, false, true, false, false, false, false, false, false, false, true, true, true, false,
    false, false, false, false, false, false, true,
];
const VALUES: [bool; 16] = [
    false, false, false, false, false, false, true, false, true, false, false, true, false, true,
    true, true,
];

/// The actual first constructor error or evaluator refusal, retaining its stage.
/// Resource refusal carries no logical answer.
pub enum ObserverError {
    Frame(Error),
    Model(Error),
    Formula(Error),
    Query(Error),
    Evaluation(Refusal),
}

/// A complete outcome retaining the whole-owner observation and its call class.
///
/// Later answer use keeps the owner loan live, including on refusal. Private
/// fields and the absence of Clone/Copy prevent constructing a detached wrapper.
/// A copied class or successful Intuit judgement is historical data without
/// invocation authority or a current-owner certificate.
pub struct SharedBoundsAnswer<'view, 'model, 'formula> {
    view: Observation<'view>,
    class: HistoricalClass,
    outcome: Result<Judgement<'model, 'formula>, ObserverError>,
}

impl<'view, 'model, 'formula> SharedBoundsAnswer<'view, 'model, 'formula> {
    /// Borrow the actual whole-owner observation retained by every outcome.
    pub fn view(&self) -> &Observation<'view> {
        &self.view
    }

    /// Copy the historical class that selected this call's finite world.
    pub fn class(&self) -> HistoricalClass {
        self.class
    }

    /// Borrow the actual judgement or original failure stage and payload.
    pub fn outcome(&self) -> &Result<Judgement<'model, 'formula>, ObserverError> {
        &self.outcome
    }
}

fn class_world(class: HistoricalClass) -> usize {
    match class {
        HistoricalClass::Z0 => 0,
        HistoricalClass::Z1 => 1,
        HistoricalClass::Z2 => 2,
        HistoricalClass::L0 => 3,
        HistoricalClass::L1 => 4,
        HistoricalClass::R0 => 5,
        HistoricalClass::R1 => 6,
        HistoricalClass::B => 7,
    }
}

fn evaluate_class<'model, 'formula>(
    class: HistoricalClass,
    access: &'model [bool],
    values: &'model [bool],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> Result<Judgement<'model, 'formula>, ObserverError> {
    let frame = match Frame::new(8, access, construction_limits) {
        Ok(frame) => frame,
        Err(error) => return Err(ObserverError::Frame(error)),
    };
    let model = match Model::new(frame, 2, values, construction_limits) {
        Ok(model) => model,
        Err(error) => return Err(ObserverError::Model(error)),
    };
    let formula = match Formula::new(2, nodes, construction_limits) {
        Ok(formula) => formula,
        Err(error) => return Err(ObserverError::Formula(error)),
    };
    let query = match model.query(formula, class_world(class)) {
        Ok(query) => query,
        Err(error) => return Err(ObserverError::Query(error)),
    };
    match query.evaluate(scratch, evaluation_limits) {
        Ok(judgement) => Ok(judgement),
        Err(refusal) => Err(ObserverError::Evaluation(refusal)),
    }
}

/// Evaluate once at the class read from this actual whole-owner observation.
///
/// Initializes caller-owned access and valuation buffers to the canonical
/// shared-policy tables. Each reached constructor and evaluator runs once,
/// stopping at its first error. Constructors retain separate work allowances;
/// evaluation has its own limits, distinct from the owner's invocation credit.
///
/// A successful judgement borrows the protected tables and caller formula.
/// Scratch is passed through without replay or restoration, including a written
/// prefix on work refusal and its untouched suffix. Every outcome retains the
/// actual observation and selected historical class. The native execution alone
/// supplies no universal native-to-generated correspondence or future coverage.
pub fn evaluate_observed<'view, 'model, 'formula>(
    view: Observation<'view>,
    access: &'model mut [bool; 64],
    values: &'model mut [bool; 16],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> SharedBoundsAnswer<'view, 'model, 'formula> {
    let class = view.historical_class();
    *access = ACCESS;
    *values = VALUES;
    let outcome = evaluate_class(
        class,
        access,
        values,
        nodes,
        scratch,
        construction_limits,
        evaluation_limits,
    );
    SharedBoundsAnswer {
        view,
        class,
        outcome,
    }
}

/// Observe this actual owner once and retain that loan through every outcome.
pub fn observe_evaluate<'view, 'model, 'formula>(
    owner: &'view SharedBounds,
    access: &'model mut [bool; 64],
    values: &'model mut [bool; 16],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> SharedBoundsAnswer<'view, 'model, 'formula> {
    evaluate_observed(
        owner.observe(),
        access,
        values,
        nodes,
        scratch,
        construction_limits,
        evaluation_limits,
    )
}
