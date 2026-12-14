//! One protected Bounds observation interpreted in a fixed finite Intuit model.

use super::bounds::{self, Bounds};
use super::release::borrowed::Borrowed;
use intuit::{Error, Formula, Frame, Judgement, Limits, Model, Node, Refusal};

/// The original typed payload from the first constructor or evaluator to fail.
/// Resource refusal carries no logical answer.
pub enum ObserverError {
    Frame(Error),
    Model(Error),
    Formula(Error),
    Query(Error),
    Evaluation(Refusal),
}

/// A complete outcome retaining the actual resource, index, model, and formula.
///
/// Later answer use keeps the whole-resource view live, including on refusal.
/// Its private fields and lack of Clone prevent constructing a detached wrapper.
/// A copied index or Intuit judgement is historical and supplies no authority.
pub struct BoundsAnswer<'view, 'model, 'formula> {
    view: &'view Bounds,
    index: u32,
    outcome: Result<Judgement<'model, 'formula>, ObserverError>,
}

impl<'view, 'model, 'formula> BoundsAnswer<'view, 'model, 'formula> {
    /// Borrow the actual whole resource retained by this answer.
    pub fn view(&self) -> &Bounds {
        self.view
    }

    /// Copy the historical index whose membership selected the query world.
    pub fn index(&self) -> u32 {
        self.index
    }

    /// Borrow the complete judgement or the original failure stage and payload.
    pub fn outcome(&self) -> &Result<Judgement<'model, 'formula>, ObserverError> {
        &self.outcome
    }
}

fn evaluate_bit<'model, 'formula>(
    bit: bool,
    access: &'model [bool],
    values: &'model [bool],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> Result<Judgement<'model, 'formula>, ObserverError> {
    let frame = match Frame::new(2, access, construction_limits) {
        Ok(frame) => frame,
        Err(error) => return Err(ObserverError::Frame(error)),
    };
    let model = match Model::new(frame, 1, values, construction_limits) {
        Ok(model) => model,
        Err(error) => return Err(ObserverError::Model(error)),
    };
    let formula = match Formula::new(1, nodes, construction_limits) {
        Ok(formula) => formula,
        Err(error) => return Err(ObserverError::Formula(error)),
    };
    let world = if bit { 1 } else { 0 };
    let query = match model.query(formula, world) {
        Ok(query) => query,
        Err(error) => return Err(ObserverError::Query(error)),
    };
    match query.evaluate(scratch, evaluation_limits) {
        Ok(judgement) => Ok(judgement),
        Err(refusal) => Err(ObserverError::Evaluation(refusal)),
    }
}

/// Evaluate once using membership read from this actual whole-resource view.
///
/// The helper initializes the canonical two-world accessibility and one-atom
/// valuation in caller-owned buffers before constructing the model. Membership
/// selects world 1 when present and world 0 when absent. These finite worlds do
/// not establish coverage of all possible native owner transitions.
///
/// Formula nodes remain caller-supplied and borrowed by a successful judgement.
/// Each constructor retains Intuit's separate construction limit accounting;
/// evaluation has its own limits. Scratch is passed through without replay or
/// restoration, including its written prefix on work refusal and untouched
/// suffix. Every outcome retains the actual resource view and requested index.
pub fn evaluate_observed<'view, 'model, 'formula>(
    view: &'view Bounds,
    index: u32,
    access: &'model mut [bool; 4],
    values: &'model mut [bool; 2],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> BoundsAnswer<'view, 'model, 'formula> {
    let bit = view.contains_index(index);
    *access = [true, true, false, true];
    *values = [false, true];
    let outcome = evaluate_bit(
        bit,
        access,
        values,
        nodes,
        scratch,
        construction_limits,
        evaluation_limits,
    );
    BoundsAnswer {
        view,
        index,
        outcome,
    }
}

/// Observe this owner once and delegate to the same protected-view evaluator.
/// Later answer use keeps the exclusive owner loan live on every outcome.
pub fn observe_evaluate<'view, 'resource, 'model, 'formula>(
    owner: &'view mut Borrowed<'resource, Bounds, ()>,
    index: u32,
    access: &'model mut [bool; 4],
    values: &'model mut [bool; 2],
    nodes: &'formula [Node],
    scratch: &mut [bool],
    construction_limits: Limits,
    evaluation_limits: Limits,
) -> BoundsAnswer<'view, 'model, 'formula> {
    evaluate_observed(
        bounds::observe(owner),
        index,
        access,
        values,
        nodes,
        scratch,
        construction_limits,
        evaluation_limits,
    )
}
