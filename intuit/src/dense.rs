//! Machine-sized spaces and coordinates for dense completion certificates.

use crate::{Budget, FrontierQuery, LimitKind, Limits, Node, Refusal, RowPrefix, bound};

mod access;
mod admit;
mod boundary;
mod certificate;
mod decode;
mod error;
mod exclusions;
mod locality;
mod production;
mod profile;
mod reconstruct;
mod saturation;
mod universal;
pub use access::{DenseAssignment, DenseSignature};
pub use boundary::{
    BoundaryConclusion, BoundaryError, BoundaryFormula, BoundaryLayout, BoundaryProof,
    BoundaryScratch,
};
pub use certificate::{DenseCertificate, DenseExclusion, DenseReason};
pub use decode::DenseValues;
pub use error::{DenseError, DenseRejection, DenseTable};
pub use exclusions::DenseExclusions;
pub use locality::DenseLocalValues;
pub use production::{DenseCaseOutcome, DenseCounterassignment, DenseCoverage};
pub use reconstruct::DenseRows;
pub use saturation::DenseSaturation;
pub use universal::{DenseClaim, DenseConclusion};

/// Exact row counts retaining the observation, formula, and selected world.
///
/// Storage admission establishes no certificate validity or logical result.
#[derive(Clone, Copy, Debug)]
pub struct DenseLayout<'r, 'm, 'f> {
    subject: FrontierQuery<'r, 'm, 'f>,
    implications: usize,
    pending_worlds: usize,
    signature_bits: usize,
    assignment_bits: usize,
    signatures: usize,
    cases: usize,
    sizing_work: usize,
}

impl<'r, 'm, 'f> DenseLayout<'r, 'm, 'f> {
    /// The exact subject whose dimensions were admitted.
    #[must_use]
    pub const fn subject(self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// All explicit implication occurrences, including unused DAG nodes.
    #[must_use]
    pub const fn implications(self) -> usize {
        self.implications
    }

    /// All observed rows without an exhaustion declaration.
    #[must_use]
    pub const fn pending_worlds(self) -> usize {
        self.pending_worlds
    }

    /// Atomic and explicit implication coordinates, `atoms + implications`.
    #[must_use]
    pub const fn signature_bits(self) -> usize {
        self.signature_bits
    }

    /// Pending-row implication coordinates, `pending_worlds * implications`.
    #[must_use]
    pub const fn assignment_bits(self) -> usize {
        self.assignment_bits
    }

    /// Exact raw signature slots, `2^(atoms + implications)`.
    #[must_use]
    pub const fn signatures(self) -> usize {
        self.signatures
    }

    /// Exact assignment slots, `2^(pending_worlds * implications)`.
    #[must_use]
    pub const fn cases(self) -> usize {
        self.cases
    }

    /// Node visits, row-header visits, and power doublings in this sizing call.
    ///
    /// This excludes certificate validation, materialization, and elapsed time.
    #[must_use]
    pub const fn sizing_work(self) -> usize {
        self.sizing_work
    }
}

impl<'r, 'm, 'f> FrontierQuery<'r, 'm, 'f> {
    /// Admit machine-sized signature and case tables without allocating.
    ///
    /// All formula nodes and observed row headers are visited in stored order.
    /// Shared operands retain their identity; repeated implication nodes retain
    /// distinct coordinates. Unused atoms and unreachable pending worlds count.
    ///
    /// One shared work allowance charges every visited node and row header, then
    /// every power doubling. Constant-time dimension and arithmetic checks carry
    /// no separate charge. Successful work is `nodes + worlds + signature_bits +
    /// assignment_bits`. Each power stops at the first exceeded cell limit or
    /// unrepresentable doubling; even a huge exponent needs at most `usize::BITS`
    /// iterations before refusal. Zero bits still require one table row.
    ///
    /// Per-call input limits are checked before scanning. `cells` bounds the
    /// existing accessibility, valuation, slots, and formula prefix separately,
    /// then each proposed dense table separately. Limits never bound their sum.
    ///
    /// # Errors
    /// Refuses dimension limits, exhausted sizing work, or unrepresentable bit or
    /// row counts. At a doubling, work admission precedes overflow and cell checks.
    /// Signature sizing precedes case sizing. No refusal grants a logical answer.
    pub fn dense_layout(self, limits: Limits) -> Result<DenseLayout<'r, 'm, 'f>, Refusal> {
        let subject = self;
        preflight(subject, limits)?;
        let dag = subject.query().formula();
        let recorded = subject.observation().reachability().rows();
        let budget = Budget {
            remaining: limits.work,
        };
        let (implications, budget) = count_implications(dag.nodes(), budget)?;
        let (pending_worlds, budget) = count_pending(recorded.prefixes(), budget)?;
        let (signature_bits, assignment_bits) =
            coordinates(dag.atoms(), implications, pending_worlds)?;
        let (signatures, budget) = power(signature_bits, limits.cells, budget)?;
        let (cases, budget) = power(assignment_bits, limits.cells, budget)?;
        Ok(DenseLayout {
            subject,
            implications,
            pending_worlds,
            signature_bits,
            assignment_bits,
            signatures,
            cases,
            sizing_work: limits.work - budget.remaining,
        })
    }
}

fn preflight(subject: FrontierQuery<'_, '_, '_>, limits: Limits) -> Result<(), Refusal> {
    let question = subject.query();
    let interpretation = question.model();
    let dag = question.formula();
    let recorded = subject.observation().reachability().rows();
    bound(recorded.worlds(), limits.worlds, LimitKind::Worlds)?;
    bound(dag.atoms(), limits.atoms, LimitKind::Atoms)?;
    bound(dag.nodes().len(), limits.nodes, LimitKind::Nodes)?;
    bound(
        interpretation.frame().accessibility().len(),
        limits.cells,
        LimitKind::Cells,
    )?;
    bound(
        interpretation.valuation().len(),
        limits.cells,
        LimitKind::Cells,
    )?;
    bound(recorded.entries().len(), limits.cells, LimitKind::Cells)?;
    bound(dag.nodes().len(), limits.cells, LimitKind::Cells)
}

fn count_implications(nodes: &[Node], mut budget: Budget) -> Result<(usize, Budget), Refusal> {
    let mut implications = 0;
    let mut node = 0;
    while node < nodes.len() {
        budget = budget.spend()?;
        if let Node::Imp(_, _) = nodes[node] {
            implications += 1;
        }
        node += 1;
    }
    Ok((implications, budget))
}

fn count_pending(prefixes: &[RowPrefix], mut budget: Budget) -> Result<(usize, Budget), Refusal> {
    let mut pending_worlds = 0;
    let mut world = 0;
    while world < prefixes.len() {
        budget = budget.spend()?;
        if !prefixes[world].exhausted {
            pending_worlds += 1;
        }
        world += 1;
    }
    Ok((pending_worlds, budget))
}

const fn coordinates(
    atoms: usize,
    implications: usize,
    pending_worlds: usize,
) -> Result<(usize, usize), Refusal> {
    let Some(signature_bits) = atoms.checked_add(implications) else {
        return Err(Refusal::Overflow);
    };
    let Some(assignment_bits) = pending_worlds.checked_mul(implications) else {
        return Err(Refusal::Overflow);
    };
    Ok((signature_bits, assignment_bits))
}

fn power(bits: usize, cells: usize, mut budget: Budget) -> Result<(usize, Budget), Refusal> {
    bound(1, cells, LimitKind::Cells)?;
    let mut rows: usize = 1;
    let mut bit = 0;
    while bit < bits {
        budget = budget.spend()?;
        let Some(next) = rows.checked_mul(2) else {
            return Err(Refusal::Overflow);
        };
        bound(next, cells, LimitKind::Cells)?;
        rows = next;
        bit += 1;
    }
    Ok((rows, budget))
}

#[cfg(test)]
mod tests;
