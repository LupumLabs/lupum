use super::{
    DenseError, DenseExclusion, DenseLayout, DenseReason, DenseRejection, DenseTable, preflight,
};
use crate::{Budget, Formula, LimitKind, Limits, Node, bound};

const fn length(table: DenseTable, expected: usize, actual: usize) -> Result<(), DenseRejection> {
    if actual != expected {
        return Err(DenseRejection::Length {
            table,
            expected,
            actual,
        });
    }
    Ok(())
}

const fn exclusion(
    dag: Formula<'_>,
    signature: usize,
    entry: Option<DenseExclusion>,
) -> Result<(), DenseRejection> {
    if let Some(entry) = entry {
        if entry.rank == 0 {
            return Err(DenseRejection::Rank { signature });
        }
        let node = entry.implication;
        if node >= dag.nodes().len() || !matches!(dag.nodes()[node], Node::Imp(_, _)) {
            return Err(DenseRejection::Implication { signature, node });
        }
    }
    Ok(())
}

const fn world(worlds: usize, assignment: usize, world: usize) -> Result<(), DenseRejection> {
    if world >= worlds {
        return Err(DenseRejection::World { assignment, world });
    }
    Ok(())
}

fn reason(worlds: usize, assignment: usize, entry: DenseReason) -> Result<(), DenseRejection> {
    match entry {
        DenseReason::Conclusion => Ok(()),
        DenseReason::InvalidLocal { world: at } | DenseReason::Excluded { world: at } => {
            world(worlds, assignment, at)
        }
        DenseReason::Nonpersistent { source, target } => {
            world(worlds, assignment, source)?;
            world(worlds, assignment, target)
        }
    }
}

fn exclusions(
    dag: Formula<'_>,
    entries: &[Option<DenseExclusion>],
    mut budget: Budget,
) -> Result<Budget, DenseError> {
    let mut signature = 0;
    while signature < entries.len() {
        budget = budget.spend()?;
        exclusion(dag, signature, entries[signature])?;
        signature += 1;
    }
    Ok(budget)
}

fn reasons(
    worlds: usize,
    entries: &[DenseReason],
    mut budget: Budget,
) -> Result<Budget, DenseError> {
    let mut assignment = 0;
    while assignment < entries.len() {
        budget = budget.spend()?;
        reason(worlds, assignment, entries[assignment])?;
        assignment += 1;
    }
    Ok(budget)
}

pub(super) fn certificate(
    layout: DenseLayout<'_, '_, '_>,
    excluded: &[Option<DenseExclusion>],
    cases: &[DenseReason],
    limits: Limits,
) -> Result<Budget, DenseError> {
    preflight(layout.subject(), limits)?;
    bound(excluded.len(), limits.cells, LimitKind::Cells)?;
    bound(cases.len(), limits.cells, LimitKind::Cells)?;
    length(DenseTable::Exclusions, layout.signatures(), excluded.len())?;
    length(DenseTable::Reasons, layout.cases(), cases.len())?;
    let budget = Budget {
        remaining: limits.work,
    };
    let budget = exclusions(layout.subject().query().formula(), excluded, budget)?;
    reasons(
        layout.subject().query().model().frame().worlds(),
        cases,
        budget,
    )
}
