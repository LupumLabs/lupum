//! Exact local row weights. Construction charges are separate from Run::work.
//!
//! The caller supplies initialized cells. Only complete indexes are published;
//! refusal returns the same buffer and its committed, source-ordered prefix.

use super::{CheckedSource, Level, Node};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CountMode {
    Full,
    At(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeightError {
    Level,
    Capacity,
    Overflow,
    Resource,
    Invariant,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightWork {
    pub spent: usize,
    pub nodes: usize,
    pub captures: usize,
    pub reads: usize,
    pub additions: usize,
    pub writes: usize,
}

#[derive(Debug)]
pub struct LocalWeights<'s> {
    source: &'s CheckedSource,
    level: usize,
    mode: CountMode,
    cells: Vec<usize>,
    committed: usize,
    total: usize,
    work: WeightWork,
    remaining: usize,
}

#[derive(Debug)]
pub struct WeightRefusal {
    pub error: WeightError,
    pub cells: Vec<usize>,
    pub committed: usize,
    pub work: WeightWork,
    pub remaining: usize,
}

#[derive(Clone, Copy)]
enum WeightCharge {
    Node,
    Capture,
    Read,
    Add,
    Write,
}

struct WeightMeter {
    work: WeightWork,
    remaining: usize,
}

fn weight_tick(meter: &mut WeightMeter, charge: WeightCharge) -> Result<(), WeightError> {
    if meter.remaining == 0 {
        return Err(WeightError::Resource);
    }
    meter.remaining -= 1;
    meter.work.spent += 1;
    match charge {
        WeightCharge::Node => meter.work.nodes += 1,
        WeightCharge::Capture => meter.work.captures += 1,
        WeightCharge::Read => meter.work.reads += 1,
        WeightCharge::Add => meter.work.additions += 1,
        WeightCharge::Write => meter.work.writes += 1,
    }
    Ok(())
}

fn admits(mode: CountMode, release_value: usize) -> bool {
    match mode {
        CountMode::Full => true,
        CountMode::At(endpoint) => release_value <= endpoint,
    }
}

fn read_weight(
    cells: &Vec<usize>,
    committed: usize,
    child: usize,
    meter: &mut WeightMeter,
) -> Result<usize, WeightError> {
    weight_tick(meter, WeightCharge::Read)?;
    if child >= committed {
        return Err(WeightError::Invariant);
    }
    match cells.get(child) {
        Some(value) => Ok(*value),
        None => Err(WeightError::Invariant),
    }
}

fn add_weights(left: usize, right: usize, meter: &mut WeightMeter) -> Result<usize, WeightError> {
    weight_tick(meter, WeightCharge::Add)?;
    match left.checked_add(right) {
        Some(sum) => Ok(sum),
        None => Err(WeightError::Overflow),
    }
}

fn captured_weight(
    level: &Level,
    entries: &Vec<usize>,
    mode: CountMode,
    cells: &Vec<usize>,
    committed: usize,
    meter: &mut WeightMeter,
) -> Result<usize, WeightError> {
    let mut total = 0;
    let mut i = 0;
    loop {
        if i >= entries.len() {
            return Ok(total);
        }
        weight_tick(meter, WeightCharge::Capture)?;
        let capture = match level.captures.get(entries[i]) {
            Some(capture) => capture,
            None => return Err(WeightError::Invariant),
        };
        let value = if admits(mode, capture.release) {
            read_weight(cells, committed, capture.child, meter)?
        } else {
            0
        };
        total = add_weights(total, value, meter)?;
        i += 1;
    }
}

fn node_weight(
    level: &Level,
    node: &Node,
    mode: CountMode,
    cells: &Vec<usize>,
    committed: usize,
    meter: &mut WeightMeter,
) -> Result<usize, WeightError> {
    weight_tick(meter, WeightCharge::Node)?;
    match node {
        Node::Empty => Ok(0),
        Node::Emit {
            release: release_value,
            ..
        } => Ok(if admits(mode, *release_value) { 1 } else { 0 }),
        Node::Choice { left, right } => {
            let first = read_weight(cells, committed, *left, meter)?;
            let second = read_weight(cells, committed, *right, meter)?;
            add_weights(first, second, meter)
        }
        Node::Gate {
            release: release_value,
            child,
        } => {
            if admits(mode, *release_value) {
                read_weight(cells, committed, *child, meter)
            } else {
                Ok(0)
            }
        }
        Node::Captured { entries } => {
            captured_weight(level, entries, mode, cells, committed, meter)
        }
    }
}

fn build_weights(
    source: &CheckedSource,
    level_index: usize,
    mode: CountMode,
    cells: &mut Vec<usize>,
    committed: &mut usize,
    meter: &mut WeightMeter,
) -> Result<usize, WeightError> {
    weight_tick(meter, WeightCharge::Read)?;
    let level = match source.source.levels.get(level_index) {
        Some(level) => level,
        None => return Err(WeightError::Level),
    };
    if cells.len() < level.nodes.len() {
        return Err(WeightError::Capacity);
    }
    if level.base >= level.nodes.len() {
        return Err(WeightError::Invariant);
    }
    loop {
        if *committed >= level.nodes.len() {
            return read_weight(cells, *committed, level.base, meter);
        }
        let index = *committed;
        weight_tick(meter, WeightCharge::Read)?;
        let value = node_weight(level, &level.nodes[index], mode, cells, index, meter)?;
        weight_tick(meter, WeightCharge::Write)?;
        cells[index] = value;
        *committed += 1;
    }
}

/// Build all stored local-node weights, including unused nodes. Full mode ignores
/// releases; At masks each emit/gate/capture release against its exact endpoint.
/// Charges count the displayed structural operations, not allocator/CPU time.
/// Capacity is checked before node work. A failed node leaves prior cells valid;
/// arbitrary suffix cells remain private/unspecified. Initialization is separate.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn build_local<'s>(
    source: &'s CheckedSource,
    level: usize,
    mode: CountMode,
    mut cells: Vec<usize>,
    remaining: usize,
) -> Result<LocalWeights<'s>, WeightRefusal> {
    let mut meter = WeightMeter {
        work: WeightWork {
            spent: 0,
            nodes: 0,
            captures: 0,
            reads: 0,
            additions: 0,
            writes: 0,
        },
        remaining,
    };
    let mut committed = 0;
    match build_weights(source, level, mode, &mut cells, &mut committed, &mut meter) {
        Ok(total) => Ok(LocalWeights {
            source,
            level,
            mode,
            cells,
            committed,
            total,
            work: meter.work,
            remaining: meter.remaining,
        }),
        Err(error) => Err(WeightRefusal {
            error,
            cells,
            committed,
            work: meter.work,
            remaining: meter.remaining,
        }),
    }
}

/// Immutable data accessors do not debit a Run or repeat construction work.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn total(index: &LocalWeights<'_>) -> usize {
    index.total
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn weight_at(index: &LocalWeights<'_>, node: usize) -> Option<usize> {
    if node >= index.committed {
        return None;
    }
    match index.cells.get(node) {
        Some(value) => Some(*value),
        None => None,
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn retained_source<'s>(index: &LocalWeights<'s>) -> &'s CheckedSource {
    index.source
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn details(index: &LocalWeights<'_>) -> (usize, CountMode, usize, WeightWork, usize) {
    (
        index.level,
        index.mode,
        index.committed,
        index.work,
        index.remaining,
    )
}

#[cfg(test)]
#[path = "occurrence_shared_weights_tests.rs"]
mod tests;
