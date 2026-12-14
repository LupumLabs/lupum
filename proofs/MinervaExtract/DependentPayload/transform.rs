use super::{Index, Record, Region, Seal};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    WorkBudget,
    ClauseCapacity,
    AtomCapacity,
    BitCapacity,
}

/// Atoms may include an unfinished clause after refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Written {
    clauses: usize,
    atoms: usize,
    bits: usize,
}

impl Written {
    pub fn clauses(self) -> usize {
        self.clauses
    }

    pub fn atoms(self) -> usize {
        self.atoms
    }

    pub fn bits(self) -> usize {
        self.bits
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal {
    kind: Error,
    written: Written,
}

impl Refusal {
    pub fn kind(self) -> Error {
        self.kind
    }

    pub fn written(self) -> Written {
        self.written
    }
}

pub struct Transformed<'source, 'output> {
    world: &'source [bool],
    index: &'source Index,
    tag: Seal,
    ends: &'output [usize],
    atoms: &'output [usize],
    bits: &'output [bool],
    written: Written,
}

impl Transformed<'_, '_> {
    pub fn world(&self) -> &[bool] {
        self.world
    }

    pub fn index(&self) -> &Index {
        self.index
    }

    pub fn tag(&self) -> Seal {
        self.tag
    }

    /// Cumulative clause ends; equal adjacent ends represent empty clauses.
    pub fn clause_ends(&self) -> &[usize] {
        &self.ends[..self.written.clauses]
    }

    pub fn atoms(&self) -> &[usize] {
        &self.atoms[..self.written.atoms]
    }

    pub fn bits(&self) -> &[bool] {
        &self.bits[..self.written.bits]
    }
}

fn charge(remaining: &mut usize) -> Result<(), Error> {
    if *remaining == 0 {
        return Err(Error::WorkBudget);
    }
    *remaining -= 1;
    Ok(())
}

fn copy(
    source: &[usize],
    output: &mut [usize],
    used: &mut usize,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut position = 0;
    while position < source.len() {
        charge(remaining)?;
        if *used >= output.len() {
            return Err(Error::AtomCapacity);
        }
        output[*used] = source[position];
        *used += 1;
        position += 1;
    }
    Ok(())
}

fn emit(
    left: &[usize],
    right: &[usize],
    ends: &mut [usize],
    atoms: &mut [usize],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    charge(remaining)?;
    if written.clauses >= ends.len() {
        return Err(Error::ClauseCapacity);
    }
    copy(left, atoms, &mut written.atoms, remaining)?;
    copy(right, atoms, &mut written.atoms, remaining)?;
    ends[written.clauses] = written.atoms;
    written.clauses += 1;
    Ok(())
}

fn row(
    left: &[usize],
    right: &Region,
    ends: &mut [usize],
    atoms: &mut [usize],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    // Charge the outer loop even when the input region is empty.
    charge(remaining)?;
    let mut input = 0;
    while input < right.clauses.len() {
        emit(
            left,
            &right.clauses[input].atoms,
            ends,
            atoms,
            written,
            remaining,
        )?;
        input += 1;
    }
    Ok(())
}

fn lower(
    source: &Region,
    ends: &mut [usize],
    atoms: &mut [usize],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut lower = 0;
    while lower < source.clauses.len() {
        emit(
            &source.clauses[lower].atoms,
            &[],
            ends,
            atoms,
            written,
            remaining,
        )?;
        lower += 1;
    }
    Ok(())
}

fn product(
    left: &Region,
    right: &Region,
    ends: &mut [usize],
    atoms: &mut [usize],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut extension = 0;
    while extension < left.clauses.len() {
        row(
            &left.clauses[extension].atoms,
            right,
            ends,
            atoms,
            written,
            remaining,
        )?;
        extension += 1;
    }
    Ok(())
}

fn flip(
    source: &[bool],
    bits: &mut [bool],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut bit = 0;
    while bit < source.len() {
        charge(remaining)?;
        if written.bits >= bits.len() {
            return Err(Error::BitCapacity);
        }
        bits[written.bits] = !source[bit];
        written.bits += 1;
        bit += 1;
    }
    Ok(())
}

fn fill(
    source: &Record<'_>,
    ends: &mut [usize],
    atoms: &mut [usize],
    bits: &mut [bool],
    written: &mut Written,
    remaining: &mut usize,
) -> Result<(), Error> {
    charge(remaining)?;
    lower(&source.index.lower, ends, atoms, written, remaining)?;
    product(
        &source.index.extension,
        &source.payload.input,
        ends,
        atoms,
        written,
        remaining,
    )?;
    flip(&source.payload.bits, bits, written, remaining)?;
    charge(remaining)
}

/// Writes only prefixes; refusal retains them and the consumed work.
pub fn transform<'source, 'output>(
    source: &Record<'source>,
    ends: &'output mut [usize],
    atoms: &'output mut [usize],
    bits: &'output mut [bool],
    remaining: &mut usize,
) -> Result<Transformed<'source, 'output>, Refusal> {
    let mut written = Written {
        clauses: 0,
        atoms: 0,
        bits: 0,
    };
    match fill(source, ends, atoms, bits, &mut written, remaining) {
        Err(kind) => Err(Refusal { kind, written }),
        Ok(()) => Ok(Transformed {
            world: source.world,
            index: source.index,
            tag: source.tag,
            ends,
            atoms,
            bits,
            written,
        }),
    }
}

#[cfg(test)]
#[path = "transform_tests.rs"]
mod tests;
