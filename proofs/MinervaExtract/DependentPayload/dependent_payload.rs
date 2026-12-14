//! Proof-local, metered dependent payload operations.

pub mod collection;
pub mod continuation;
pub mod transform;

#[derive(Debug)]
pub struct Clause {
    pub atoms: Vec<usize>,
}

#[derive(Debug)]
pub struct Region {
    pub clauses: Vec<Clause>,
}

/// The upper coefficient is the union of these regions.
#[derive(Debug)]
pub struct Index {
    pub lower: Region,
    pub extension: Region,
}

#[derive(Debug)]
pub struct Payload {
    pub input: Region,
    pub bits: Vec<bool>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seal {
    Empty,
    Lower,
    UpperInput,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackError {
    WorkBudget,
    Name { index: usize },
    NotAdmitted,
}

#[derive(Debug)]
pub struct Record<'a> {
    world: &'a [bool],
    index: &'a Index,
    payload: &'a Payload,
    tag: Seal,
}

impl<'a> Record<'a> {
    pub fn world(&self) -> &'a [bool] {
        self.world
    }

    pub fn index(&self) -> &'a Index {
        self.index
    }

    pub fn payload(&self) -> &'a Payload {
        self.payload
    }

    pub fn tag(&self) -> Seal {
        self.tag
    }
}

fn charge(remaining: &mut usize) -> Result<(), PackError> {
    if *remaining == 0 {
        return Err(PackError::WorkBudget);
    }
    *remaining -= 1;
    Ok(())
}

fn clause(world: &[bool], atoms: &[usize], remaining: &mut usize) -> Result<bool, PackError> {
    let mut enabled = true;
    let mut position = 0;
    while position < atoms.len() {
        charge(remaining)?;
        let name = atoms[position];
        if name >= world.len() {
            return Err(PackError::Name { index: name });
        }
        enabled &= world[name];
        position += 1;
    }
    Ok(enabled)
}

fn evaluate(world: &[bool], region: &Region, remaining: &mut usize) -> Result<bool, PackError> {
    let mut enabled = false;
    let mut position = 0;
    while position < region.clauses.len() {
        charge(remaining)?;
        let forced = clause(world, &region.clauses[position].atoms, remaining)?;
        enabled |= forced;
        position += 1;
    }
    Ok(enabled)
}

/// Validate all operands before choosing a seal; each clause and atom is charged.
pub fn pack<'a>(
    world: &'a [bool],
    index: &'a Index,
    payload: &'a Payload,
    remaining: &mut usize,
) -> Result<Record<'a>, PackError> {
    charge(remaining)?;
    let lower = evaluate(world, &index.lower, remaining)?;
    let extension = evaluate(world, &index.extension, remaining)?;
    let input = evaluate(world, &payload.input, remaining)?;
    charge(remaining)?;
    let tag = if payload.bits.len() == 0 {
        Seal::Empty
    } else if lower {
        Seal::Lower
    } else if extension && input {
        Seal::UpperInput
    } else {
        return Err(PackError::NotAdmitted);
    };
    Ok(Record {
        world,
        index,
        payload,
        tag,
    })
}

#[cfg(test)]
#[path = "dependent_payload_tests.rs"]
mod tests;
