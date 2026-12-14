//! Proof-local positive constraints over a checked, immutable name table.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Relation {
    Undecided,
    Equal,
    Distinct,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorldError {
    NameBudget,
    Shape {
        row: usize,
    },
    Reflexivity {
        name: usize,
    },
    Symmetry {
        left: usize,
        right: usize,
    },
    Equality {
        left: usize,
        right: usize,
        column: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Equal { left: usize, right: usize },
    Distinct { left: usize, right: usize },
}

#[derive(Debug)]
pub struct Clause {
    pub atoms: Vec<Atom>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvaluationError {
    WorkBudget,
    Name { index: usize },
}

#[derive(Debug)]
pub struct World<'a> {
    rows: &'a [Vec<Relation>],
}

impl<'a> World<'a> {
    fn equal_rows(rows: &[Vec<Relation>], left: usize, right: usize) -> Result<(), WorldError> {
        let mut k = 0;
        while k < rows.len() {
            if rows[left][k] != rows[right][k] {
                return Err(WorldError::Equality {
                    left,
                    right,
                    column: k,
                });
            }
            k += 1;
        }
        Ok(())
    }

    fn check_row(rows: &[Vec<Relation>], i: usize) -> Result<(), WorldError> {
        if rows[i][i] != Relation::Equal {
            return Err(WorldError::Reflexivity { name: i });
        }
        let mut j = 0;
        while j < rows.len() {
            if rows[i][j] != rows[j][i] {
                return Err(WorldError::Symmetry { left: i, right: j });
            }
            if rows[i][j] == Relation::Equal {
                Self::equal_rows(rows, i, j)?;
            }
            j += 1;
        }
        Ok(())
    }

    fn check_shape(rows: &[Vec<Relation>]) -> Result<(), WorldError> {
        let mut i = 0;
        while i < rows.len() {
            if rows[i].len() != rows.len() {
                return Err(WorldError::Shape { row: i });
            }
            i += 1;
        }
        Ok(())
    }

    fn check_rows(rows: &[Vec<Relation>]) -> Result<(), WorldError> {
        let mut i = 0;
        while i < rows.len() {
            Self::check_row(rows, i)?;
            i += 1;
        }
        Ok(())
    }

    pub fn new(rows: &'a [Vec<Relation>], name_budget: usize) -> Result<Self, WorldError> {
        if rows.len() > name_budget {
            return Err(WorldError::NameBudget);
        }
        Self::check_shape(rows)?;
        Self::check_rows(rows)?;
        Ok(Self { rows })
    }

    fn atom(rows: &[Vec<Relation>], atom: Atom) -> Result<bool, EvaluationError> {
        let (left, right, expected) = match atom {
            Atom::Equal { left, right } => (left, right, Relation::Equal),
            Atom::Distinct { left, right } => (left, right, Relation::Distinct),
        };
        if left >= rows.len() {
            return Err(EvaluationError::Name { index: left });
        }
        if right >= rows.len() {
            return Err(EvaluationError::Name { index: right });
        }
        Ok(rows[left][right] == expected)
    }

    fn clause(
        rows: &[Vec<Relation>],
        atoms: &[Atom],
        mut remaining: usize,
    ) -> Result<(bool, usize), EvaluationError> {
        let mut enabled = true;
        let mut i = 0;
        while i < atoms.len() {
            if remaining == 0 {
                return Err(EvaluationError::WorkBudget);
            }
            remaining -= 1;
            let forced = Self::atom(rows, atoms[i])?;
            enabled &= forced;
            i += 1;
        }
        Ok((enabled, remaining))
    }

    /// Charge every clause and atom, including semantically redundant branches.
    pub fn evaluate(&self, clauses: &[Clause], remaining: usize) -> Result<bool, EvaluationError> {
        Self::guard(self.rows, clauses, remaining)
    }

    fn guard(
        rows: &[Vec<Relation>],
        clauses: &[Clause],
        mut remaining: usize,
    ) -> Result<bool, EvaluationError> {
        let mut enabled = false;
        let mut i = 0;
        while i < clauses.len() {
            if remaining == 0 {
                return Err(EvaluationError::WorkBudget);
            }
            remaining -= 1;
            let (forced, rest) = Self::clause(rows, &clauses[i].atoms, remaining)?;
            remaining = rest;
            enabled |= forced;
            i += 1;
        }
        Ok(enabled)
    }
}

#[cfg(test)]
#[path = "name_world_tests.rs"]
mod tests;
