//! Bounded expansion of immutable parameters beneath a reserved witness slot.

use super::{Quotation, Term, check::EncodingError, core};

/// Maximum nodes in a freshly substituted target.
///
/// Preflight counts duplicated replacements and refuses a larger target unbuilt.
pub const MAX_OUTPUT_NODES: usize = 193;
/// Maximum structural depth in a freshly substituted target, counting its root.
pub const MAX_OUTPUT_DEPTH: usize = 32;

/// The output budget exceeded before constructing the expanded tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// Complete target nodes, including duplicated replacements.
    Nodes,
    /// Structural depth, counting the root.
    Depth,
    /// Canonical encoded bytes, including lifted indices.
    Bytes,
}

/// A refused witness-preserving substitution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The original condition needs one witness and at most seven parameters.
    WitnessArity,
    /// The replacement context exceeds seven immutable parameters.
    ParameterArity,
    /// The substitution needs one replacement per original parameter.
    ReplacementCount,
    /// This replacement's retained arity differs from the replacement context.
    ReplacementArity(usize),
    /// Checked size or index arithmetic overflowed.
    Overflow,
    /// The output exceeds this implementation budget.
    Limit(Resource),
    /// The emitted bytes failed independent structural checking.
    Encoding(EncodingError),
}

#[derive(Clone, Copy)]
struct Size {
    nodes: usize,
    depth: usize,
    bytes: usize,
}

fn add(left: usize, right: usize) -> Result<usize, Error> {
    match left.checked_add(right) {
        Some(sum) => Ok(sum),
        None => Err(Error::Overflow),
    }
}

impl Size {
    fn literal(value: bool) -> Self {
        Self {
            nodes: 1,
            depth: 1,
            bytes: if value { 10 } else { 11 },
        }
    }

    fn parameter(index: usize) -> Result<Self, Error> {
        let wrappers = match index.checked_mul(7) {
            Some(cost) => cost,
            None => return Err(Error::Overflow),
        };
        let bytes = add(wrappers, 13)?;
        Self {
            nodes: 1,
            depth: 1,
            bytes,
        }
        .bounded()
    }

    fn branch(condition: Self, yes: Self, no: Self) -> Result<Self, Error> {
        let nodes = add(add(add(condition.nodes, yes.nodes)?, no.nodes)?, 1)?;
        // The pinned extractor does not elaborate the generic Ord::max model.
        let deepest = if condition.depth > yes.depth {
            condition.depth
        } else {
            yes.depth
        };
        let deepest = if deepest > no.depth {
            deepest
        } else {
            no.depth
        };
        let depth = add(deepest, 1)?;
        let bytes = add(add(add(condition.bytes, yes.bytes)?, no.bytes)?, 11)?;
        Self {
            nodes,
            depth,
            bytes,
        }
        .bounded()
    }

    fn bounded(self) -> Result<Self, Error> {
        if self.nodes > MAX_OUTPUT_NODES {
            return Err(Error::Limit(Resource::Nodes));
        }
        if self.depth > MAX_OUTPUT_DEPTH {
            return Err(Error::Limit(Resource::Depth));
        }
        if self.bytes > super::check::MAX_ENCODING_BYTES {
            return Err(Error::Limit(Resource::Bytes));
        }
        Ok(self)
    }
}

fn measure_shifted(lowered: &core::Term) -> Result<Size, Error> {
    match lowered {
        core::Term::Literal(value) => Ok(Size::literal(*value)),
        core::Term::Parameter(index) => Size::parameter(add(*index, 1)?),
        core::Term::Choose(condition, yes, no) => Size::branch(
            measure_shifted(condition)?,
            measure_shifted(yes)?,
            measure_shifted(no)?,
        ),
    }
}

fn measure_substituted(lowered: &core::Term, replacements: &[Size]) -> Result<Size, Error> {
    match lowered {
        core::Term::Literal(value) => Ok(Size::literal(*value)),
        core::Term::Parameter(0) => Size::parameter(0),
        core::Term::Parameter(index) => match replacements.get(*index - 1) {
            Some(size) => Ok(*size),
            None => Err(Error::ReplacementCount),
        },
        core::Term::Choose(condition, yes, no) => Size::branch(
            measure_substituted(condition, replacements)?,
            measure_substituted(yes, replacements)?,
            measure_substituted(no, replacements)?,
        ),
    }
}

fn shift(lowered: &core::Term) -> Result<core::Term, Error> {
    match lowered {
        core::Term::Literal(value) => Ok(core::Term::Literal(*value)),
        core::Term::Parameter(index) => Ok(core::Term::Parameter(add(*index, 1)?)),
        core::Term::Choose(condition, yes, no) => Ok(core::Term::Choose(
            Box::new(shift(condition)?),
            Box::new(shift(yes)?),
            Box::new(shift(no)?),
        )),
    }
}

fn expand(lowered: &core::Term, replacements: &[Term]) -> Result<core::Term, Error> {
    match lowered {
        core::Term::Literal(value) => Ok(core::Term::Literal(*value)),
        core::Term::Parameter(0) => Ok(core::Term::Parameter(0)),
        core::Term::Parameter(index) => match replacements.get(*index - 1) {
            Some(replacement) => shift(&replacement.body),
            None => Err(Error::ReplacementCount),
        },
        core::Term::Choose(condition, yes, no) => Ok(core::Term::Choose(
            Box::new(expand(condition, replacements)?),
            Box::new(expand(yes, replacements)?),
            Box::new(expand(no, replacements)?),
        )),
    }
}

fn emit(lowered: &core::Term, bytes: &mut Vec<u8>) {
    match lowered {
        core::Term::Literal(value) => bytes.extend_from_slice(if *value {
            b"(lit true)"
        } else {
            b"(lit false)"
        }),
        core::Term::Parameter(index) => {
            bytes.extend_from_slice(b"(param ");
            let mut remaining = *index;
            while remaining > 0 {
                bytes.extend_from_slice(b"(fsuc ");
                remaining -= 1;
            }
            bytes.extend_from_slice(b"fzero");
            remaining = *index;
            while remaining > 0 {
                bytes.push(b')');
                remaining -= 1;
            }
            bytes.push(b')');
        }
        core::Term::Choose(condition, yes, no) => {
            bytes.extend_from_slice(b"(branch ");
            emit(condition, bytes);
            bytes.push(b' ');
            emit(yes, bytes);
            bytes.push(b' ');
            emit(no, bytes);
            bytes.push(b')');
        }
    }
}

fn check_context(lowered: &Term, parameters: usize, replacements: &[Term]) -> Result<(), Error> {
    if parameters > 7 {
        return Err(Error::ParameterArity);
    }
    if lowered.arity == 0 || lowered.arity > 8 {
        return Err(Error::WitnessArity);
    }
    if replacements.len() != lowered.arity - 1 {
        return Err(Error::ReplacementCount);
    }
    let mut position = 0;
    let mut result = Ok(());
    while position < replacements.len() && result.is_ok() {
        if replacements[position].arity != parameters {
            result = Err(Error::ReplacementArity(position));
        }
        position += 1;
    }
    result
}

fn measure_replacements(replacements: &[Term]) -> Result<Vec<Size>, Error> {
    let mut sizes = Vec::with_capacity(replacements.len());
    let mut position = 0;
    let mut result = Ok(());
    // The pinned extractor requires fallible loops to return after the loop.
    while position < replacements.len() && result.is_ok() {
        match measure_shifted(&replacements[position].body) {
            Ok(size) => sizes.push(size),
            Err(error) => result = Err(error),
        }
        position += 1;
    }
    result?;
    Ok(sizes)
}

pub(crate) fn output_size(
    lowered: &Term,
    parameters: usize,
    replacements: &[Term],
) -> Result<(usize, usize), Error> {
    check_context(lowered, parameters, replacements)?;
    let sizes = measure_replacements(replacements)?;
    let size = measure_substituted(&lowered.body, &sizes)?;
    Ok((size.nodes, size.depth))
}

pub(crate) fn substitute(
    lowered: &Term,
    parameters: usize,
    replacements: &[Term],
) -> Result<Quotation, Error> {
    check_context(lowered, parameters, replacements)?;
    let sizes = measure_replacements(replacements)?;
    let size = measure_substituted(&lowered.body, &sizes)?;
    let body = expand(&lowered.body, replacements)?;
    let mut bytes = Vec::with_capacity(size.bytes);
    emit(&body, &mut bytes);
    match Quotation::new(
        Term {
            arity: parameters + 1,
            body,
        },
        bytes,
    ) {
        Ok(quotation) => Ok(quotation),
        Err(error) => Err(Error::Encoding(error)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_arithmetic_refuses_overflow_before_allocation() {
        assert_eq!(add(usize::MAX, 1), Err(Error::Overflow));
        assert_eq!(Size::parameter(usize::MAX).err(), Some(Error::Overflow));
        assert_eq!(Size::parameter(usize::MAX / 7).err(), Some(Error::Overflow));
        assert_eq!(
            measure_shifted(&core::Term::Parameter(usize::MAX)).err(),
            Some(Error::Overflow)
        );
        let leaf = Size::literal(true);
        for excessive in [
            Size {
                nodes: usize::MAX,
                ..leaf
            },
            Size {
                depth: usize::MAX,
                ..leaf
            },
            Size {
                bytes: usize::MAX,
                ..leaf
            },
        ] {
            assert_eq!(
                Size::branch(excessive, leaf, leaf).err(),
                Some(Error::Overflow)
            );
        }
    }

    #[test]
    fn each_budget_accepts_its_limit_and_refuses_one_more() {
        let limit = Size {
            nodes: MAX_OUTPUT_NODES,
            depth: MAX_OUTPUT_DEPTH,
            bytes: super::super::check::MAX_ENCODING_BYTES,
        };
        assert!(limit.bounded().is_ok());
        assert_eq!(
            Size {
                nodes: limit.nodes + 1,
                ..limit
            }
            .bounded()
            .err(),
            Some(Error::Limit(Resource::Nodes))
        );
        assert_eq!(
            Size {
                depth: limit.depth + 1,
                ..limit
            }
            .bounded()
            .err(),
            Some(Error::Limit(Resource::Depth))
        );
        assert_eq!(
            Size {
                bytes: limit.bytes + 1,
                ..limit
            }
            .bounded()
            .err(),
            Some(Error::Limit(Resource::Bytes))
        );
    }
}
