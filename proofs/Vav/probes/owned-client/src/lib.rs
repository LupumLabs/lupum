//! Cargo calls to canonical owned-program accessors, admission and Cartesian reindexing.

use vav::owned::{Body, Operation, Program, Pure};

pub fn arity_owned(program: Program) -> u8 {
    program.arity()
}

pub fn first_owned(program: Program) -> (Operation, Pure) {
    program.first()
}

pub fn then_owned(program: Program) -> (Operation, Body) {
    program.then()
}

/// Admit the production source before any executable owner is supplied.
pub fn admit_owned(source: vav::owned::Source) -> Result<Program, vav::owned::Error> {
    Program::admit(source)
}

/// Pull back Cartesian coordinates while retaining owned source binders.
pub fn reindex_owned(
    program: Program,
    arity: u8,
    replacements: &[Pure],
) -> Result<Program, vav::owned::ReindexError> {
    program.reindex(arity, replacements)
}

#[cfg(test)]
mod tests {
    use super::admit_owned;
    use vav::owned::{Argument, Body, Error, Invocation, Operation, Owner, Pure, Site, Source};

    fn source() -> Source {
        Source {
            arity: 1,
            first: Invocation {
                owner: Owner::Input,
                operation: Operation::Append,
                argument: Argument::Parameter(0),
            },
            then: Invocation {
                owner: Owner::AfterFirst,
                operation: Operation::RefuseAfterAppend,
                argument: Argument::CursorParity(Owner::AfterFirst),
            },
            result: Owner::AfterSecond,
            cursor: Owner::AfterSecond,
        }
    }

    #[test]
    fn admission_retains_the_actual_source_operations_and_bound_support() {
        let program = admit_owned(source()).unwrap();
        assert_eq!(program.arity(), 1);
        assert_eq!(program.first(), (Operation::Append, Pure::Parameter(0)));
        assert_eq!(
            program.then(),
            (Operation::RefuseAfterAppend, Body::CursorParity)
        );
    }

    #[test]
    fn admission_refuses_unavailable_owners_and_mismatched_support() {
        let base = source();
        let mut candidate = base;
        candidate.then.owner = Owner::Input;
        assert_eq!(admit_owned(candidate), Err(Error::Owner(Site::Then)));
        candidate = base;
        candidate.then.argument = Argument::CursorParity(Owner::AfterSecond);
        assert_eq!(admit_owned(candidate), Err(Error::Support(Site::Then)));
        candidate = base;
        candidate.cursor = Owner::AfterFirst;
        assert_eq!(admit_owned(candidate), Err(Error::Support(Site::Return)));
        candidate = base;
        candidate.first.argument = Argument::Parameter(1);
        assert_eq!(admit_owned(candidate), Err(Error::Parameter(Site::First)));
    }
}

#[cfg(test)]
mod reindex_tests {
    use super::{admit_owned, reindex_owned};
    use vav::owned::{Argument, Body, Invocation, Operation, Owner, Pure, ReindexError, Source};

    fn source(arity: u8, argument: Argument) -> Source {
        Source {
            arity,
            first: Invocation {
                owner: Owner::Input,
                operation: Operation::FaultAfterAppend,
                argument,
            },
            then: Invocation {
                owner: Owner::AfterFirst,
                operation: Operation::RefuseAfterAppend,
                argument: Argument::CursorParity(Owner::AfterFirst),
            },
            result: Owner::AfterSecond,
            cursor: Owner::AfterSecond,
        }
    }

    #[test]
    fn cartesian_replacement_preserves_operations_and_return_support_syntax() {
        let input = admit_owned(source(1, Argument::Parameter(0))).unwrap();
        let mapped = reindex_owned(input, 0, &[Pure::Constant(true)]).unwrap();
        assert_eq!(mapped.arity(), 0);
        assert_eq!(
            mapped.first(),
            (Operation::FaultAfterAppend, Pure::Constant(true))
        );
        assert_eq!(
            mapped.then(),
            (Operation::RefuseAfterAppend, Body::CursorParity)
        );

        let mut pure_source = source(2, Argument::Constant(false));
        pure_source.then.argument = Argument::Parameter(1);
        let pure_input = admit_owned(pure_source).unwrap();
        let pure_mapped =
            reindex_owned(pure_input, 1, &[Pure::Constant(false), Pure::Parameter(0)]).unwrap();
        assert_eq!(pure_mapped.arity(), 1);
        assert_eq!(
            pure_mapped.first(),
            (Operation::FaultAfterAppend, Pure::Constant(false))
        );
        assert_eq!(
            pure_mapped.then(),
            (Operation::RefuseAfterAppend, Body::Pure(Pure::Parameter(0)))
        );
    }

    #[test]
    fn every_unused_replacement_is_checked_before_substitution() {
        let input = admit_owned(source(2, Argument::Parameter(0))).unwrap();
        assert_eq!(
            reindex_owned(input, 1, &[Pure::Parameter(0), Pure::Parameter(1)]),
            Err(ReindexError::Parameter(1))
        );
        let unused = admit_owned(source(1, Argument::Constant(false))).unwrap();
        assert_eq!(
            reindex_owned(unused, 1, &[Pure::Parameter(1)]),
            Err(ReindexError::Parameter(0))
        );
    }

    #[test]
    fn arity_refusals_and_the_empty_context_are_explicit() {
        let input = admit_owned(source(1, Argument::Parameter(0))).unwrap();
        assert_eq!(
            reindex_owned(input, 9, &[Pure::Constant(false)]),
            Err(ReindexError::SourceArity)
        );
        assert_eq!(reindex_owned(input, 1, &[]), Err(ReindexError::TargetArity));
        let empty = admit_owned(source(0, Argument::Constant(false))).unwrap();
        assert_eq!(reindex_owned(empty, 0, &[]), Ok(empty));
    }

    #[test]
    fn two_actual_returns_preserve_the_intermediate_cartesian_context() {
        let input = admit_owned(source(2, Argument::Parameter(1))).unwrap();
        let first = reindex_owned(input, 1, &[Pure::Parameter(0), Pure::Parameter(0)]).unwrap();
        assert_eq!(first.arity(), 1);
        assert_eq!(
            first.first(),
            (Operation::FaultAfterAppend, Pure::Parameter(0))
        );
        let second = reindex_owned(first, 0, &[Pure::Constant(true)]).unwrap();
        assert_eq!(second.arity(), 0);
        assert_eq!(
            second.first(),
            (Operation::FaultAfterAppend, Pure::Constant(true))
        );
        assert_eq!(second.then(), first.then());
    }
}
