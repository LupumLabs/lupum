extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use crate::metis::{
    RankedCompletion, RankedGuard as Guard, RankedLimits, RankedNumeric as Numeric, RankedProgram,
    RankedResource, RankedRow, RankedStateError, RankedStep, RankedSyntax,
    RankedValidationError as Invalid,
};

struct Fixture {
    numeric: Vec<Numeric>,
    guards: Vec<Guard>,
    rows: Vec<RankedRow>,
    blockers: Vec<usize>,
}

impl Fixture {
    fn syntax(&self) -> RankedSyntax<'_> {
        RankedSyntax {
            numeric: &self.numeric,
            guards: &self.guards,
            rows: &self.rows,
            blockers: &self.blockers,
        }
    }

    fn limits(&self) -> RankedLimits {
        RankedLimits {
            coordinates: self.rows.len(),
            numeric: self.numeric.len(),
            guards: self.guards.len(),
            blockers: self.blockers.len(),
        }
    }

    fn program(&self) -> RankedProgram<'_> {
        RankedProgram::check(self.syntax(), self.limits()).unwrap()
    }

    fn refusal(&self) -> Invalid {
        RankedProgram::check(self.syntax(), self.limits()).unwrap_err()
    }
}

fn repaired(height: u64, bound: u64) -> Fixture {
    Fixture {
        numeric: vec![
            Numeric::Coordinate(2),
            Numeric::Constant(height),
            Numeric::Constant(0),
            Numeric::Coordinate(1),
            Numeric::Constant(0),
            Numeric::Coordinate(1),
            Numeric::Constant(height),
        ],
        guards: vec![
            Guard::Eq(3, 4),
            Guard::Eq(5, 6),
            Guard::Or(0, 1),
            Guard::Constant(true),
            Guard::Constant(true),
        ],
        rows: vec![
            RankedRow {
                height: bound,
                rank: 1,
                demand: 0,
                guard: 2,
                blockers_start: 0,
                blockers_len: 1,
            },
            RankedRow {
                height,
                rank: 0,
                demand: 1,
                guard: 3,
                blockers_start: 1,
                blockers_len: 0,
            },
            RankedRow {
                height: bound,
                rank: 0,
                demand: 2,
                guard: 4,
                blockers_start: 1,
                blockers_len: 0,
            },
        ],
        blockers: vec![1],
    }
}

#[test]
fn repaired_disabling_and_budgeted_resumption() {
    let fixture = repaired(2, 1);
    let mut execution = fixture.program().start(&[0, 0, 1]).unwrap();
    assert_eq!(
        execution.run(&[], 0).unwrap().completion,
        RankedCompletion::Unconfirmed
    );
    assert_eq!(execution.select(1), Ok(RankedStep::Raised));
    assert_eq!(execution.select(0), Ok(RankedStep::Unchanged));
    assert_eq!(execution.values(), &[0, 1, 1]);
    let prefix = execution.run(&[1, 0, usize::MAX], 1).unwrap();
    assert_eq!(prefix.selected, 1);
    assert_eq!(prefix.completion, RankedCompletion::Unconfirmed);
    assert_eq!(
        execution.run(&[0], 1).unwrap().completion,
        RankedCompletion::Complete
    );
    assert_eq!(execution.values(), &[1, 2, 1]);
    assert_eq!(
        execution.run(&[], 0).unwrap().completion,
        RankedCompletion::Complete
    );
}

#[test]
fn invalid_selection_preserves_and_reports_the_applied_prefix() {
    let fixture = repaired(2, 1);
    let mut execution = fixture.program().start(&[0, 0, 1]).unwrap();
    let error = execution.run(&[1, usize::MAX, 0], 3).unwrap_err();
    assert_eq!((error.coordinate, error.selected), (usize::MAX, 1));
    assert_eq!(execution.values(), &[0, 1, 1]);
    assert_eq!(execution.select(3).unwrap_err().selected, 0);
    assert_eq!(execution.values(), &[0, 1, 1]);
    assert_eq!(
        execution.run(&[1, 0], 2).unwrap().completion,
        RankedCompletion::Complete
    );
    let error = execution.run(&[0, 0, usize::MAX], 3).unwrap_err();
    assert_eq!(error.selected, 2);
    assert_eq!(execution.values(), &[1, 2, 1]);
}

#[test]
fn duplicate_blockers_preserve_meaning_and_count_as_supplied_edges() {
    let mut fixture = repaired(2, 1);
    fixture.blockers.push(1);
    fixture.rows[0].blockers_len = 2;
    fixture.rows[1].blockers_start = 2;
    fixture.rows[2].blockers_start = 2;
    let mut execution = fixture.program().start(&[0, 1, 1]).unwrap();
    assert_eq!(execution.select(0), Ok(RankedStep::Unchanged));
    assert_eq!(
        execution.run(&[1, 0], 2).unwrap().completion,
        RankedCompletion::Complete
    );
    let mut limits = fixture.limits();
    limits.blockers = 1;
    assert!(matches!(
        RankedProgram::check(fixture.syntax(), limits),
        Err(Invalid::Limit {
            resource: RankedResource::Blockers,
            supplied: 2,
            limit: 1
        })
    ));
}

#[test]
fn empty_domains_zero_heights_and_seed_validation() {
    let empty = Fixture {
        numeric: vec![],
        guards: vec![],
        rows: vec![],
        blockers: vec![],
    };
    let mut execution = empty.program().start(&[]).unwrap();
    assert_eq!(execution.completion(), RankedCompletion::Complete);
    assert!(execution.select(0).is_err());
    let fixture = repaired(0, 0);
    assert_eq!(
        fixture.program().start(&[]).unwrap_err(),
        RankedStateError::Length
    );
    assert_eq!(
        fixture.program().start(&[0, 0, 1]).unwrap_err(),
        RankedStateError::Bound(2)
    );
    let mut execution = fixture.program().start(&[0, 0, 0]).unwrap();
    for coordinate in 0..3 {
        assert_eq!(execution.select(coordinate), Ok(RankedStep::Unchanged));
    }
    assert_eq!(execution.completion(), RankedCompletion::Complete);
}

#[test]
fn limits_precede_malformed_input_and_each_component_is_charged() {
    let mut fixture = repaired(2, 1);
    fixture.numeric[0] = Numeric::Coordinate(usize::MAX);
    for resource in [
        RankedResource::Coordinates,
        RankedResource::Numeric,
        RankedResource::Guards,
        RankedResource::Blockers,
    ] {
        let mut limits = fixture.limits();
        match resource {
            RankedResource::Coordinates => limits.coordinates = 0,
            RankedResource::Numeric => limits.numeric = 0,
            RankedResource::Guards => limits.guards = 0,
            RankedResource::Blockers => limits.blockers = 0,
        }
        assert!(
            matches!(RankedProgram::check(fixture.syntax(), limits), Err(Invalid::Limit { resource: actual, .. }) if actual == resource)
        );
    }
}

#[test]
fn malformed_forests_and_global_blockers_are_refused() {
    let mut fixture = repaired(2, 1);
    fixture.numeric[0] = Numeric::Min(0, usize::MAX);
    assert_eq!(fixture.refusal(), Invalid::NumericOperand(0));
    fixture = repaired(2, 1);
    fixture.numeric[0] = Numeric::Coordinate(3);
    assert_eq!(fixture.refusal(), Invalid::Coordinate(0));
    fixture = repaired(2, 1);
    fixture.guards[0] = Guard::Not(0);
    assert_eq!(fixture.refusal(), Invalid::GuardOperand(0));
    fixture = repaired(2, 1);
    fixture.guards[0] = Guard::Le(usize::MAX, 4);
    assert_eq!(fixture.refusal(), Invalid::GuardNumeric(0));
    fixture = repaired(2, 1);
    fixture.rows[0].demand = usize::MAX;
    assert_eq!(fixture.refusal(), Invalid::Demand(0));
    fixture = repaired(2, 1);
    fixture.rows[0].guard = usize::MAX;
    assert_eq!(fixture.refusal(), Invalid::Guard(0));
    fixture = repaired(2, 1);
    fixture.rows[0].demand = 3;
    assert_eq!(fixture.refusal(), Invalid::SharedNumeric(3));
    fixture = repaired(2, 1);
    fixture.rows[0].guard = 0;
    assert_eq!(fixture.refusal(), Invalid::SharedGuard(0));
    fixture = repaired(2, 1);
    fixture.numeric.push(Numeric::Constant(0));
    assert_eq!(fixture.refusal(), Invalid::UnusedNumeric(7));
    fixture = repaired(2, 1);
    fixture.guards.push(Guard::Constant(false));
    assert_eq!(fixture.refusal(), Invalid::UnusedGuard(5));
    fixture = repaired(2, 1);
    fixture.rows[0].blockers_len = usize::MAX;
    assert_eq!(fixture.refusal(), Invalid::BlockerRange(0));
    fixture = repaired(2, 1);
    fixture.rows[1].blockers_len = usize::MAX;
    assert_eq!(fixture.refusal(), Invalid::BlockerRange(1));
    fixture = repaired(2, 1);
    fixture.rows[1].blockers_start = 0;
    assert_eq!(fixture.refusal(), Invalid::BlockerRange(1));
    fixture = repaired(2, 1);
    fixture.blockers.push(1);
    assert_eq!(fixture.refusal(), Invalid::BlockerRange(3));
    fixture = repaired(2, 1);
    fixture.blockers[0] = 3;
    assert_eq!(fixture.refusal(), Invalid::Blocker(0));
    fixture = repaired(2, 1);
    fixture.blockers[0] = 0;
    assert_eq!(fixture.refusal(), Invalid::Rank(0));
    fixture = repaired(2, 1);
    fixture.rows[1].rank = 1;
    assert_eq!(fixture.refusal(), Invalid::Rank(0));
}

proptest! {
    #[test]
    fn accepted_boolean_programs_obey_the_full_carrier_barrier(data: [u8; 24]) {
        let fixture = boolean_program(data);
        let program = fixture.program();
        let mut fixed = [false; 8];
        let mut steps = [[0usize; 3]; 8];
        for (state, state_steps) in steps.iter_mut().enumerate() {
            let values = boolean_values(state);
            fixed[state] = program.start(&values).unwrap().completion() == RankedCompletion::Complete;
            for (coordinate, next_slot) in state_steps.iter_mut().enumerate() {
                let mut execution = program.start(&values).unwrap();
                let _ = execution.select(coordinate).unwrap();
                let next = boolean_index(execution.values());
                prop_assert_eq!(state & !next, 0);
                prop_assert!((state ^ next) == 0 || (state ^ next) == 1 << coordinate);
                *next_slot = next;
            }
            prop_assert_eq!(fixed[state], state_steps.iter().all(|&next| next == state));
        }
        for (seed, seed_steps) in steps.iter().enumerate() {
            let mut execution = program.start(&boolean_values(seed)).unwrap();
            let completion = execution.run(&[0, 1, 2].repeat(4), 12).unwrap();
            prop_assert_eq!(completion.completion, RankedCompletion::Complete);
            let endpoint = boolean_index(execution.values());
            for (upper, &is_fixed) in fixed.iter().enumerate() {
                if is_fixed && seed & !upper == 0 {
                    prop_assert_eq!(endpoint & !upper, 0);
                    for &next in seed_steps { prop_assert_eq!(next & !upper, 0); }
                }
            }
        }
    }

    #[test]
    fn malformed_reference_and_range_mutations_never_escape_validation(kind in 0usize..8, value: usize) {
        let mut fixture = repaired(2, 1);
        match kind {
            0 => fixture.numeric[0] = Numeric::Coordinate(value),
            1 => fixture.numeric[0] = Numeric::Max(value, 1),
            2 => fixture.guards[2] = Guard::And(value, 1),
            3 => fixture.guards[0] = Guard::Eq(value, 4),
            4 => fixture.rows[0].demand = value,
            5 => fixture.rows[0].guard = value,
            6 => fixture.rows[0].blockers_len = value,
            _ => fixture.blockers[0] = value,
        }
        if let Ok(program) = RankedProgram::check(fixture.syntax(), fixture.limits()) {
            let mut execution = program.start(&[0, 0, 1]).unwrap();
            for coordinate in 0..3 { let _ = execution.select(coordinate).unwrap(); }
            let _ = execution.completion();
        }
    }

    #[test]
    fn parameterized_repair_matches_independent_steps_and_endpoint(
        height in 0u64..8, bound in 0u64..8, x in 0u64..8, y in 0u64..8, p in 0u64..8,
        word in prop::collection::vec(0usize..3, 0..40),
    ) {
        let fixture = repaired(height, bound);
        let seed = [x % (bound + 1), y % (height + 1), p % (bound + 1)];
        let mut execution = fixture.program().start(&seed).unwrap();
        let mut expected = seed;
        for coordinate in word {
            match coordinate {
                0 if expected[0] < expected[2] && (expected[1] == 0 || expected[1] == height) => expected[0] += 1,
                1 if expected[1] < height => expected[1] += 1,
                _ => {}
            }
            let _ = execution.select(coordinate).unwrap();
            prop_assert_eq!(execution.values(), &expected);
            prop_assert_eq!(execution.completion() == RankedCompletion::Complete, expected[0] >= expected[2] && expected[1] == height);
        }
        for _ in 0..=(height + bound) {
            for coordinate in 0..3 { let _ = execution.select(coordinate).unwrap(); }
        }
        prop_assert_eq!(execution.values(), &[seed[0].max(seed[2]), height, seed[2]]);
        prop_assert_eq!(execution.completion(), RankedCompletion::Complete);
    }

    #[test]
    fn saturated_arithmetic_matches_wider_naturals(left: u64, right: u64, cap: u64, height: u64) {
        let fixture = Fixture {
            numeric: vec![Numeric::Constant(left), Numeric::Constant(right), Numeric::SaturatedAdd(0, 1, cap)],
            guards: vec![Guard::Constant(false)],
            rows: vec![RankedRow { height, rank: 0, demand: 2, guard: 0, blockers_start: 0, blockers_len: 0 }],
            blockers: vec![],
        };
        let demand = (u128::from(left) + u128::from(right)).min(u128::from(cap)).min(u128::from(height));
        let demand = u64::try_from(demand).unwrap();
        let program = fixture.program();
        let mut terminal = program.start(&[demand]).unwrap();
        prop_assert_eq!(terminal.completion(), RankedCompletion::Complete);
        prop_assert_eq!(terminal.select(0).unwrap(), RankedStep::Unchanged);
        if demand > 0 {
            let mut execution = program.start(&[demand - 1]).unwrap();
            prop_assert_eq!(execution.completion(), RankedCompletion::Unconfirmed);
            prop_assert_eq!(execution.select(0).unwrap(), RankedStep::Raised);
            prop_assert_eq!(execution.values(), &[demand]);
        }
    }
}

fn boolean_values(state: usize) -> [u64; 3] {
    [
        u64::from(state & 1 != 0),
        u64::from(state & 2 != 0),
        u64::from(state & 4 != 0),
    ]
}

fn boolean_index(values: &[u64]) -> usize {
    usize::from(values[0] != 0)
        | (usize::from(values[1] != 0) << 1)
        | (usize::from(values[2] != 0) << 2)
}

fn boolean_program(data: [u8; 24]) -> Fixture {
    let mut fixture = Fixture {
        numeric: vec![],
        guards: vec![],
        rows: vec![],
        blockers: vec![],
    };
    for coordinate in 0..3 {
        let input = &data[coordinate * 8..coordinate * 8 + 8];
        let base = fixture.numeric.len();
        fixture.numeric.extend([
            Numeric::Coordinate(usize::from(input[0] % 3)),
            Numeric::Coordinate(usize::from(input[1] % 3)),
            match input[2] % 3 {
                0 => Numeric::Min(base, base + 1),
                1 => Numeric::Max(base, base + 1),
                _ => Numeric::SaturatedAdd(base, base + 1, 1),
            },
            Numeric::Coordinate(usize::from(input[3] % 3)),
            Numeric::Constant(u64::from(input[4] % 2)),
        ]);
        let guard = fixture.guards.len();
        fixture.guards.extend([
            Guard::Le(base + 3, base + 4),
            Guard::Not(guard),
            Guard::Constant(input[5].is_multiple_of(2)),
            if input[6].is_multiple_of(2) {
                Guard::And(guard + 1, guard + 2)
            } else {
                Guard::Or(guard + 1, guard + 2)
            },
        ]);
        let start = fixture.blockers.len();
        for blocker in 0..coordinate {
            if input[7] & (1 << blocker) != 0 {
                fixture.blockers.push(blocker);
            }
        }
        fixture.rows.push(RankedRow {
            height: 1,
            rank: u64::try_from(coordinate).unwrap(),
            demand: base + 2,
            guard: guard + 3,
            blockers_start: start,
            blockers_len: fixture.blockers.len() - start,
        });
    }
    fixture
}
