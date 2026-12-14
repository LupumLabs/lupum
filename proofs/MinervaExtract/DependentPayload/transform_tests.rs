use super::{Error, Refusal, transform};
use crate::{Clause, Index, Payload, Region, Seal, pack};

fn region(clauses: &[&[usize]]) -> Region {
    Region {
        clauses: clauses
            .iter()
            .map(|atoms| Clause {
                atoms: atoms.to_vec(),
            })
            .collect(),
    }
}

fn operands() -> (Index, Payload) {
    (
        Index {
            lower: region(&[&[1]]),
            extension: region(&[&[0], &[0]]),
        },
        Payload {
            input: region(&[&[1], &[]]),
            bits: vec![true, false, true],
        },
    )
}

fn refusal<T>(result: Result<T, Refusal>) -> Refusal {
    match result {
        Err(error) => error,
        Ok(_) => panic!("expected refusal"),
    }
}

const ENDS: [usize; 5] = [1, 3, 4, 6, 7];
const ATOMS: [usize; 7] = [1, 0, 1, 0, 0, 1, 0];
const BITS: [bool; 3] = [false, true, false];

#[test]
fn returns_actual_bounded_output_and_exact_work() {
    let (index, payload) = operands();
    let world = [true, false];
    let source = pack(&world, &index, &payload, &mut 11).unwrap();
    let mut ends = [99; 7];
    let mut atoms = [99; 9];
    let mut bits = [true; 5];
    let mut work = 23;
    let result = transform(&source, &mut ends, &mut atoms, &mut bits, &mut work).unwrap();
    assert_eq!(result.clause_ends(), ENDS);
    assert_eq!(result.atoms(), ATOMS);
    assert_eq!(result.bits(), BITS);
    assert!(std::ptr::eq(result.world(), world.as_slice()));
    assert!(std::ptr::eq(result.index(), &index));
    assert_eq!(result.tag(), Seal::UpperInput);
    assert_eq!(work, 4);
    assert_eq!(&ends[5..], [99; 2]);
    assert_eq!(&atoms[7..], [99; 2]);
    assert_eq!(&bits[3..], [true; 2]);
}

#[test]
fn every_insufficient_budget_preserves_the_actual_prefix_and_frame() {
    let (index, payload) = operands();
    let source = pack(&[true, true], &index, &payload, &mut 11).unwrap();
    for budget in 0..19 {
        let mut ends = [99; 7];
        let mut atoms = [99; 9];
        let mut bits = [true; 5];
        let mut work = budget;
        let error = refusal(transform(
            &source, &mut ends, &mut atoms, &mut bits, &mut work,
        ));
        assert_eq!(error.kind(), Error::WorkBudget);
        assert_eq!(work, 0);
        let written = error.written();
        assert_eq!(&ends[..written.clauses()], &ENDS[..written.clauses()]);
        assert_eq!(&atoms[..written.atoms()], &ATOMS[..written.atoms()]);
        assert_eq!(&bits[..written.bits()], &BITS[..written.bits()]);
        assert!(ends[written.clauses()..].iter().all(|x| *x == 99));
        assert!(atoms[written.atoms()..].iter().all(|x| *x == 99));
        assert!(bits[written.bits()..].iter().all(|x| *x));
    }
}

#[test]
fn atom_capacity_retains_an_unfinished_clause() {
    let (index, payload) = operands();
    let source = pack(&[true, true], &index, &payload, &mut 11).unwrap();
    let mut ends = [99; 5];
    let mut atoms = [99; 2];
    let mut bits = [true; 3];
    let mut work = 19;
    let error = refusal(transform(
        &source, &mut ends, &mut atoms, &mut bits, &mut work,
    ));
    assert_eq!(error.kind(), Error::AtomCapacity);
    assert_eq!(
        (
            error.written().clauses(),
            error.written().atoms(),
            error.written().bits()
        ),
        (1, 2, 0)
    );
    assert_eq!(ends, [1, 99, 99, 99, 99]);
    assert_eq!(atoms, [1, 0]);
    assert_eq!(bits, [true; 3]);
    assert_eq!(work, 12);
}

#[test]
fn clause_capacity_stops_before_copying_the_next_clause() {
    let (index, payload) = operands();
    let source = pack(&[true, true], &index, &payload, &mut 11).unwrap();
    let mut ends = [99; 1];
    let mut atoms = [99; 7];
    let mut bits = [true; 3];
    let mut work = 19;
    let error = refusal(transform(
        &source, &mut ends, &mut atoms, &mut bits, &mut work,
    ));
    assert_eq!(error.kind(), Error::ClauseCapacity);
    assert_eq!(ends, [1]);
    assert_eq!(atoms, [1, 99, 99, 99, 99, 99, 99]);
    assert_eq!(bits, [true; 3]);
    assert_eq!(work, 14);
}

#[test]
fn bit_capacity_preserves_completed_clauses_and_flipped_prefix() {
    let (index, payload) = operands();
    let source = pack(&[true, true], &index, &payload, &mut 11).unwrap();
    let mut ends = [99; 5];
    let mut atoms = [99; 7];
    let mut bits = [true; 1];
    let mut work = 19;
    let error = refusal(transform(
        &source, &mut ends, &mut atoms, &mut bits, &mut work,
    ));
    assert_eq!(error.kind(), Error::BitCapacity);
    assert_eq!(ends, ENDS);
    assert_eq!(atoms, ATOMS);
    assert_eq!(bits, [false]);
    assert_eq!(error.written().bits(), 1);
    assert_eq!(work, 2);
}

#[test]
fn empty_products_still_charge_the_outer_scan() {
    let index = Index {
        lower: region(&[]),
        extension: region(&[&[] as &[usize]; 20]),
    };
    let payload = Payload {
        input: region(&[]),
        bits: vec![],
    };
    let source = pack(&[], &index, &payload, &mut 22).unwrap();
    let mut work = 5;
    let error = refusal(transform(&source, &mut [], &mut [], &mut [], &mut work));
    assert_eq!(error.kind(), Error::WorkBudget);
    assert_eq!(
        (
            error.written().clauses(),
            error.written().atoms(),
            error.written().bits()
        ),
        (0, 0, 0)
    );
    assert_eq!(work, 0);
    let mut work = 22;
    let mut ends = [];
    let mut atoms = [];
    let mut bits = [];
    let result = transform(&source, &mut ends, &mut atoms, &mut bits, &mut work).unwrap();
    assert!(result.clause_ends().is_empty());
    assert_eq!(result.tag(), Seal::Empty);
    assert_eq!(work, 0);
}

#[test]
fn empty_clauses_retain_repeated_ends() {
    let index = Index {
        lower: region(&[&[]]),
        extension: region(&[&[], &[]]),
    };
    let payload = Payload {
        input: region(&[&[]]),
        bits: vec![false],
    };
    let source = pack(&[], &index, &payload, &mut 6).unwrap();
    let mut ends = [99; 3];
    let mut atoms = [];
    let mut bits = [false];
    let result = transform(&source, &mut ends, &mut atoms, &mut bits, &mut 8).unwrap();
    assert_eq!(result.clause_ends(), [0, 0, 0]);
    assert_eq!(result.bits(), [true]);
    assert_eq!(result.tag(), Seal::Lower);
}

#[test]
fn empty_extension_does_not_scan_input_rows() {
    let index = Index {
        lower: region(&[&[]]),
        extension: region(&[]),
    };
    let payload = Payload {
        input: region(&[&[0], &[0]]),
        bits: vec![true],
    };
    let source = pack(&[true], &index, &payload, &mut 7).unwrap();
    let mut ends = [99];
    let mut atoms = [];
    let mut bits = [true];
    let mut work = 4;
    let result = transform(&source, &mut ends, &mut atoms, &mut bits, &mut work).unwrap();
    assert_eq!(result.clause_ends(), [0]);
    assert_eq!(result.bits(), [false]);
    assert_eq!(work, 0);
}
