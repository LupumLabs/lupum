use super::*;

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

fn index() -> Index {
    Index {
        lower: region(&[&[0]]),
        extension: region(&[&[]]),
    }
}

fn payload() -> Payload {
    Payload {
        input: region(&[&[]]),
        bits: vec![true, false, true],
    }
}

#[test]
fn pack_binds_actual_operands_and_charges_exact_work() {
    let world = [false];
    let index = index();
    let payload = payload();
    let mut remaining = 9;
    let record = pack(&world, &index, &payload, &mut remaining).unwrap();
    assert_eq!(record.tag(), Seal::UpperInput);
    assert!(std::ptr::eq(record.world(), world.as_slice()));
    assert!(std::ptr::eq(record.index(), &index));
    assert!(std::ptr::eq(record.payload(), &payload));
    assert_eq!(remaining, 3);
}

#[test]
fn future_repacking_changes_only_the_seal_and_scope() {
    let before = [false];
    let after = [true];
    let index = index();
    let payload = payload();
    let mut remaining = 12;
    let first = pack(&before, &index, &payload, &mut remaining).unwrap();
    let second = pack(&after, &index, first.payload(), &mut remaining).unwrap();
    assert_eq!(first.tag(), Seal::UpperInput);
    assert_eq!(second.tag(), Seal::Lower);
    assert!(std::ptr::eq(first.payload(), second.payload()));
    assert_eq!(remaining, 0);
}

#[test]
fn every_insufficient_budget_returns_its_actual_remainder() {
    let index = index();
    let payload = payload();
    for budget in 0..6 {
        let mut remaining = budget;
        assert_eq!(
            pack(&[false], &index, &payload, &mut remaining).unwrap_err(),
            PackError::WorkBudget
        );
        assert_eq!(remaining, 0);
    }
}

#[test]
fn semantic_refusal_retains_charges_and_payload_for_retry() {
    let index = index();
    let payload = Payload {
        input: region(&[]),
        bits: vec![true],
    };
    let mut remaining = 12;
    assert_eq!(
        pack(&[false], &index, &payload, &mut remaining).unwrap_err(),
        PackError::NotAdmitted
    );
    assert_eq!(remaining, 7);
    assert_eq!(
        pack(&[true], &index, &payload, &mut remaining)
            .unwrap()
            .tag(),
        Seal::Lower
    );
    assert_eq!(remaining, 2);
}

#[test]
fn hidden_invalid_names_are_checked_for_empty_payloads() {
    let index = Index {
        lower: region(&[&[]]),
        extension: region(&[&[0, 3]]),
    };
    let payload = Payload {
        input: region(&[]),
        bits: vec![],
    };
    let mut remaining = 10;
    assert_eq!(
        pack(&[false], &index, &payload, &mut remaining).unwrap_err(),
        PackError::Name { index: 3 }
    );
    assert_eq!(remaining, 5);
}

#[test]
fn duplicates_are_retained_and_charged() {
    let index = Index {
        lower: region(&[&[0, 0], &[0, 0]]),
        extension: region(&[]),
    };
    let payload = Payload {
        input: region(&[&[0, 0]]),
        bits: vec![],
    };
    let mut remaining = 11;
    let record = pack(&[true], &index, &payload, &mut remaining).unwrap();
    assert_eq!(record.tag(), Seal::Empty);
    assert_eq!(record.payload().input.clauses[0].atoms, vec![0, 0]);
    assert_eq!(remaining, 0);
}
