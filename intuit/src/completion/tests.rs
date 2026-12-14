extern crate std;

use std::{collections::BTreeSet, vec, vec::Vec};

use proptest::prelude::*;

use crate::{
    Claim, Completion, Error, Formula, LimitKind, Limits, Node, Presentation, Refusal, Rejection,
    RowPrefix, Rows, Truth,
};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 2,
    nodes: 8,
    cells: 128,
    work: 100_000,
};

#[derive(Debug)]
struct Input {
    rows: Vec<Vec<Option<usize>>>,
    prefixes: Vec<RowPrefix>,
    entries: Vec<Option<usize>>,
    atoms: usize,
    values: Vec<bool>,
}

impl Input {
    fn new(
        rows: Vec<Vec<Option<usize>>>,
        closed: &[bool],
        atoms: usize,
        values: Vec<bool>,
    ) -> Self {
        let mut entries = Vec::new();
        let prefixes = rows
            .iter()
            .zip(closed)
            .map(|(row, &exhausted)| {
                entries.extend_from_slice(row);
                RowPrefix {
                    end: entries.len(),
                    exhausted,
                }
            })
            .collect();
        Self {
            rows,
            prefixes,
            entries,
            atoms,
            values,
        }
    }

    fn present<'a>(&'a self, storage: &'a mut [bool]) -> Presentation<'a, 'a> {
        Rows::new(&self.prefixes, &self.entries, LIMITS)
            .unwrap()
            .reachability(storage, LIMITS)
            .unwrap()
            .with_valuation(self.atoms, &self.values, LIMITS)
            .unwrap()
    }

    fn edges(&self, world: usize) -> BTreeSet<usize> {
        self.rows[world].iter().flatten().copied().collect()
    }
}

fn admissible(observed: &Input, candidate: &Input, embedding: &[usize]) -> bool {
    if observed.atoms != candidate.atoms
        || embedding.len() != observed.rows.len()
        || embedding.iter().any(|&w| w >= candidate.rows.len())
        || embedding.iter().collect::<BTreeSet<_>>().len() != embedding.len()
    {
        return false;
    }
    (0..observed.rows.len()).all(|world| {
        let mapped = embedding[world];
        let values_match = (0..observed.atoms).all(|atom| {
            observed.values[world * observed.atoms + atom]
                == candidate.values[mapped * candidate.atoms + atom]
        });
        let expected: BTreeSet<_> = observed
            .edges(world)
            .iter()
            .map(|&v| embedding[v])
            .collect();
        let actual = candidate.edges(mapped);
        values_match
            && expected.is_subset(&actual)
            && (!observed.prefixes[world].exhausted || expected == actual)
    })
}

fn accepted_work(observed: &Input, candidate: &Input, embedding: &[usize]) -> usize {
    let known = embedding.len();
    let edges_work: usize = embedding
        .iter()
        .enumerate()
        .map(|(world, &mapped)| {
            let before = &observed.rows[world];
            let after = &candidate.rows[mapped];
            before.len()
                + before.iter().flatten().count() * after.len()
                + if observed.prefixes[world].exhausted {
                    after.len() + after.iter().flatten().count() * before.len()
                } else {
                    0
                }
        })
        .sum();
    2 * known + known * known.saturating_sub(1) / 2 + known * observed.atoms + edges_work
}

fn input(worlds: usize) -> impl Strategy<Value = Input> {
    (
        prop::collection::vec(
            prop::collection::vec(prop::option::of(0..worlds.max(1)), 0..5),
            worlds,
        ),
        prop::collection::vec(any::<bool>(), worlds),
        0usize..3,
        prop::collection::vec(any::<bool>(), worlds * 2),
    )
        .prop_map(|(rows, closed, atoms, seed)| {
            // Independent graph traversal closes seed truth upward.
            let mut values = vec![false; rows.len() * atoms];
            for source in 0..rows.len() {
                for atom in 0..atoms {
                    if seed[source * 2 + atom] {
                        let mut visited = vec![false; rows.len()];
                        let mut pending = vec![source];
                        while let Some(world) = pending.pop() {
                            if !visited[world] {
                                visited[world] = true;
                                values[world * atoms + atom] = true;
                                pending.extend(rows[world].iter().flatten().copied());
                            }
                        }
                    }
                }
            }
            Input::new(rows, &closed, atoms, values)
        })
}

proptest! {
    #[test]
    fn acceptance_matches_extensional_completion_contract(
        (observed, candidate, embedding) in (0usize..5, 0usize..6).prop_flat_map(|(known, worlds)|
            (input(known), input(worlds), prop::collection::vec(0..worlds + 2, 0..known + 2)))
    ) {
        let mut before = vec![false; observed.rows.len().pow(2)];
        let mut after = vec![false; candidate.rows.len().pow(2)];
        let result = Completion::new(observed.present(&mut before), candidate.present(&mut after), &embedding, LIMITS);
        prop_assert_eq!(result.is_ok(), admissible(&observed, &candidate, &embedding));
        if let Err(error) = result { prop_assert!(matches!(error, Error::Rejected(_))); }
    }

    #[test]
    fn embedded_extensions_accept_exact_work_and_retain_inputs(
        data in (0usize..6).prop_flat_map(input), offset in 0usize..8
    ) {
        let worlds = data.rows.len() + 1;
        let embedding: Vec<_> = (0..data.rows.len()).map(|w| (w + offset) % worlds).collect();
        let anonymous = (data.rows.len() + offset) % worlds;
        let mut rows = vec![vec![]; worlds];
        let mut values = vec![true; worlds * data.atoms];
        for (world, &mapped) in embedding.iter().enumerate() {
            rows[mapped] = data.rows[world].iter().map(|entry| entry.map(|v| embedding[v])).collect();
            rows[mapped].push(None);
            if !data.prefixes[world].exhausted {
                rows[mapped].push(Some(anonymous));
            }
            for atom in 0..data.atoms {
                values[mapped * data.atoms + atom] = data.values[world * data.atoms + atom];
            }
        }
        let candidate = Input::new(rows, &vec![false; worlds], data.atoms, values);
        let mut storage = vec![false; data.rows.len().pow(2)];
        let mut after = vec![false; worlds.pow(2)];
        let observed = data.present(&mut storage);
        let proposed = candidate.present(&mut after);
        let work = accepted_work(&data, &candidate, &embedding);
        prop_assert!(admissible(&data, &candidate, &embedding));
        let completion = Completion::new(observed, proposed, &embedding, Limits { work, ..LIMITS }).unwrap();
        prop_assert!(core::ptr::eq(completion.embedding(), embedding.as_slice()));
        prop_assert!(core::ptr::eq(completion.observation().reachability().rows().entries(), data.entries.as_slice()));
        if work > 0 {
            prop_assert_eq!(Completion::new(observed, proposed, &embedding, Limits { work: work - 1, ..LIMITS }).unwrap_err(), Error::Refused(Refusal::Budget(LimitKind::Work)));
        }
    }
}

#[test]
fn closed_root_with_pending_future_admits_delayed_truth() {
    let observed = Input::new(
        vec![vec![None, Some(1), Some(1)], vec![]],
        &[true, false],
        1,
        vec![false, false],
    );
    let candidate = Input::new(
        vec![vec![Some(1)], vec![Some(2)], vec![]],
        &[false; 3],
        1,
        vec![false, false, true],
    );
    let mut before = [false; 4];
    let mut after = [false; 9];
    let observation = observed.present(&mut before);
    let proposal = candidate.present(&mut after);
    let completion = Completion::new(observation, proposal, &[0, 1], LIMITS).unwrap();
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    let query = completion.query(formula, 0).unwrap();
    assert_eq!(query.required_cells(), 3);
    let mut scratch = [false, false, false, true];
    for claim in [Claim::Forced, Claim::NegationForced] {
        let refutation = query.refute(claim, &mut scratch, LIMITS).unwrap().unwrap();
        assert_eq!(refutation.claim(), claim);
        assert_eq!(refutation.subject().world(), 0);
        assert_eq!(refutation.judgement().truth(), Truth::Neither);
        assert_eq!(refutation.subject().completion().embedding(), [0, 1]);
        assert!(core::ptr::eq(
            refutation.judgement().query().model().valuation(),
            candidate.values.as_slice()
        ));
        assert!(scratch[3]);
    }
    assert!(
        query
            .refute(Claim::NotForced, &mut scratch, LIMITS)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        query
            .refute(Claim::Forced, &mut scratch, Limits { work: 0, ..LIMITS })
            .unwrap_err(),
        Refusal::Budget(LimitKind::Work)
    );
    assert!(scratch[3]);
    assert_eq!(
        completion.query(formula, 2).unwrap_err(),
        Error::Rejected(Rejection::World { world: 2 })
    );
}

#[test]
fn known_mapping_is_used_for_queries_and_false_atoms_stay_fixed() {
    let observed = Input::new(vec![vec![]], &[false], 2, vec![true, false]);
    let candidate = Input::new(
        vec![vec![Some(1)], vec![]],
        &[true; 2],
        2,
        vec![false, false, true, false],
    );
    let mut before = [false];
    let mut after = [false; 4];
    let observation = observed.present(&mut before);
    let proposal = candidate.present(&mut after);
    let completion = Completion::new(observation, proposal, &[1], LIMITS).unwrap();
    let query = completion
        .query(Formula::new(2, &[Node::Atom(0)], LIMITS).unwrap(), 0)
        .unwrap();
    assert_eq!(query.candidate_query().world(), 1);
    let refutation = query
        .refute(Claim::NotForced, &mut [false; 2], LIMITS)
        .unwrap()
        .unwrap();
    assert_eq!(refutation.subject().world(), 0);
    assert_eq!(refutation.judgement().truth(), Truth::Forced);
    let changed = Input::new(vec![vec![]], &[false], 2, vec![true, true]);
    let mut changed_frame = [false];
    assert_eq!(
        Completion::new(
            observation,
            changed.present(&mut changed_frame),
            &[0],
            LIMITS
        )
        .unwrap_err(),
        Error::Rejected(Rejection::AtomAgreement { world: 0, atom: 1 })
    );
}

#[test]
fn closed_rows_compare_immediate_edges_even_when_reachability_agrees() {
    let observed = Input::new(vec![vec![]], &[true], 0, vec![]);
    let candidate = Input::new(vec![vec![Some(0)]], &[true], 0, vec![]);
    let mut before = [false];
    let mut after = [false];
    let observation = observed.present(&mut before);
    let proposal = candidate.present(&mut after);
    assert_eq!(
        observation.model().frame().accessibility(),
        proposal.model().frame().accessibility()
    );
    assert_eq!(
        Completion::new(observation, proposal, &[0], LIMITS).unwrap_err(),
        Error::Rejected(Rejection::ClosedStep {
            world: 0,
            target: 0
        })
    );
    assert_eq!(
        Completion::new(proposal, observation, &[0], LIMITS).unwrap_err(),
        Error::Rejected(Rejection::MissingStep {
            source: 0,
            target: 0
        })
    );
    let anonymous = Input::new(vec![vec![Some(1)], vec![]], &[false; 2], 0, vec![]);
    let mut storage = [false; 4];
    assert_eq!(
        Completion::new(observation, anonymous.present(&mut storage), &[0], LIMITS).unwrap_err(),
        Error::Rejected(Rejection::ClosedStep {
            world: 0,
            target: 1
        })
    );
}

#[test]
fn mapped_rows_charge_exact_work_with_different_slot_layouts() {
    let observed = Input::new(
        vec![vec![Some(1), None, Some(1)], vec![]],
        &[true, false],
        1,
        vec![false, false],
    );
    let candidate = Input::new(
        vec![
            vec![Some(1), None],
            vec![],
            vec![Some(0), Some(0), None, Some(0)],
        ],
        &[false; 3],
        1,
        vec![false, true, false],
    );
    let embedding = [2, 0];
    let work = accepted_work(&observed, &candidate, &embedding);
    assert_eq!(work, 31);
    let mut before = [false; 4];
    let mut after = [false; 9];
    let observation = observed.present(&mut before);
    let proposal = candidate.present(&mut after);
    assert!(Completion::new(observation, proposal, &embedding, Limits { work, ..LIMITS }).is_ok());
    assert_eq!(
        Completion::new(
            observation,
            proposal,
            &embedding,
            Limits {
                work: work - 1,
                ..LIMITS
            }
        )
        .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Work))
    );
}

#[test]
fn a_longer_path_cannot_replace_a_recorded_immediate_edge() {
    let observed = Input::new(vec![vec![Some(1)], vec![]], &[false; 2], 0, vec![]);
    let candidate = Input::new(
        vec![vec![Some(2)], vec![], vec![Some(1)]],
        &[false; 3],
        0,
        vec![],
    );
    let mut before = [false; 4];
    let mut after = [false; 9];
    let observation = observed.present(&mut before);
    let proposal = candidate.present(&mut after);
    assert_eq!(observation.model().frame().accessible(0, 1), Some(true));
    assert_eq!(proposal.model().frame().accessible(0, 1), Some(true));
    assert_eq!(
        Completion::new(observation, proposal, &[0, 1], LIMITS).unwrap_err(),
        Error::Rejected(Rejection::MissingStep {
            source: 0,
            target: 1
        })
    );
}

#[test]
fn invalid_embeddings_are_structural_failures() {
    let input = Input::new(vec![vec![], vec![]], &[false; 2], 0, vec![]);
    let mut storage = [false; 4];
    let observation = input.present(&mut storage);
    for (mapping, error) in [
        (
            &[0][..],
            Rejection::EmbeddingLength {
                expected: 2,
                actual: 1,
            },
        ),
        (
            &[0, usize::MAX][..],
            Rejection::EmbeddingTarget {
                world: 1,
                target: usize::MAX,
            },
        ),
        (
            &[1, 1][..],
            Rejection::EmbeddingAlias {
                first: 0,
                second: 1,
            },
        ),
    ] {
        assert_eq!(
            Completion::new(observation, observation, mapping, LIMITS).unwrap_err(),
            Error::Rejected(error)
        );
    }
}

#[test]
fn all_three_truth_classes_refute_the_right_universals() {
    let cases = [
        ([true, true], Truth::Forced, [false, true, true]),
        ([false, true], Truth::Neither, [true, false, true]),
        ([false, false], Truth::NegationForced, [true, false, false]),
    ];
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    for (values, truth, expected) in cases {
        let data = Input::new(vec![vec![Some(1)], vec![]], &[true; 2], 1, values.to_vec());
        let mut storage = [false; 4];
        let observation = data.present(&mut storage);
        let query = Completion::new(observation, observation, &[0, 1], LIMITS)
            .unwrap()
            .query(formula, 0)
            .unwrap();
        for (claim, refutes) in [Claim::Forced, Claim::NotForced, Claim::NegationForced]
            .into_iter()
            .zip(expected)
        {
            let result = query.refute(claim, &mut [false; 2], LIMITS).unwrap();
            assert_eq!(result.is_some(), refutes);
            if let Some(refutation) = result {
                assert_eq!(refutation.judgement().truth(), truth);
            }
        }
        assert_eq!(
            query.refute(Claim::Forced, &mut [], LIMITS).unwrap_err(),
            Refusal::Storage {
                required: 2,
                available: 0
            }
        );
    }
}

#[test]
fn empty_observation_has_no_query_and_capacity_checks_cover_retained_inputs() {
    let empty = Input::new(vec![], &[], 0, vec![]);
    let candidate = Input::new(vec![vec![None; 100]], &[false], 0, vec![]);
    let mut empty_storage = [];
    let mut candidate_storage = [false];
    let observation = empty.present(&mut empty_storage);
    let proposal = candidate.present(&mut candidate_storage);
    let completion =
        Completion::new(observation, proposal, &[], Limits { work: 0, ..LIMITS }).unwrap();
    let formula = Formula::new(0, &[Node::Bottom], LIMITS).unwrap();
    assert_eq!(
        completion.query(formula, 0).unwrap_err(),
        Error::Rejected(Rejection::World { world: 0 })
    );
    assert_eq!(
        Completion::new(
            observation,
            proposal,
            &[],
            Limits {
                cells: 99,
                ..LIMITS
            }
        )
        .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Cells))
    );
    assert_eq!(
        Completion::new(
            observation,
            proposal,
            &[],
            Limits {
                worlds: 0,
                ..LIMITS
            }
        )
        .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Worlds))
    );
}
