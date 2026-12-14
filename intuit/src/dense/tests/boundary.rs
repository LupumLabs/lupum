//! The boundary formula denotes the bad-assignment predicate and refutes to a receipt.

use super::reconstruct::with_observation;
use super::*;
use crate::{Cnf, Literal, RupError, RupRejection, RupStep};

fn classical(nodes: &[Node], atoms: &[bool]) -> Vec<bool> {
    let mut values = Vec::with_capacity(nodes.len());
    for node in nodes {
        values.push(match *node {
            Node::Atom(atom) => atoms[atom],
            Node::Bottom => false,
            Node::Top => true,
            Node::And(a, b) => values[a] && values[b],
            Node::Or(a, b) => values[a] || values[b],
            Node::Imp(a, b) => !values[a] || values[b],
        });
    }
    values
}

fn bits(word: usize, width: usize) -> Vec<bool> {
    (0..width).map(|bit| word & (1 << bit) != 0).collect()
}

/// The reference predicate: wrong root, every world local, every accessible pair
/// included, and no present record, computed with the dense reference operations.
fn reference_bad(
    layout: DenseLayout<'_, '_, '_>,
    word: usize,
    claim: DenseClaim,
    records: &[Option<DenseExclusion>],
) -> bool {
    let subject = layout.subject();
    let question = subject.query();
    let worlds = question.model().frame().worlds();
    let nodes = question.formula().nodes().len();
    let mut reconstruction = vec![false; nodes * worlds];
    let rows = layout
        .assignment(word)
        .unwrap()
        .reconstruct(&mut reconstruction, UNLIMITED)
        .unwrap();
    let root = rows.value(question.world(), nodes - 1).unwrap();
    let wrong = match claim {
        DenseClaim::Forced => !root,
        DenseClaim::NotForced => root,
    };
    let profiles: Vec<_> = (0..worlds)
        .map(|world| rows.profile(world, UNLIMITED).unwrap().unwrap())
        .collect();
    let local = profiles.iter().all(|signature| {
        let mut scratch = vec![false; nodes];
        signature
            .decode(&mut scratch, UNLIMITED)
            .unwrap()
            .validate_local(UNLIMITED)
            .unwrap()
            .is_some()
    });
    let included = (0..worlds).all(|w| {
        (0..worlds).all(|v| {
            !question.model().frame().relates(w, v)
                || profiles[w].index() & profiles[v].index() == profiles[w].index()
        })
    });
    let unlisted = profiles
        .iter()
        .all(|signature| records.get(signature.index()).is_none_or(Option::is_none));
    wrong && local && included && unlisted
}

fn root_value(formula: &BoundaryFormula<'_, '_, '_, '_>, word: usize) -> bool {
    let values = classical(
        formula.formula().nodes(),
        &bits(word, formula.layout().atoms()),
    );
    values[formula.layout().nodes() - 1]
}

/// Records with rank at most `bound`: a valid table, because ranks descend along witnesses.
fn rank_prefix(settled: &[Option<DenseExclusion>], bound: usize) -> Vec<Option<DenseExclusion>> {
    settled
        .iter()
        .map(|record| record.filter(|entry| entry.rank <= bound))
        .collect()
}

fn agreement(
    nodes: &[Node],
    atoms: usize,
    pending: &[bool],
    edges: &[Vec<usize>],
    valuation: &[bool],
) {
    with_observation(nodes, atoms, pending, edges, valuation, |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut table = vec![None; layout.signatures()];
        let mut scratch = vec![false; nodes.len()];
        let settled = layout
            .saturate(&mut table, &mut scratch, UNLIMITED)
            .unwrap();
        let partial = rank_prefix(settled.exclusions(), settled.removed().div_ceil(2));
        let reasons = vec![DenseReason::Conclusion; layout.cases()];
        let certificate = layout.certificate(&partial, &reasons, UNLIMITED).unwrap();
        let checked = certificate
            .validate_exclusions(&mut vec![false; nodes.len()], UNLIMITED)
            .unwrap()
            .expect("a rank prefix is a valid table");
        for claim in [DenseClaim::Forced, DenseClaim::NotForced] {
            let empty_layout = subject.boundary_layout(UNLIMITED).unwrap();
            let mut empty_storage = vec![Node::Bottom; empty_layout.nodes()];
            let empty = subject
                .boundary_formula(claim, &mut empty_storage, UNLIMITED)
                .unwrap();
            let full_layout = settled.boundary_layout(UNLIMITED).unwrap();
            let mut full_storage = vec![Node::Bottom; full_layout.nodes()];
            let full = settled
                .boundary_formula(claim, &mut full_storage, UNLIMITED)
                .unwrap();
            let part_layout = checked.boundary_layout(UNLIMITED).unwrap();
            let mut part_storage = vec![Node::Bottom; part_layout.nodes()];
            let part = checked
                .boundary_formula(claim, &mut part_storage, UNLIMITED)
                .unwrap();
            for word in 0..layout.cases() {
                assert_eq!(
                    root_value(&empty, word),
                    reference_bad(layout, word, claim, &[])
                );
                assert_eq!(
                    root_value(&full, word),
                    reference_bad(layout, word, claim, settled.exclusions()),
                    "claim {claim:?} word {word} settled"
                );
                assert_eq!(
                    root_value(&part, word),
                    reference_bad(layout, word, claim, &partial),
                    "claim {claim:?} word {word} partial"
                );
            }
        }
    });
}

#[test]
fn the_root_denotes_the_bad_assignment_predicate() {
    agreement(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, true],
        &[vec![1], vec![]],
        &[],
    );
    agreement(
        &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)],
        1,
        &[false, false, true],
        &[vec![1, 2], vec![], vec![]],
        &[false, true, false],
    );
    agreement(
        &[
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(0, 1),
            Node::Imp(2, 1),
            Node::Imp(3, 0),
            Node::And(2, 4),
        ],
        2,
        &[true, true, true],
        &[vec![1], vec![0, 2], vec![]],
        &[false; 6],
    );
    agreement(
        &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)],
        1,
        &[false, false, true],
        &[vec![1], vec![0, 2], vec![]],
        &[false, false, false],
    );
    agreement(
        &[
            Node::Top,
            Node::Bottom,
            Node::Imp(0, 1),
            Node::Imp(1, 0),
            Node::And(2, 3),
        ],
        0,
        &[true],
        &[vec![]],
        &[],
    );
    agreement(
        &[
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(0, 1),
            Node::Or(0, 2),
        ],
        2,
        &[false, true],
        &[vec![1], vec![]],
        &[false, true, false, true],
    );
    agreement(
        &[
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(0, 1),
            Node::Imp(2, 2),
        ],
        2,
        &[true, false],
        &[vec![], vec![0]],
        &[false, false, false, false],
    );
}

#[test]
fn the_formula_is_valid_with_the_specified_size() {
    with_observation(
        &[
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(0, 1),
            Node::Or(0, 2),
        ],
        2,
        &[false, true],
        &[vec![1], vec![]],
        &[false, true, false, true],
        |subject| {
            let (n, m, h) = (2usize, 4usize, 1usize);
            let dense = subject.dense_layout(UNLIMITED).unwrap();
            let mut table = vec![None; dense.signatures()];
            let mut scratch = vec![false; m];
            let settled = dense.saturate(&mut table, &mut scratch, UNLIMITED).unwrap();
            let d = settled.removed();
            assert!(d > 0);
            let layout = settled.boundary_layout(UNLIMITED).unwrap();
            let expected =
                2 + m * n * (4 * n + 1) + h * n * 4 + n * n * h * 3 + n * d * (2 * h + 2) + 8;
            assert_eq!(layout.nodes(), expected);
            assert_eq!(layout.atoms(), 1);
            assert_eq!(
                (
                    layout.implications(),
                    layout.pending_worlds(),
                    layout.records()
                ),
                (h, 1, d)
            );
            let slots = dense.signatures();
            assert_eq!(layout.work(), m + n + slots + n * 2 + n * slots + expected);
            let mut storage = vec![Node::Bottom; expected + 3];
            let formula = settled
                .boundary_formula(DenseClaim::NotForced, &mut storage, UNLIMITED)
                .unwrap();
            assert_eq!(formula.formula().nodes().len(), expected);
            assert_eq!(formula.formula().atoms(), 1);
            assert_eq!(formula.layout(), layout);
            assert_eq!(formula.claim(), DenseClaim::NotForced);
            assert!(Formula::new(1, formula.formula().nodes(), UNLIMITED).is_ok());
            assert_eq!(&storage[expected..], &[Node::Bottom; 3]);
            let empty = subject.boundary_layout(UNLIMITED).unwrap();
            assert_eq!(empty.records(), 0);
            assert_eq!(empty.nodes(), expected - n * d * (2 * h + 2));
        },
    );
}

/// An untrusted producer: branch on boundary bits, learn blocking clauses with their
/// propagation hints, and end with the empty clause or a model.
struct Producer {
    inputs: usize,
    variables: usize,
    clauses: Vec<Vec<Literal>>,
    steps: Vec<RupStep>,
    literals: Vec<Literal>,
    hints: Vec<usize>,
}

fn literal_value(assignment: &[Option<bool>], literal: Literal) -> Option<bool> {
    assignment[literal.variable()].map(|value| match literal {
        Literal::Positive(_) => value,
        Literal::Negative(_) => !value,
    })
}

impl Producer {
    fn new(cnf: Cnf<'_, '_>) -> Self {
        let mut clauses = Vec::new();
        let mut start = 0;
        for &end in cnf.ends() {
            clauses.push(cnf.literals()[start..end].to_vec());
            start = end;
        }
        Self {
            inputs: cnf.formula().atoms(),
            variables: cnf.variables(),
            clauses,
            steps: Vec::new(),
            literals: Vec::new(),
            hints: Vec::new(),
        }
    }

    fn propagate(&self, assignment: &mut [Option<bool>]) -> (bool, Vec<usize>) {
        let mut hints = Vec::new();
        loop {
            let mut changed = false;
            for (id, clause) in self.clauses.iter().enumerate() {
                if clause
                    .iter()
                    .any(|&literal| literal_value(assignment, literal) == Some(true))
                {
                    continue;
                }
                let mut unset: Vec<Literal> = Vec::new();
                for &literal in clause {
                    if literal_value(assignment, literal).is_none() && !unset.contains(&literal) {
                        unset.push(literal);
                    }
                }
                match unset.as_slice() {
                    [] => {
                        hints.push(id + 1);
                        return (true, hints);
                    }
                    [literal] => {
                        assignment[literal.variable()] =
                            Some(matches!(literal, Literal::Positive(_)));
                        hints.push(id + 1);
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return (false, hints);
            }
        }
    }

    fn learn(&mut self, cube: &[(usize, bool)], hints: &[usize]) {
        let blocking: Vec<Literal> = cube
            .iter()
            .map(|&(variable, value)| {
                if value {
                    Literal::Negative(variable)
                } else {
                    Literal::Positive(variable)
                }
            })
            .collect();
        self.literals.extend(&blocking);
        self.hints.extend(hints);
        self.steps.push(RupStep {
            literal_end: self.literals.len(),
            hint_end: self.hints.len(),
        });
        self.clauses.push(blocking);
    }

    fn visit(&mut self, cube: &[(usize, bool)]) -> Option<Vec<bool>> {
        let mut assignment = vec![None; self.variables];
        for &(variable, value) in cube {
            assignment[variable] = Some(value);
        }
        let (conflict, hints) = self.propagate(&mut assignment);
        if conflict {
            self.learn(cube, &hints);
            return None;
        }
        let Some(next) = (0..self.inputs).find(|variable| assignment[*variable].is_none()) else {
            return Some(
                (0..self.inputs)
                    .map(|variable| assignment[variable] == Some(true))
                    .collect(),
            );
        };
        for value in [false, true] {
            let mut child = cube.to_vec();
            child.push((next, value));
            child.sort_unstable();
            if let Some(model) = self.visit(&child) {
                return Some(model);
            }
        }
        let mut assignment = vec![None; self.variables];
        for &(variable, value) in cube {
            assignment[variable] = Some(value);
        }
        let (conflict, hints) = self.propagate(&mut assignment);
        assert!(conflict, "two blocking clauses refute their parent");
        self.learn(cube, &hints);
        None
    }
}

enum Verdict {
    Refuted {
        steps: Vec<RupStep>,
        literals: Vec<Literal>,
        hints: Vec<usize>,
    },
    Model(Vec<bool>),
}

fn produce(formula: Formula<'_>) -> Verdict {
    let layout = formula.cnf_layout(UNLIMITED).unwrap();
    let mut ends = vec![0; layout.clauses()];
    let mut literals = vec![Literal::Positive(0); layout.literals()];
    let cnf = formula
        .encode_cnf(&mut ends, &mut literals, UNLIMITED)
        .unwrap();
    let mut producer = Producer::new(cnf);
    match producer.visit(&[]) {
        Some(model) => Verdict::Model(model),
        None => Verdict::Refuted {
            steps: producer.steps,
            literals: producer.literals,
            hints: producer.hints,
        },
    }
}

/// Caller-owned certification storage sized from the formula.
struct Arena {
    ends: Vec<usize>,
    literals: Vec<Literal>,
    assignments: Vec<Option<bool>>,
    trail: Vec<usize>,
}

impl Arena {
    fn new(formula: Formula<'_>) -> Self {
        let layout = formula.cnf_layout(UNLIMITED).unwrap();
        Self {
            ends: vec![0; layout.clauses()],
            literals: vec![Literal::Positive(0); layout.literals()],
            assignments: vec![None; layout.variables()],
            trail: vec![0; layout.variables()],
        }
    }

    fn scratch(&mut self) -> BoundaryScratch<'_, '_, '_> {
        BoundaryScratch {
            ends: &mut self.ends,
            literals: &mut self.literals,
            assignments: &mut self.assignments,
            trail: &mut self.trail,
        }
    }
}

fn refute<'r, 'm, 'f>(
    formula: &BoundaryFormula<'r, 'm, 'f, '_>,
    limits: Limits,
) -> Result<BoundaryConclusion<'r, 'm, 'f>, BoundaryError> {
    let Verdict::Refuted {
        steps,
        literals,
        hints,
    } = produce(formula.formula())
    else {
        panic!("the boundary must be unsatisfiable");
    };
    let mut arena = Arena::new(formula.formula());
    let assumptions = vec![false; formula.layout().atoms()];
    formula.certify(
        BoundaryProof {
            steps: &steps,
            literals: &literals,
            hints: &hints,
        },
        &assumptions,
        arena.scratch(),
        limits,
    )
}

#[test]
fn a_settled_table_refutes_a_true_universal_claim() {
    with_observation(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, true],
        &[vec![1], vec![]],
        &[],
        |subject| {
            let dense = subject.dense_layout(UNLIMITED).unwrap();
            let mut table = vec![None; dense.signatures()];
            let mut scratch = vec![false; 2];
            let settled = dense.saturate(&mut table, &mut scratch, UNLIMITED).unwrap();
            assert_eq!(settled.removed(), 1);
            // Without exclusions the unrealizable boundary bit survives as a spurious candidate.
            let empty = subject.boundary_layout(UNLIMITED).unwrap();
            let mut storage = vec![Node::Bottom; empty.nodes()];
            let candidate = subject
                .boundary_formula(DenseClaim::Forced, &mut storage, UNLIMITED)
                .unwrap();
            assert!(
                matches!(produce(candidate.formula()), Verdict::Model(model) if model == [false])
            );
            // With the settled table the boundary is refuted and the receipt records it.
            let layout = settled.boundary_layout(UNLIMITED).unwrap();
            let mut storage = vec![Node::Bottom; layout.nodes()];
            let formula = settled
                .boundary_formula(DenseClaim::Forced, &mut storage, UNLIMITED)
                .unwrap();
            let conclusion = refute(&formula, UNLIMITED).unwrap();
            assert_eq!(conclusion.claim(), DenseClaim::Forced);
            assert_eq!(conclusion.records(), 1);
            assert!(conclusion.work() > layout.nodes());
            assert!(core::ptr::eq(
                conclusion.subject().query().formula().nodes(),
                subject.query().formula().nodes()
            ));
            // The exact work is the only sufficient allowance.
            let exact = refute(
                &formula,
                Limits {
                    work: conclusion.work(),
                    ..UNLIMITED
                },
            )
            .unwrap();
            assert_eq!(exact.work(), conclusion.work());
            assert!(
                refute(
                    &formula,
                    Limits {
                        work: conclusion.work() - 1,
                        ..UNLIMITED
                    }
                )
                .is_err()
            );
            // The opposite claim has a genuine countermodel: the observation itself.
            let mut storage = vec![Node::Bottom; layout.nodes()];
            let opposite = settled
                .boundary_formula(DenseClaim::NotForced, &mut storage, UNLIMITED)
                .unwrap();
            assert!(
                matches!(produce(opposite.formula()), Verdict::Model(model) if model == [true])
            );
        },
    );
}

#[test]
fn a_hundred_and_twenty_eight_boundary_bits_need_no_enumeration() {
    let atoms = 16;
    let worlds = 8;
    let mut nodes: Vec<Node> = (0..atoms).map(Node::Atom).collect();
    for atom in 0..atoms {
        nodes.push(Node::Imp(atom, atom));
    }
    let mut current = atoms;
    for implication in atoms + 1..2 * atoms {
        nodes.push(Node::And(current, implication));
        current = nodes.len() - 1;
    }
    nodes.push(Node::Top);
    let top = nodes.len() - 1;
    nodes.push(Node::Or(top, current));
    let pending = vec![true; worlds];
    let edges = vec![Vec::new(); worlds];
    let valuation = vec![false; worlds * atoms];
    with_observation(&nodes, atoms, &pending, &edges, &valuation, |subject| {
        assert_eq!(
            subject.dense_layout(UNLIMITED).unwrap_err(),
            Refusal::Overflow
        );
        let layout = subject.boundary_layout(UNLIMITED).unwrap();
        assert_eq!(layout.atoms(), 128);
        let m = nodes.len();
        assert_eq!(
            layout.nodes(),
            2 + m * worlds * (4 * worlds + 1)
                + atoms * worlds * 4
                + worlds * worlds * atoms * 3
                + 8
        );
        let mut storage = vec![Node::Bottom; layout.nodes()];
        let formula = subject
            .boundary_formula(DenseClaim::Forced, &mut storage, UNLIMITED)
            .unwrap();
        let Verdict::Refuted {
            steps,
            literals,
            hints,
        } = produce(formula.formula())
        else {
            panic!("a top disjunct forces the root");
        };
        assert_eq!(steps.len(), 1);
        assert_eq!(literals, Vec::new());
        let mut arena = Arena::new(formula.formula());
        let assumptions = vec![false; 128];
        let conclusion = formula
            .certify(
                BoundaryProof {
                    steps: &steps,
                    literals: &literals,
                    hints: &hints,
                },
                &assumptions,
                arena.scratch(),
                UNLIMITED,
            )
            .unwrap();
        assert_eq!(conclusion.claim(), DenseClaim::Forced);
        assert_eq!(conclusion.records(), 0);
        assert!(conclusion.work() < 1 << 20);
    });
}

#[test]
fn certification_rejects_assumed_bits_and_foreign_proofs() {
    with_observation(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[true, true],
        &[vec![1], vec![]],
        &[],
        |subject| {
            let layout = subject.boundary_layout(UNLIMITED).unwrap();
            let mut storage = vec![Node::Bottom; layout.nodes()];
            let formula = subject
                .boundary_formula(DenseClaim::Forced, &mut storage, UNLIMITED)
                .unwrap();
            let mut arena = Arena::new(formula.formula());
            let proof = BoundaryProof {
                steps: &[],
                literals: &[],
                hints: &[],
            };
            assert_eq!(
                formula
                    .certify(proof, &[false], arena.scratch(), UNLIMITED)
                    .unwrap_err(),
                BoundaryError::AssumptionLength {
                    expected: 2,
                    actual: 1
                }
            );
            assert_eq!(
                formula
                    .certify(proof, &[false, true], arena.scratch(), UNLIMITED)
                    .unwrap_err(),
                BoundaryError::Assumption { position: 1 }
            );
            assert_eq!(
                formula
                    .certify(proof, &[false, false], arena.scratch(), UNLIMITED)
                    .unwrap_err(),
                BoundaryError::Proof(RupError::Rejected(RupRejection::EmptyProof))
            );
            assert_eq!(
                formula
                    .certify(
                        proof,
                        &[false, false],
                        arena.scratch(),
                        Limits {
                            work: 1,
                            ..UNLIMITED
                        }
                    )
                    .unwrap_err(),
                BoundaryError::Refused(Refusal::Budget(LimitKind::Work))
            );
            // Evidence for another formula does not replay against this one.
            let other = Formula::new(
                1,
                &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)],
                UNLIMITED,
            )
            .unwrap();
            let steps = [RupStep {
                literal_end: 0,
                hint_end: 4,
            }];
            let hints = [2usize, 3, 7, 6];
            let mut other_arena = Arena::new(other);
            let other_cnf = other
                .encode_cnf(&mut other_arena.ends, &mut other_arena.literals, UNLIMITED)
                .unwrap();
            assert!(other_cnf.rup_proof(&steps, &[], &hints, UNLIMITED).is_ok());
            assert!(matches!(
                formula
                    .certify(
                        BoundaryProof {
                            steps: &steps,
                            literals: &[],
                            hints: &hints
                        },
                        &[false, false],
                        arena.scratch(),
                        UNLIMITED
                    )
                    .unwrap_err(),
                BoundaryError::Proof(_)
            ));
        },
    );
}

#[test]
fn every_refusal_preserves_storage() {
    with_observation(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, true],
        &[vec![1], vec![]],
        &[],
        |subject| {
            let dense = subject.dense_layout(UNLIMITED).unwrap();
            let mut table = vec![None; dense.signatures()];
            let mut scratch = vec![false; 2];
            let settled = dense.saturate(&mut table, &mut scratch, UNLIMITED).unwrap();
            let layout = settled.boundary_layout(UNLIMITED).unwrap();
            let mut storage = vec![Node::Or(7, 7); layout.nodes() + 1];
            let saved = storage.clone();
            assert_eq!(
                settled
                    .boundary_formula(
                        DenseClaim::Forced,
                        &mut storage[..layout.nodes() - 1],
                        UNLIMITED
                    )
                    .unwrap_err(),
                Refusal::Storage {
                    required: layout.nodes(),
                    available: layout.nodes() - 1
                }
            );
            assert_eq!(storage, saved);
            for (limits, expected) in [
                (
                    Limits {
                        work: layout.work() - 1,
                        ..UNLIMITED
                    },
                    Refusal::Budget(LimitKind::Work),
                ),
                (
                    Limits {
                        nodes: layout.nodes() - 1,
                        ..UNLIMITED
                    },
                    Refusal::Budget(LimitKind::Nodes),
                ),
                (
                    Limits {
                        cells: layout.nodes() - 1,
                        ..UNLIMITED
                    },
                    Refusal::Budget(LimitKind::Cells),
                ),
                (
                    Limits {
                        atoms: 0,
                        ..UNLIMITED
                    },
                    Refusal::Budget(LimitKind::Atoms),
                ),
                (
                    Limits {
                        work: 2,
                        ..UNLIMITED
                    },
                    Refusal::Budget(LimitKind::Work),
                ),
            ] {
                assert_eq!(
                    settled
                        .boundary_formula(DenseClaim::Forced, &mut storage, limits)
                        .unwrap_err(),
                    expected
                );
                assert_eq!(storage, saved);
            }
            let exact = settled
                .boundary_formula(
                    DenseClaim::Forced,
                    &mut storage,
                    Limits {
                        work: layout.work(),
                        ..UNLIMITED
                    },
                )
                .unwrap();
            assert_eq!(exact.layout().work(), layout.work());
            assert_eq!(storage[layout.nodes()], Node::Or(7, 7));
        },
    );
}
