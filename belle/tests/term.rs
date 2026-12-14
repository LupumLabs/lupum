//! Public term API: occurrence identity, typed refusals, bounds, and one-way
//! erasure to the kernel.

use std::error::Error as _;

use belle::term::{Error, MAX_DEPTH, MAX_SCOPE, Term};
use belle::{Formula, FormulaLimit, MAX_HYPOTHESES, Theorem};
use proptest::prelude::*;

fn formula(source: &str) -> Formula {
    Formula::parse(source).unwrap()
}

fn variable(scope: &[Formula], slot: usize) -> Term {
    Term::variable(scope, slot).unwrap()
}

#[test]
fn equal_formulas_keep_distinct_occurrences() {
    let p = formula("P");
    let scope = [formula("P ==> P"), p.clone(), p.clone()];
    let (first, second) = (variable(&scope, 1), variable(&scope, 2));
    assert_eq!(first.conclusion(), second.conclusion());
    assert_ne!(first, second);
    let function = variable(&scope, 0);
    let applied = (
        function.eliminate(&first).unwrap(),
        function.eliminate(&second).unwrap(),
    );
    assert_eq!(applied.0.conclusion(), applied.1.conclusion());
    assert_ne!(applied.0, applied.1);

    let scope = [p.clone(), p.clone()];
    let identity = variable(&scope, 0).introduce().unwrap();
    let constant = variable(&scope, 1).introduce().unwrap();
    assert_eq!(identity.scope(), constant.scope());
    assert_eq!(identity.conclusion(), constant.conclusion());
    assert_ne!(identity, constant);
    // The sequent cannot tell the two derivations apart.
    assert_eq!(identity.erase(), constant.erase());
    assert!(constant.erase().hypotheses().is_empty());
}

#[test]
fn instantiation_replaces_only_slot_zero() {
    let p = formula("P");
    let scope = [p.clone(), p.clone()];
    let outer = variable(&scope[1..], 0);
    let identity = variable(&scope, 0).introduce().unwrap();
    let redex = identity.eliminate(&outer).unwrap();
    assert_ne!(redex, outer);
    let replaced = variable(&scope, 0).instantiate(&redex).unwrap();
    let kept = variable(&scope, 1).instantiate(&redex).unwrap();
    assert_eq!(replaced, redex);
    assert_eq!(kept, outer);
    assert_eq!(replaced.erase(), kept.erase());
}

#[test]
fn instantiation_under_binders_erases_past_the_scope_limit() {
    let atoms = |prefix: &str, count: usize| -> Vec<Formula> {
        (0..count)
            .map(|i| formula(&format!("{prefix}{i}")))
            .collect()
    };
    let (outer, binders, locals) = (atoms("G", 16), atoms("B", 15), atoms("D", 15));
    let mut slot = outer[0].clone();
    for local in &locals {
        slot = local.implies(&slot).unwrap();
    }
    let body_scope = [binders.clone(), vec![slot.clone()], outer.clone()].concat();
    let mut body = variable(&body_scope, binders.len());
    let argument_scope = [locals.clone(), outer.clone()].concat();
    let mut argument = variable(&argument_scope, locals.len());
    for _ in 0..binders.len() {
        body = body.introduce().unwrap();
        argument = argument.introduce().unwrap();
    }
    assert_eq!(argument.conclusion(), &slot);
    // The substituted leaf sits under 30 binders in a 46-slot context.
    let result = body.instantiate(&argument).unwrap();
    assert_eq!(result.scope(), &outer[..]);
    let theorem = result.erase();
    assert_eq!(theorem.conclusion(), body.conclusion());
    assert_eq!(theorem.hypotheses(), &outer[..1]);
}

#[test]
fn a_full_scope_erases_to_a_full_context() {
    let premises: Vec<_> = (1..MAX_SCOPE).map(|i| formula(&format!("A{i}"))).collect();
    let mut chain = formula("R");
    for premise in premises.iter().rev() {
        chain = premise.implies(&chain).unwrap();
    }
    let scope = [vec![chain], premises].concat();
    let mut term = variable(&scope, 0);
    for slot in 1..MAX_SCOPE {
        term = term.eliminate(&variable(&scope, slot)).unwrap();
    }
    let theorem = term.erase();
    assert_eq!(theorem.conclusion(), &formula("R"));
    assert_eq!(theorem.hypotheses().len(), MAX_HYPOTHESES);
    assert_eq!(MAX_SCOPE, MAX_HYPOTHESES);
    let overfull = [scope, vec![formula("Extra")]].concat();
    assert_eq!(Term::variable(&overfull, 0).unwrap_err(), Error::ScopeLimit);
}

fn repeated(function: &Term, argument: &Term, times: usize) -> Term {
    let mut term = argument.clone();
    for _ in 0..times {
        term = function.eliminate(&term).unwrap();
    }
    term
}

#[test]
fn budgets_are_refused_and_inputs_kept() {
    let p = formula("P");
    let scope = [formula("P ==> P"), p.clone()];
    let (function, leaf) = (variable(&scope, 0), variable(&scope, 1));
    let deep = repeated(&function, &leaf, MAX_DEPTH - 1);
    let snapshot = (function.clone(), deep.clone());
    assert_eq!(function.eliminate(&deep).unwrap_err(), Error::Depth);
    assert_eq!(snapshot, (function, deep.clone()));
    assert_eq!(deep.erase().conclusion(), &p);

    let scope = [formula("P ==> P ==> P"), p.clone()];
    let combine = variable(&scope, 0);
    let mut wide = variable(&scope, 1);
    for _ in 0..6 {
        wide = combine.eliminate(&wide).unwrap().eliminate(&wide).unwrap();
    }
    // 253 nodes after six doublings; `half` sits exactly at the node limit.
    let half = combine.eliminate(&wide).unwrap();
    assert_eq!(half.eliminate(&wide).unwrap_err(), Error::Nodes);
    assert_eq!(wide.erase().hypotheses(), &scope[..]);

    let mut tall = p.clone();
    for _ in 1..belle::MAX_DEPTH {
        tall = p.implies(&tall).unwrap();
    }
    let body = variable(&[tall.clone(), tall], 1);
    assert_eq!(
        body.introduce().unwrap_err(),
        Error::TypeLimit(FormulaLimit::Depth)
    );
    let mut broad = p.clone();
    for _ in 0..7 {
        broad = broad.implies(&broad).unwrap();
    }
    let body = variable(&[broad, p], 1);
    assert_eq!(
        body.introduce().unwrap_err(),
        Error::TypeLimit(FormulaLimit::Nodes)
    );
}

#[test]
fn refusals_are_typed_and_keep_inputs() {
    let secret = formula("Secret");
    let other = formula("Other");
    let scope = [secret.clone(), other.clone()];
    let (first, second) = (variable(&scope, 0), variable(&scope, 1));
    let function = variable(&[secret.clone(), secret.clone(), other.clone()], 0)
        .introduce()
        .unwrap();
    let closed = variable(&scope[..1], 0).introduce().unwrap();
    let swapped = variable(&[other.clone(), secret.clone()], 0);
    let snapshot = [&first, &second, &function, &closed, &swapped].map(Term::clone);
    let cases = [
        (
            Term::variable(&vec![secret.clone(); MAX_SCOPE + 1], 0),
            Error::ScopeLimit,
        ),
        (Term::variable(&scope, 2), Error::Unbound),
        (function.eliminate(&swapped), Error::ScopeMismatch),
        (closed.introduce(), Error::ExpectedBinder),
        (closed.instantiate(&closed), Error::ExpectedBinder),
        (first.eliminate(&first), Error::NotFunction),
        (function.eliminate(&second), Error::TypeMismatch),
        (first.instantiate(&second), Error::ScopeMismatch),
        (
            first.instantiate(&variable(&scope[1..], 0)),
            Error::TypeMismatch,
        ),
    ];
    for (result, expected) in cases {
        assert_eq!(result.unwrap_err(), expected);
    }
    assert_eq!(
        snapshot,
        [&first, &second, &function, &closed, &swapped].map(Term::clone)
    );
    for error in [
        Error::ScopeLimit,
        Error::Unbound,
        Error::ScopeMismatch,
        Error::ExpectedBinder,
        Error::NotFunction,
        Error::TypeMismatch,
        Error::Nodes,
        Error::Depth,
        Error::TypeLimit(FormulaLimit::Nodes),
    ] {
        let message = error.to_string();
        assert!(!message.is_empty() && message.len() < 64, "{message}");
        assert!(!message.contains("Secret") && !message.contains("Other"));
        match error {
            Error::TypeLimit(limit) => {
                assert_eq!(error.source().unwrap().to_string(), limit.to_string());
            }
            _ => assert!(error.source().is_none()),
        }
    }
}

fn truth(proposition: &Formula, bits: u8) -> bool {
    match proposition.implication() {
        Some((p, q)) => !truth(p, bits) || truth(q, bits),
        None => match proposition.to_string().as_str() {
            "P" => bits & 1 != 0,
            "Q" => bits & 2 != 0,
            "R" => bits & 4 != 0,
            _ => unreachable!(),
        },
    }
}

fn valid(theorem: &Theorem) -> bool {
    (0..8).all(|bits| {
        !theorem.hypotheses().iter().all(|p| truth(p, bits)) || truth(theorem.conclusion(), bits)
    })
}

const ALPHABET: [&str; 7] = [
    "P",
    "Q",
    "R",
    "P ==> Q",
    "Q ==> R",
    "(P ==> Q) ==> P",
    "P ==> Q ==> R",
];

/// A pooled term with its independently tracked used slots, bit `i` for slot `i`.
#[derive(Clone)]
struct Entry {
    term: Term,
    used: u64,
}

/// Checks erasure against the tracked slots and Boolean semantics.
fn check(entry: &Entry) -> Result<(), TestCaseError> {
    let (term, scope) = (&entry.term, entry.term.scope());
    prop_assert!(scope.len() <= MAX_SCOPE);
    prop_assert_eq!(entry.used >> scope.len(), 0);
    let theorem = term.erase();
    prop_assert_eq!(theorem.conclusion(), term.conclusion());
    prop_assert!(theorem.hypotheses().len() <= MAX_HYPOTHESES);
    for hypothesis in theorem.hypotheses() {
        prop_assert!(
            (0..scope.len())
                .any(|slot| (entry.used >> slot) & 1 == 1 && &scope[slot] == hypothesis)
        );
    }
    prop_assert!(valid(&theorem));
    Ok(())
}

fn fits(rule: u8, left: &Term, right: &Term) -> bool {
    match rule {
        2 => {
            left.scope() == right.scope()
                && left
                    .conclusion()
                    .implication()
                    .is_some_and(|(premise, _)| premise == right.conclusion())
        }
        _ => left
            .scope()
            .split_first()
            .is_some_and(|(slot, rest)| slot == right.conclusion() && rest == right.scope()),
    }
}

/// For an even `b`, the first type-correct pair in the rotated pool; otherwise,
/// or without one, the raw pick.
fn operands(pool: &[Entry], rule: u8, a: usize, b: usize) -> (&Entry, &Entry) {
    let (n, a, b) = (pool.len(), a % pool.len(), b % pool.len());
    if b % 2 == 0 {
        for i in 0..n {
            for j in 0..n {
                let (left, right) = (&pool[(a + i) % n], &pool[(b + j) % n]);
                if fits(rule, &left.term, &right.term) {
                    return (left, right);
                }
            }
        }
    }
    (&pool[a], &pool[b])
}

proptest! {
    #[test]
    fn erasure_preserves_conclusions_and_used_hypotheses(
        master in prop::collection::vec(0..ALPHABET.len(), 1..9),
        steps in prop::collection::vec((0u8..4, any::<usize>(), any::<usize>()), 0..64),
    ) {
        let master: Vec<_> = master.into_iter().map(|index| formula(ALPHABET[index])).collect();
        let mut pool: Vec<Entry> = Vec::new();
        for (rule, a, b) in steps {
            if rule == 0 || pool.is_empty() {
                let start = a % master.len();
                let slot = b % (master.len() - start);
                let entry = Entry { term: variable(&master[start..], slot), used: 1 << slot };
                check(&entry)?;
                pool.push(entry);
                continue;
            }
            let (left, right) = operands(&pool, rule, a, b);
            let snapshot = (left.term.clone(), right.term.clone());
            let result = match rule {
                1 => left.term.introduce().map(|term| Entry { term, used: left.used >> 1 }),
                2 => left.term.eliminate(&right.term).map(|term| Entry {
                    term,
                    used: left.used | right.used,
                }),
                _ => left.term.instantiate(&right.term).map(|term| {
                    let replaced = if left.used & 1 == 1 { right.used } else { 0 };
                    Entry { term, used: (left.used >> 1) | replaced }
                }),
            };
            prop_assert_eq!(&snapshot, &(left.term.clone(), right.term.clone()));
            match result {
                Ok(entry) => {
                    if rule == 3 {
                        prop_assert_eq!(entry.term.conclusion(), left.term.conclusion());
                        prop_assert_eq!(entry.term.scope(), right.term.scope());
                        let theorem = entry.term.erase();
                        prop_assert_eq!(theorem.conclusion(), left.term.conclusion());
                    }
                    check(&entry)?;
                    pool.push(entry);
                }
                Err(error) => prop_assert!(!error.to_string().is_empty()),
            }
        }
    }
}
