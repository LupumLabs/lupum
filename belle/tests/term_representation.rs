//! Private term representation: caches, positions, and substitution checked
//! against an independent evaluator. The Lean probe covers the same source.

extern crate alloc;

#[allow(dead_code)]
#[path = "../src/formula.rs"]
mod formula;
#[cfg(feature = "intuit")]
#[allow(dead_code)]
#[path = "../src/interpretation.rs"]
mod interpretation;
#[allow(dead_code)]
#[path = "../src/kernel.rs"]
mod kernel;
#[path = "../src/term.rs"]
mod term;

#[cfg(feature = "intuit")]
use formula::MAX_ATOM_BYTES;
use formula::{Formula, FormulaLimit};
#[cfg(feature = "intuit")]
use kernel::Theorem;
use proptest::prelude::*;
use term::{
    Error, Term,
    observation::{CachedNode, Expression, caches, inspect},
};

#[derive(Clone)]
enum Value {
    Number(u32),
    Closure(Expression, Vec<Value>),
}

fn evaluate(expression: &Expression, environment: &[Value]) -> Value {
    match expression {
        Expression::Variable(slot) => environment[*slot].clone(),
        Expression::Introduce(_, body) => Value::Closure(*body.clone(), environment.to_vec()),
        Expression::Eliminate(function, argument) => {
            let Value::Closure(body, mut captured) = evaluate(function, environment) else {
                panic!("well-typed function expected");
            };
            captured.insert(0, evaluate(argument, environment));
            evaluate(&body, &captured)
        }
    }
}

fn number(term: &Term, values: &[u32]) -> u32 {
    let values = values
        .iter()
        .copied()
        .map(Value::Number)
        .collect::<Vec<_>>();
    let Value::Number(result) = evaluate(&inspect(term), &values) else {
        panic!("atomic result expected");
    };
    result
}

fn infer(expression: &Expression, scope: &[Formula]) -> Formula {
    match expression {
        Expression::Variable(slot) => scope[*slot].clone(),
        Expression::Introduce(domain, body) => {
            let mut extended = scope.to_vec();
            extended.insert(0, domain.clone());
            domain.implies(&infer(body, &extended)).unwrap()
        }
        Expression::Eliminate(function, argument) => {
            let function_type = infer(function, scope);
            let (domain, result) = function_type.implication().unwrap();
            assert_eq!(domain, &infer(argument, scope));
            result.clone()
        }
    }
}

fn size(expression: &Expression) -> (usize, usize) {
    match expression {
        Expression::Variable(_) => (1, 1),
        Expression::Introduce(_, body) => {
            let (nodes, depth) = size(body);
            (nodes + 1, depth + 1)
        }
        Expression::Eliminate(function, argument) => {
            let (fnodes, fdepth) = size(function);
            let (anodes, adepth) = size(argument);
            (fnodes + anodes + 1, fdepth.max(adepth) + 1)
        }
    }
}

fn substituted_resources(
    expression: &Expression,
    binder: usize,
    replacement: (usize, usize),
) -> Result<(usize, usize), Error> {
    let (nodes, depth) = match expression {
        Expression::Variable(slot) => {
            if *slot == binder {
                replacement
            } else {
                (1, 1)
            }
        }
        Expression::Introduce(_, body) => {
            let (nodes, depth) = substituted_resources(body, binder + 1, replacement)?;
            (nodes + 1, depth + 1)
        }
        Expression::Eliminate(function, argument) => {
            let (fnodes, fdepth) = substituted_resources(function, binder, replacement)?;
            let (anodes, adepth) = substituted_resources(argument, binder, replacement)?;
            (fnodes + anodes + 1, fdepth.max(adepth) + 1)
        }
    };
    if nodes > term::MAX_NODES {
        Err(Error::Nodes)
    } else if depth > term::MAX_DEPTH {
        Err(Error::Depth)
    } else {
        Ok((nodes, depth))
    }
}

fn recomputed_caches(expression: &Expression, scope: &[Formula]) -> Vec<CachedNode> {
    let (nodes, depth) = size(expression);
    let mut result = vec![CachedNode {
        conclusion: infer(expression, scope),
        nodes,
        depth,
    }];
    match expression {
        Expression::Variable(_) => {}
        Expression::Introduce(domain, body) => {
            let mut extended = scope.to_vec();
            extended.insert(0, domain.clone());
            result.extend(recomputed_caches(body, &extended));
        }
        Expression::Eliminate(function, argument) => {
            result.extend(recomputed_caches(function, scope));
            result.extend(recomputed_caches(argument, scope));
        }
    }
    result
}

fn check(term: &Term) {
    let expected = recomputed_caches(&inspect(term), term.scope());
    assert_eq!(&expected[0].conclusion, term.conclusion());
    assert_eq!(caches(term), expected);
    for node in expected {
        assert!(node.nodes <= term::MAX_NODES);
        assert!(node.depth <= term::MAX_DEPTH);
    }
}

fn scope(length: usize) -> Vec<Formula> {
    vec![Formula::atom("p"); length]
}

#[test]
fn equal_types_do_not_merge_positions() {
    let first = Term::variable(&scope(2), 0).unwrap();
    let second = Term::variable(&scope(2), 1).unwrap();
    assert_eq!(first.conclusion(), second.conclusion());
    assert_eq!(number(&first, &[7, 9]), 7);
    assert_eq!(number(&second, &[7, 9]), 9);
    // Erasure keeps the formula and forgets the position.
    assert_eq!(first.erase(), second.erase());
    let argument = Term::variable(&scope(1), 0).unwrap();
    assert_eq!(
        number(
            &second.introduce().unwrap().eliminate(&argument).unwrap(),
            &[9]
        ),
        9
    );
    assert_eq!(number(&second.instantiate(&argument).unwrap(), &[9]), 9);
}

#[test]
fn substitution_shifts_free_positions_under_a_binder() {
    for binders in 1..=16 {
        let mut body = Term::variable(&scope(binders + 2), binders).unwrap();
        let mut expected = Expression::Variable(binders);
        for _ in 0..binders {
            body = body.introduce().unwrap();
            expected = Expression::Introduce(Formula::atom("p"), Box::new(expected));
        }
        let argument = Term::variable(&scope(1), 0).unwrap();
        let substituted = body.instantiate(&argument).unwrap();
        assert_eq!(inspect(&substituted), expected);
        assert_eq!(substituted.scope(), argument.scope());
        let mut value = evaluate(&inspect(&substituted), &[Value::Number(9)]);
        for _ in 0..binders {
            let Value::Closure(result, mut values) = value else {
                panic!("closure expected");
            };
            values.insert(0, Value::Number(7));
            value = evaluate(&result, &values);
        }
        assert!(matches!(value, Value::Number(9)));
        check(&substituted);
    }
}

#[test]
fn substitution_preserves_locally_bound_positions() {
    let body = Term::variable(&scope(3), 0).unwrap().introduce().unwrap();
    let argument = Term::variable(&scope(1), 0).unwrap();
    let substituted = body.instantiate(&argument).unwrap();
    assert_eq!(
        inspect(&substituted),
        Expression::Introduce(Formula::atom("p"), Box::new(Expression::Variable(0)))
    );
    check(&substituted);
}

#[test]
fn substitution_can_replace_a_function_with_a_capturing_abstraction() {
    let p = Formula::atom("p");
    let source = vec![p.implies(&p).unwrap(), p.clone(), p];
    let body = Term::variable(&source, 0)
        .unwrap()
        .eliminate(&Term::variable(&source, 1).unwrap())
        .unwrap();
    let argument = Term::variable(&scope(3), 2).unwrap().introduce().unwrap();
    let result = body.instantiate(&argument).unwrap();
    assert_eq!(number(&result, &[7, 9]), 9);
    check(&result);
}

#[test]
fn introduction_preserves_the_formula_budgets() {
    let p = Formula::atom("p");
    let mut deep = p.clone();
    for _ in 1..formula::MAX_DEPTH {
        deep = p.implies(&deep).unwrap();
    }
    let body = Term::variable(&[deep.clone(), deep], 1).unwrap();
    assert_eq!(
        body.introduce().unwrap_err(),
        Error::TypeLimit(FormulaLimit::Depth)
    );
    let mut wide = p.clone();
    for _ in 0..7 {
        wide = wide.implies(&wide).unwrap();
    }
    let body = Term::variable(&[wide, p], 1).unwrap();
    assert_eq!(
        body.introduce().unwrap_err(),
        Error::TypeLimit(FormulaLimit::Nodes)
    );
    check(&body);
}

#[test]
fn invalid_scope_and_application_have_distinct_refusals() {
    assert_eq!(
        Term::variable(&scope(33), 0).unwrap_err(),
        Error::ScopeLimit
    );
    assert_eq!(Term::variable(&scope(1), 1).unwrap_err(), Error::Unbound);
    let p = Formula::atom("p");
    let q = Formula::atom("q");
    let context = vec![p.clone(), q.clone()];
    let variable = Term::variable(&context, 0).unwrap();
    assert_eq!(
        variable.eliminate(&variable).unwrap_err(),
        Error::NotFunction
    );
    let function = Term::variable(&[p.clone(), p.clone(), q.clone()], 0)
        .unwrap()
        .introduce()
        .unwrap();
    let wrong_type = Term::variable(&context, 1).unwrap();
    assert_eq!(
        function.eliminate(&wrong_type).unwrap_err(),
        Error::TypeMismatch
    );
    let wrong_scope = Term::variable(&[q, p], 0).unwrap();
    assert_eq!(
        function.eliminate(&wrong_scope).unwrap_err(),
        Error::ScopeMismatch
    );
    let closed = Term::variable(&scope(1), 0).unwrap().introduce().unwrap();
    assert_eq!(closed.introduce().unwrap_err(), Error::ExpectedBinder);
    assert_eq!(
        closed.instantiate(&closed).unwrap_err(),
        Error::ExpectedBinder
    );
    assert_eq!(
        variable.instantiate(&wrong_type).unwrap_err(),
        Error::ScopeMismatch
    );
    let body = Term::variable(&scope(2), 1).unwrap();
    let q_argument = Term::variable(&[Formula::atom("q"), Formula::atom("p")], 0)
        .unwrap()
        .introduce()
        .unwrap();
    assert_eq!(
        body.instantiate(&q_argument).unwrap_err(),
        Error::TypeMismatch
    );
}

fn repeated_application(context: &[Formula], function: &Term, height: usize) -> Term {
    let mut term = Term::variable(context, context.len() - 1).unwrap();
    for _ in 0..height {
        term = function.eliminate(&term).unwrap();
    }
    term
}

#[test]
fn expanding_substitution_refuses_without_mutating_inputs() {
    let p = Formula::atom("p");
    let arrow = p.implies(&p).unwrap();
    let binary = p.implies(&arrow).unwrap();
    let target = vec![binary.clone(), arrow.clone(), p.clone()];
    let source = vec![p.clone(), binary, arrow, p];
    let combine = Term::variable(&source, 1).unwrap();
    let mut body = Term::variable(&source, 0).unwrap();
    for _ in 0..5 {
        body = combine.eliminate(&body).unwrap().eliminate(&body).unwrap();
    }
    let function = Term::variable(&target, 1).unwrap();
    let argument = repeated_application(&target, &function, 3);
    let before = (inspect(&body), inspect(&argument));
    assert_eq!(body.instantiate(&argument).unwrap_err(), Error::Nodes);
    assert_eq!(before, (inspect(&body), inspect(&argument)));
    check(&body);
    check(&argument);
}

#[test]
fn depth_budget_is_checked_on_application_and_substitution() {
    let p = Formula::atom("p");
    let context = vec![p.implies(&p).unwrap(), p.clone()];
    let function = Term::variable(&context, 0).unwrap();
    let argument = repeated_application(&context, &function, 31);
    check(&argument);
    assert_eq!(function.eliminate(&argument).unwrap_err(), Error::Depth);
    let source = vec![p.clone(), p.implies(&p).unwrap(), p];
    let body = Term::variable(&source, 1)
        .unwrap()
        .eliminate(&Term::variable(&source, 0).unwrap())
        .unwrap();
    assert_eq!(body.instantiate(&argument).unwrap_err(), Error::Depth);
}

#[test]
fn substitution_reports_the_first_failing_subtree() {
    let p = Formula::atom("p");
    let arrow = p.implies(&p).unwrap();
    let binary = p.implies(&arrow).unwrap();
    let target = vec![binary.clone(), arrow.clone(), p.clone()];
    let source = vec![p.clone(), binary, arrow, p];
    let combine = Term::variable(&target, 0).unwrap();
    let function = Term::variable(&target, 1).unwrap();
    let mut argument = Term::variable(&target, 2).unwrap();
    for _ in 0..5 {
        argument = combine
            .eliminate(&argument)
            .unwrap()
            .eliminate(&argument)
            .unwrap();
    }
    for _ in 0..20 {
        argument = function.eliminate(&argument).unwrap();
    }
    assert_eq!(size(&inspect(&argument)), (165, 31));
    check(&argument);

    let combine = Term::variable(&source, 1).unwrap();
    let function = Term::variable(&source, 2).unwrap();
    let selected = Term::variable(&source, 0).unwrap();
    let deep = function
        .eliminate(&function.eliminate(&selected).unwrap())
        .unwrap();
    let wide = combine
        .eliminate(&selected)
        .unwrap()
        .eliminate(&selected)
        .unwrap();
    let depth_first = combine.eliminate(&deep).unwrap().eliminate(&wide).unwrap();
    let nodes_first = combine.eliminate(&wide).unwrap().eliminate(&deep).unwrap();
    assert_eq!(
        depth_first.instantiate(&argument).unwrap_err(),
        Error::Depth
    );
    assert_eq!(
        nodes_first.instantiate(&argument).unwrap_err(),
        Error::Nodes
    );
}

#[test]
fn substitution_preserves_a_binder_at_the_formula_depth_limit() {
    let p = Formula::atom("p");
    let mut deep = p.clone();
    for _ in 1..formula::MAX_DEPTH - 1 {
        deep = p.implies(&deep).unwrap();
    }
    let body = Term::variable(&[p.clone(), deep.clone(), deep.clone()], 1)
        .unwrap()
        .introduce()
        .unwrap();
    let argument = Term::variable(&[deep], 0).unwrap();
    let result = body.instantiate(&argument).unwrap();
    assert_eq!(result.conclusion(), body.conclusion());
    assert_eq!(result.scope(), argument.scope());
    assert_eq!(
        inspect(&result),
        Expression::Introduce(p, Box::new(Expression::Variable(1)))
    );
    check(&result);
}

#[derive(Clone, Debug)]
enum Recipe {
    Pick(usize),
    Apply(Box<Self>, Box<Self>),
}

fn recipe() -> impl Strategy<Value = Recipe> {
    (0usize..16)
        .prop_map(Recipe::Pick)
        .prop_recursive(4, 31, 2, |inner| {
            (inner.clone(), inner)
                .prop_map(|(body, argument)| Recipe::Apply(Box::new(body), Box::new(argument)))
        })
}

fn build(recipe: &Recipe, context: &[Formula]) -> Term {
    match recipe {
        Recipe::Pick(index) => Term::variable(context, index % context.len()).unwrap(),
        Recipe::Apply(body, argument) => {
            let mut extended = context.to_vec();
            extended.insert(0, Formula::atom("p"));
            build(body, &extended)
                .introduce()
                .unwrap()
                .eliminate(&build(argument, context))
                .unwrap()
        }
    }
}

proptest! {
    #[test]
    fn substitution_preserves_interpretation(
        body in recipe(), argument in recipe(), values in prop::collection::vec(any::<u32>(), 1..8)
    ) {
        let context = scope(values.len());
        let extended = scope(values.len() + 1);
        let body = build(&body, &extended);
        let argument = build(&argument, &context);
        let before = (inspect(&body), inspect(&argument), caches(&body), caches(&argument));
        let actual = body.instantiate(&argument);
        let expected = substituted_resources(&before.0, 0, size(&before.1));
        let mut source_values = values.clone();
        source_values.insert(0, number(&argument, &values));
        match actual {
            Ok(result) => {
                prop_assert_eq!(result.scope(), argument.scope());
                prop_assert_eq!(number(&result, &values), number(&body, &source_values));
                prop_assert_eq!(expected, Ok(size(&inspect(&result))));
                check(&result);
            }
            Err(error) => {
                prop_assert_eq!(expected, Err(error));
            }
        }
        prop_assert_eq!(before, (inspect(&body), inspect(&argument), caches(&body), caches(&argument)));
        check(&body);
        check(&argument);
    }
}
