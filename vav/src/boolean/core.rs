//! Pure Boolean lowering, shared by emission and pinned extraction.

pub enum Expression {
    Literal(bool),
    Parameter(usize),
    Not(Box<Expression>),
    And(Box<Expression>, Box<Expression>),
    Or(Box<Expression>, Box<Expression>),
    If(Box<Expression>, Box<Expression>, Box<Expression>),
}

pub enum Term {
    Literal(bool),
    Parameter(usize),
    Choose(Box<Term>, Box<Term>, Box<Term>),
}

pub fn lower(expression: &Expression) -> Term {
    match expression {
        Expression::Literal(value) => Term::Literal(*value),
        Expression::Parameter(index) => Term::Parameter(*index),
        Expression::Not(value) => Term::Choose(
            Box::new(lower(value)),
            Box::new(Term::Literal(false)),
            Box::new(Term::Literal(true)),
        ),
        Expression::And(left, right) => Term::Choose(
            Box::new(lower(left)),
            Box::new(lower(right)),
            Box::new(Term::Literal(false)),
        ),
        Expression::Or(left, right) => Term::Choose(
            Box::new(lower(left)),
            Box::new(Term::Literal(true)),
            Box::new(lower(right)),
        ),
        Expression::If(condition, yes, no) => Term::Choose(
            Box::new(lower(condition)),
            Box::new(lower(yes)),
            Box::new(lower(no)),
        ),
    }
}

pub fn quote(term: &Term) -> Expression {
    match term {
        Term::Literal(value) => Expression::Literal(*value),
        Term::Parameter(index) => Expression::Parameter(*index),
        Term::Choose(condition, yes, no) => Expression::If(
            Box::new(quote(condition)),
            Box::new(quote(yes)),
            Box::new(quote(no)),
        ),
    }
}

pub fn evaluate(term: &Term, head: bool, captures: &[bool]) -> bool {
    match term {
        Term::Literal(value) => *value,
        Term::Parameter(0) => head,
        Term::Parameter(index) => captures[*index - 1],
        Term::Choose(condition, yes, no) => {
            if evaluate(condition, head, captures) {
                evaluate(yes, head, captures)
            } else {
                evaluate(no, head, captures)
            }
        }
    }
}

pub fn size(term: &Term) -> Result<(usize, usize), ()> {
    match term {
        Term::Literal(_) | Term::Parameter(_) => Ok((1, 1)),
        Term::Choose(condition, yes, no) => {
            let (cn, cd) = size(condition)?;
            let (yn, yd) = size(yes)?;
            let (nn, nd) = size(no)?;
            let nodes = add_size(add_size(add_size(cn, yn)?, nn)?, 1)?;
            let deepest = deeper(deeper(cd, yd), nd);
            Ok((nodes, add_size(deepest, 1)?))
        }
    }
}

fn add_size(left: usize, right: usize) -> Result<usize, ()> {
    match left.checked_add(right) {
        Some(sum) => Ok(sum),
        None => Err(()),
    }
}

fn deeper(left: usize, right: usize) -> usize {
    if left > right { left } else { right }
}
