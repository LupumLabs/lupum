//! A real dependent telescope path feeds checked Vav vector evaluation.

use potentia::{Incidence, PathMap, Quiv};
use vav::{
    boolean,
    quiver::Telescope,
    telescope::{
        Context, Environment, Field, Value,
        substitution::{Substitution, Term},
    },
    vector,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let empty = Context::new(vec![])?;
    let pair = Context::new(vec![Field::Length, Field::Vector(0)])?;
    let diagonal = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)])?;
    let literal = Substitution::new(
        &empty,
        &pair,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )?;
    let duplicate = Substitution::new(
        &pair,
        &diagonal,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )?;
    let q = Quiv::new(
        [&empty, &pair, &diagonal],
        [Incidence::new(0, 1), Incidence::new(1, 2)],
    )?;
    let interpretation = Telescope::new(&q, [&literal, &duplicate])?;
    let first = q.arrow(0).unwrap().path::<2>()?;
    let next = q.arrow(1).unwrap().path::<2>()?;
    let path = first.then(&next)?;
    // A macro generator expands to the actual literal/diagonal program path.
    // The second macro generator is an explicit identity at the output context.
    let macros = Quiv::new(
        [&empty, &diagonal],
        [Incidence::new(0, 1), Incidence::new(1, 1)],
    )?;
    let expansion =
        PathMap::<_, _, 2, 2, 3, 2, 2>::from_words(&macros, &q, [0, 2], [&[0, 1], &[]])?;
    let expanded = expansion.map_word::<2, 2>(0, &[0, 1])?;
    assert_eq!(expanded, path);
    let result = interpretation.interpret(&expanded, 6)?;
    let input = Environment::new(&empty, vec![])?;
    let term = boolean::Program::parse(
        "fn negate(input: ::core::primitive::bool) -> ::core::primitive::bool { !input }"
            .parse()?,
    )?
    .lower();
    let bytes = term.agda()?.as_str().as_bytes().to_vec();
    let program = vector::Program::new(boolean::Quotation::new(term, bytes)?)?;
    let captured = program.capture_view(result.view(&input)?, 1).unwrap();
    assert!(!captured.apply(0).unwrap().value());
    assert!(captured.apply(1).unwrap().value());
    assert!(captured.apply(2).is_none());
    let first = captured.environment().get(1).unwrap();
    let second = captured.environment().get(2).unwrap();
    assert!(!std::ptr::eq(first, second));
    match (first, second) {
        (Value::Vector(first), Value::Vector(second)) => assert_eq!(first, second),
        _ => unreachable!("admitted diagonal fields are vectors"),
    }
    println!(
        "path {:?}: {} copied entries, negate(true) = false, negate(false) = true",
        result.path().arrow_indices(),
        result.copied_entries()
    );
    Ok(())
}
