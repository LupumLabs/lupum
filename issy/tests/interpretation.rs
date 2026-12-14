//! Actual macro-generated functions supply a named finite model's valuation.

use belle::Formula;
use belle::interpretation::{
    Error, Frame, Limits, Model, Node, Premises, Subject, Truth, Vocabulary,
};
use issy::issy;

issy! { definition acquired (seen :: bool) where if seen then True else False }
issy! { definition lost (seen :: bool) where if seen then False else True }

#[test]
fn emitted_issy_definitions_feed_a_persistent_named_intuit_model() {
    let limits = Limits {
        worlds: 2,
        atoms: 1,
        nodes: 3,
        cells: 6,
        work: 100,
    };
    let vocabulary = Vocabulary::new(&["P"], limits).unwrap();
    let frame = Frame::new(2, &[true, true, false, true], limits).unwrap();
    let values = [acquired(false), acquired(true)];
    let model = Model::new(vocabulary, frame, &values, limits).unwrap();
    let p = Formula::parse("P").unwrap();
    let mut nodes = [Node::Top; 1];
    let interpreted = Subject::Formula(&p)
        .interpret(vocabulary, &mut nodes, limits)
        .unwrap();
    let mut scratch = [false; 2];
    let earlier = interpreted
        .query(model, 0, limits)
        .unwrap()
        .evaluate(&mut scratch, limits)
        .unwrap();
    let later = interpreted
        .query(model, 1, limits)
        .unwrap()
        .evaluate(&mut scratch, limits)
        .unwrap();
    assert_eq!(earlier.truth(), Truth::Neither);
    assert_eq!(later.truth(), Truth::Forced);
    assert_eq!(earlier.premises(), Premises::Empty);
    assert!(core::ptr::eq(
        earlier.query().interpretation().subject().conclusion(),
        &p
    ));
}

#[test]
fn an_issy_function_does_not_bypass_atomic_persistence_checks() {
    let limits = Limits {
        worlds: 2,
        atoms: 1,
        nodes: 3,
        cells: 6,
        work: 100,
    };
    let vocabulary = Vocabulary::new(&["P"], limits).unwrap();
    let frame = Frame::new(2, &[true, true, false, true], limits).unwrap();
    let values = [lost(false), lost(true)];
    let error = Model::new(vocabulary, frame, &values, limits).unwrap_err();
    assert!(matches!(error, Error::Intuit(_)));
}
