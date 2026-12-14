//! Issy-generated valuations interpreted in an explicit finite information frame.

use belle::interpretation::{
    Error, Frame, LimitKind, Limits, Model, Node, Premises, Refusal, Subject, Truth, Vocabulary,
};
use belle::term::Term;
use belle::{Formula, Theorem};
use issy::issy;

issy! { definition acquired (seen :: bool) where if seen then True else False }
issy! { definition lost (seen :: bool) where if seen then False else True }

fn implication_chain() -> Result<(), Box<dyn std::error::Error>> {
    let p = Formula::parse("P")?;
    let q = Formula::parse("Q")?;
    let r = Formula::parse("R")?;
    let p_to_q = p.implies(&q)?;
    let q_to_r = q.implies(&r)?;
    let proved_q = Theorem::assume(p_to_q.clone()).eliminate(&Theorem::assume(p.clone()))?;
    let proved_r = Theorem::assume(q_to_r.clone()).eliminate(&proved_q)?;
    let direct = proved_r.introduce(&p)?;
    // Substitute a proof of Q for the newest slot, then bind the remaining P.
    let argument_scope = [p.clone(), q_to_r.clone(), p_to_q.clone()];
    let argument =
        Term::variable(&argument_scope, 2)?.eliminate(&Term::variable(&argument_scope, 0)?)?;
    let body_scope = [q.clone(), p.clone(), q_to_r.clone(), p_to_q.clone()];
    let body = Term::variable(&body_scope, 2)?.eliminate(&Term::variable(&body_scope, 0)?)?;
    let substituted = body.instantiate(&argument)?;
    assert_eq!(substituted.scope(), &argument_scope);
    assert_eq!(substituted.conclusion(), &r);
    let term = substituted.introduce()?;
    assert_eq!(term.scope(), &[q_to_r.clone(), p_to_q.clone()]);
    let chain = term.erase();
    assert_eq!(chain, direct);
    assert_eq!(chain.hypotheses(), &[q_to_r, p_to_q]);
    assert_eq!(chain.conclusion(), &p.implies(&r)?);

    let limits = Limits {
        worlds: 2,
        atoms: 3,
        nodes: 9,
        cells: 18,
        work: 30,
    };
    // Each boundary receives its own allowance.
    let vocabulary = Vocabulary::new(&["P", "Q", "R"], Limits { work: 9, ..limits })?;
    let subject = Subject::Theorem(&chain);
    assert_eq!(subject.required_nodes(), 9);
    let mut nodes = [Node::Bottom; 11];
    let shortage = subject
        .interpret(vocabulary, &mut nodes, Limits { work: 29, ..limits })
        .unwrap_err();
    assert_eq!(shortage, Error::Refused(Refusal::Budget(LimitKind::Work)));
    // A refused attempt may write the active prefix; only excess storage is checked.
    assert_eq!(&nodes[9..], &[Node::Bottom; 2]);
    println!("open chain interpretation refused: {shortage}");

    let interpreted = subject.interpret(vocabulary, &mut nodes, limits)?;
    assert_eq!(interpreted.work(), 30);
    assert!(matches!(
        interpreted.subject(),
        Subject::Theorem(source) if std::ptr::eq(source, &chain)
    ));
    assert_eq!(
        interpreted.formula().nodes(),
        &[
            Node::Atom(1),
            Node::Atom(2),
            Node::Imp(0, 1),
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(3, 4),
            Node::Atom(0),
            Node::Atom(2),
            Node::Imp(6, 7),
        ]
    );
    println!("open chain retry: 9 nodes, work={}", interpreted.work());

    let access = [true, true, false, true];
    let frame = Frame::new(2, &access, Limits { work: 14, ..limits })?;
    let mut scratch = [true; 20];
    for (label, values, premises, truth) in [
        (
            "satisfied",
            [false, false, false, true, true, true],
            Premises::Satisfied,
            Truth::Forced,
        ),
        (
            "unmet",
            [true, true, false, true, true, false],
            Premises::Unmet,
            Truth::NegationForced,
        ),
        (
            "delayed",
            [true, true, false, true, true, true],
            Premises::Unmet,
            Truth::Neither,
        ),
    ] {
        let model = Model::new(vocabulary, frame, &values, Limits { work: 18, ..limits })?;
        let query = interpreted.query(model, 0, Limits { work: 3, ..limits })?;
        assert_eq!(query.required_cells(), 18);
        let answer = query.evaluate(&mut scratch, Limits { work: 45, ..limits })?;
        assert_eq!(answer.premises(), premises);
        assert_eq!(answer.truth(), truth);
        assert_eq!(answer.conclusion().is_forced(), truth == Truth::Forced);
        assert_eq!(
            answer.conclusion().is_negation_forced(),
            truth == Truth::NegationForced
        );
        assert_eq!(answer.hypotheses().len(), 2);
        for (position, hypothesis) in answer.hypotheses().iter().copied().enumerate() {
            assert_eq!(hypothesis.position(), position);
            assert!(std::ptr::eq(
                hypothesis.formula(),
                &chain.hypotheses()[position]
            ));
        }
        assert_eq!(answer.hypotheses()[0].truth(), truth);
        assert_eq!(answer.hypotheses()[1].truth(), Truth::Forced);

        interpreted
            .query(model, 1, Limits { work: 3, ..limits })?
            .evaluate(&mut scratch, Limits { work: 45, ..limits })?;
        assert_eq!(answer.truth(), truth);
        assert_eq!(answer.premises(), premises);
        assert!(std::ptr::eq(answer.query().interpretation(), &interpreted));
        assert_eq!(answer.query().world(), 0);
        assert_eq!(
            answer.query().model().vocabulary().names(),
            &["P", "Q", "R"]
        );
        assert!(std::ptr::eq(
            answer.query().model().finite().valuation().as_ptr(),
            values.as_ptr()
        ));
        assert_eq!(&scratch[18..], &[true; 2]);
        println!("open chain {label} at world 0: premises={premises:?}, conclusion={truth:?}");
    }
    drop(interpreted);
    assert_eq!(&nodes[9..], &[Node::Bottom; 2]);
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits {
        worlds: 2,
        atoms: 1,
        nodes: 3,
        cells: 6,
        work: 100,
    };
    let vocabulary = Vocabulary::new(&["P"], limits)?;
    let frame = Frame::new(2, &[true, true, false, true], limits)?;
    let values = [acquired(false), acquired(true)];
    let model = Model::new(vocabulary, frame, &values, limits)?;
    let p = Formula::parse("P")?;
    let mut nodes = [Node::Top; 1];
    let interpreted = Subject::Formula(&p).interpret(vocabulary, &mut nodes, limits)?;
    let answer = interpreted
        .query(model, 0, limits)?
        .evaluate(&mut [false; 2], limits)?;
    assert_eq!(answer.truth(), Truth::Neither);
    println!("P before acquisition: {:?}", answer.truth());

    let identity = Theorem::assume(p.clone()).introduce(&p)?;
    let mut identity_nodes = [Node::Top; 3];
    let interpreted =
        Subject::Theorem(&identity).interpret(vocabulary, &mut identity_nodes, limits)?;
    let answer = interpreted
        .query(model, 0, limits)?
        .evaluate(&mut [false; 6], limits)?;
    assert_eq!(answer.truth(), Truth::Forced);
    println!("P ==> P before acquisition: {:?}", answer.truth());

    let disappearing = [lost(false), lost(true)];
    let error = Model::new(vocabulary, frame, &disappearing, limits).unwrap_err();
    println!("nonpersistent Issy valuation refused: {error}");
    implication_chain()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn intuitionistic_reference_workflow() -> Result<(), Box<dyn std::error::Error>> {
        super::main()
    }
}
