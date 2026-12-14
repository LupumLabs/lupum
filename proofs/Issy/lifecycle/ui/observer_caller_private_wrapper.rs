use intuit::{Error, LimitKind, Refusal};
use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_intuit::{BoundsAnswer, ObserverError};

fn main() {
    let resource = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let answer = BoundsAnswer {
        view: &resource,
        index: 2,
        outcome: Err(ObserverError::Frame(Error::Refused(Refusal::Budget(
            LimitKind::Worlds,
        )))),
    };
    assert_eq!(answer.view().lower(), 1);
}
