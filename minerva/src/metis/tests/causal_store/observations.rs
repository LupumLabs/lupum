use crate::metis::{Dot, DotSet, Dotted};

#[test]
fn passive_pair_reads_do_not_require_store_operations() {
    #[derive(Default)]
    struct Payload;

    let pair = Dotted::<Payload>::default();
    let _: &Payload = pair.store();
    assert_eq!(pair.context(), &DotSet::new());
    assert_eq!(pair.next_dot(7), Dot::from_parts(7, 1).unwrap());
}
