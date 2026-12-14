use super::{arb_dots, frame, have};
use crate::metis::DotSet;
use proptest::prelude::*;

proptest! {
    #[test]
    fn prop_have_set_bytes_round_trip(dots in arb_dots()) {
        let set = have(&dots);
        let encoded = set.encode_v1().expect("the bounded generated value is v1-encodable");
        prop_assert_eq!(set.encoded_len(), Ok(encoded.as_bytes().len()));
        prop_assert_eq!(set.exceptions().count(), set.exceptions_len());
        prop_assert_eq!(encoded.required_budget(), crate::metis::HaveSetDecodeBudget::new(set.exceptions_len()));
        prop_assert_eq!(
            DotSet::from_bytes_with_budget(encoded.as_bytes(), encoded.required_budget()),
            Ok(set)
        );
    }

    #[test]
    fn prop_have_set_bytes_are_canonical(
        (dots, permuted) in arb_dots()
            .prop_flat_map(|d| (Just(d.clone()), Just(d).prop_shuffle())),
    ) {
        let set = have(&dots);
        let other = have(&permuted);
        prop_assert_eq!(&set, &other);

        let bytes = frame(&set);
        prop_assert_eq!(&bytes, &frame(&other));
        let (decoded, tail) = DotSet::from_prefix(&bytes).expect("own frame decodes");
        prop_assert!(tail.is_empty());
        prop_assert_eq!(frame(&decoded), bytes);
    }
}
