//! The stream of `Seed`, which is kept from version 0.1.0 on.

use dogfood::Seed;
use proptest::prelude::*;
use std::num::NonZeroU32;

#[test]
fn the_stream_is_the_published_splitmix64() {
    let zero = [
        0xE220_A839_7B1D_CDAF,
        0x6E78_9E6A_A1B9_65F4,
        0x06C4_5D18_8009_454F,
        0xF88B_B8A8_724C_81EC,
        0x1B39_896A_51A8_749B,
    ];
    let other = [
        6_457_827_717_110_365_317,
        3_203_168_211_198_807_973,
        9_817_491_932_198_370_423,
        4_593_380_528_125_082_431,
        16_408_922_859_458_223_821,
    ];
    for (raw, golden) in [(0, zero), (1_234_567, other)] {
        let mut seed = Seed::new(raw);
        assert_eq!([(); 5].map(|()| seed.draw()), golden, "seed {raw}");
    }
}

#[test]
fn a_seed_draws_at_compile_time() {
    const FIRST: u64 = Seed::new(0).draw();
    const FACE: u32 = match NonZeroU32::new(6) {
        Some(faces) => Seed::new(0).below(faces),
        None => 0,
    };
    // 0xE220A839 * 6 / 2^32
    assert_eq!((FIRST, FACE), (0xE220_A839_7B1D_CDAF, 5));
}

/// Each result owns the words whose product falls to it, and keeps the last
/// `2^32 / bound` of them. So all results keep as many, which is what even means.
fn model(seed: &mut Seed, bound: u32) -> u32 {
    let (all, bound) = (1u128 << 32, u128::from(bound));
    loop {
        let product = u128::from(seed.draw() >> 32) * bound;
        let result = product / all;
        let words_after = ((result + 1) * all - 1 - product) / bound;
        if words_after < all / bound {
            return result as u32;
        }
    }
}

/// Small bounds, large ones, and those just above 2^31, which reject every other word.
fn bounds() -> impl Strategy<Value = u32> {
    let half = 1u32 << 31;
    prop_oneof![1..=9u32, half..=half + 9, 1..=u32::MAX, Just(u32::MAX)]
}

proptest! {
    #[test]
    fn below_is_the_even_model(
        raw: u64,
        bound in bounds(),
    ) {
        let (mut real, mut plain) = (Seed::new(raw), Seed::new(raw));
        for _ in 0..50 {
            let result = real.below(NonZeroU32::new(bound).unwrap());
            prop_assert!(result < bound);
            prop_assert_eq!(result, model(&mut plain, bound));
        }
        // As many words were drawn, the rejected ones too.
        prop_assert_eq!(real, plain);
    }
}
