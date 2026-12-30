use core::num::NonZeroU32;

/// The SplitMix64 stream that starts from a raw state.
///
/// The stream is kept from version 0.1.0 on. Not for secrets. `Clone` and not
/// `Copy`, so that no stream is repeated unseen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seed(u64);

impl Seed {
    /// Starts from `raw`, unmixed. Every value is a good one.
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    /// The next 64 bits.
    pub const fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number below `bound`, each as likely as any other.
    ///
    /// Lemire's method on the high 32 bits of each draw. A word that would favour
    /// some results is drawn again, which happens less than every other time.
    pub const fn below(&mut self, bound: NonZeroU32) -> u32 {
        let bound = bound.get();
        // 2^32 mod bound: as many words as this are too many to share out evenly.
        let excess = bound.wrapping_neg() % bound;
        loop {
            let product = (self.draw() >> 32) * bound as u64;
            if product as u32 >= excess {
                return (product >> 32) as u32;
            }
        }
    }
}
