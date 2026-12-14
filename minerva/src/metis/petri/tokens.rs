/// Tokens remaining after a successful consumption at one place.
pub(super) struct Consumed(u64);

impl Consumed {
    pub(super) const fn check(tokens: u64, required: u64) -> Option<Self> {
        match tokens.checked_sub(required) {
            Some(remaining) => Some(Self(remaining)),
            None => None,
        }
    }

    pub(super) const fn produce(self, produced: u64) -> Option<u64> {
        self.0.checked_add(produced)
    }
}
