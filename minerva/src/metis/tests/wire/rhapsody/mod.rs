mod examples;
mod properties;
mod snapshot;

/// A dot literal, for the frames that spell an identity by hand.
fn d(station: u32, counter: u64) -> crate::metis::Dot {
    crate::metis::Dot::from_parts(station, counter).expect("a test literal names a real dot")
}
