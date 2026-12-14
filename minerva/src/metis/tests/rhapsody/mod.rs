mod examples;
mod properties;

/// A dot literal, for tests that spell an identity by hand. Panics on the
/// non-dot counter zero, which no test in this tree means to name.
fn d(station: u32, counter: u64) -> crate::metis::Dot {
    crate::metis::Dot::from_parts(station, counter).expect("a test literal names a real dot")
}
