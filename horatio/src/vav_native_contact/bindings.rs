// Derived from the retained actual five-argument iteration source.
pub(super) const PINS: &str = include_str!("bindings.json");
pub(super) const PINS_SHA256: &str =
    "301483689d67e7c244611c20220de7d3407b3419dc7b7fdee6b23b3e93c8649b";
pub(super) const NORMALIZED_SHA256: &str =
    "5b52495727b11b9c480d2c6573b51b163d170aaff37f93d2771871df220c7307";
#[cfg(test)]
pub(super) const BASELINE_DESTINATION: &str =
    "/Volumes/helio/tmp/issy-pins/vav-native-contact-20261205/vav.llbc";
