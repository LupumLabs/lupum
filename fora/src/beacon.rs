//! The anti-entropy summary.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use minerva::metis::DotSet;

use crate::record::Print;
use crate::wire;

/// What a board has seen, and a digest per station of what survives of that.
///
/// Its size follows the number of stations, not messages. A context alone cannot show that a
/// peer still holds what this board retired; the digests can, so converged peers stay silent.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Beacon {
    pub(crate) seen: DotSet,
    pub(crate) live: BTreeMap<u32, u64>,
    /// Set when `seen` leaves out what lies past a gap: the print of the whole beacon.
    pub(crate) whole: Option<Print>,
}

impl Beacon {
    /// Encodes the beacon as one frame.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        wire::encode_beacon(self)
    }

    pub(crate) fn print(&self) -> Print {
        Print::of(&self.encode())
    }

    /// The identities the sender admits to having seen, live or retired. A crowded beacon omits
    /// those past a gap.
    #[must_use]
    pub const fn seen(&self) -> &DotSet {
        &self.seen
    }
}
