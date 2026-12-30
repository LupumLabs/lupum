//! What a replica says it holds.

use alloc::collections::BTreeMap;

use super::{Digest, DotRuns, Fingerprint};

/// Dots seen, and a digest per station of those still live.
///
/// The digests cover exactly the live dots within `seen`, so a peer can compare
/// like with like. Seeing a dot does not tell whether it is still live, and two
/// replicas that have seen the same can disagree about that. The digests show it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Holdings {
    pub(super) seen: DotRuns,
    pub(super) digests: BTreeMap<u32, Digest>,
}

impl Holdings {
    /// Assembles decoded parts. Their truth remains a caller premise.
    ///
    /// A digest for a station without dots in `seen` contradicts itself but
    /// does no harm. The answer is the same as without it, and
    /// [`Domain::is_behind`](super::Domain::is_behind) invites a claim in return.
    #[must_use]
    pub const fn from_parts(seen: DotRuns, digests: BTreeMap<u32, Digest>) -> Self {
        Self { seen, digests }
    }

    /// Every dot admitted to, live or gone.
    #[must_use]
    pub const fn seen(&self) -> &DotRuns {
        &self.seen
    }

    /// The digest of each station with a live dot in [`Self::seen`]. Others
    /// need none, since an absent digest equals the default one.
    #[must_use]
    pub const fn digests(&self) -> &BTreeMap<u32, Digest> {
        &self.digests
    }

    /// Fingerprints the whole value.
    ///
    /// It equals [`Fingerprint::of`] over these little-endian `u64` words: the number
    /// of runs, the station, first and last counter of each, the number of
    /// digests, and the station, live count and sum of each, all ascending.
    /// Peers compare it, so the layout is frozen.
    #[must_use]
    pub fn fingerprint(&self) -> Fingerprint {
        fingerprint(&self.seen, &self.digests)
    }
}

/// [`Holdings::fingerprint`] without the holdings.
pub(super) fn fingerprint(seen: &DotRuns, digests: &BTreeMap<u32, Digest>) -> Fingerprint {
    let (runs, rows) = (seen.run_count(), digests.len());
    let words = [runs as u64]
        .into_iter()
        .chain(seen.runs().flat_map(|run| {
            let station = u64::from(run.station());
            [station, run.first().counter(), run.last().counter()]
        }))
        .chain([rows as u64])
        .chain(
            digests
                .iter()
                .flat_map(|(&station, digest)| [u64::from(station), digest.live(), digest.sum()]),
        );
    Fingerprint::of_words(2 + 3 * (runs + rows), words)
}

/// What a replica holds, offered in exchange for what it lacks.
///
/// A claim carries no records. Its size follows runs and stations. See
/// [`Domain::changes_since`](super::Domain::changes_since) for the answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    /// Everything the sender holds. [`Domain::is_behind`](super::Domain::is_behind)
    /// relies on that. For a part under a fingerprint of the application's own, use
    /// [`Domain::changes_beyond`](super::Domain::changes_beyond) instead.
    Exact(Holdings),
    /// Less than the sender holds, for when an exact claim is too large.
    Abridged {
        /// The holdings admitted to. The answer covers the rest again.
        part: Holdings,
        /// The fingerprint of the exact claim. A peer with the same fingerprint has
        /// nothing to add.
        whole: Fingerprint,
    },
}
