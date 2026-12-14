use crate::metis::DotSet;

/// Receipt for a delta merged under a named peer attribution.
///
/// [`Composer::absorb`](crate::metis::Composer::absorb) records the peer and
/// context from one [`Vouched`](crate::metis::Vouched) delta and mints this
/// receipt only after merging it. [`Purview::note`](super::Purview::note)
/// therefore cannot receive a station id separately from the context it
/// records. The caller still owns transport identity and remote-possession
/// truth: Minerva does not authenticate the source or prove that the sender
/// held an arbitrarily supplied delta.
///
/// [`trust`](Self::trust) is the direct assertion door for a context obtained
/// without an in-process merge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Received {
    /// The peer this evidence came from: the station whose row a
    /// [`note`](super::Purview::note) of this evidence raises.
    from: u32,
    /// The context attributed to the peer and read by [`note`](super::Purview::note).
    context: DotSet,
}

impl Received {
    /// The peer attributed as the source.
    #[must_use]
    pub const fn from(&self) -> u32 {
        self.from
    }

    /// Borrows the context attributed to the peer.
    #[must_use]
    pub const fn context(&self) -> &DotSet {
        &self.context
    }

    /// Mints receive-evidence directly, *asserting* that `from` has seen
    /// `context` on the caller's word alone.
    ///
    /// The direct assertion door, used when no in-process merge can mint a
    /// receipt. Both origins rely on the caller for source identity and remote
    /// possession; this origin additionally bypasses the local merge. Its use is
    /// a full-state anti-entropy exchange where the receiver has external
    /// grounds to vouch that the peer held that context. The name is the warning:
    /// an over-claim minted here
    /// makes [`Purview::note`](super::Purview::note) raise a row past what the
    /// peer actually holds, and [`owed`](super::Purview::owed) then *under*-ships,
    /// stalling convergence silently (the unsafe direction the tracker warns
    /// about). Reach for it only where the receive path cannot, and where the
    /// burden of honesty is the caller's to carry.
    #[must_use]
    pub const fn trust(from: u32, context: DotSet) -> Self {
        Self { from, context }
    }

    /// Mints a receipt for a delta already merged under the caller's vouched
    /// source attribution.
    ///
    /// Crate-internal so the public receive path cannot mint the receipt before
    /// merging. It adds no authentication or remote-possession claim.
    pub(crate) const fn witness(from: u32, context: DotSet) -> Self {
        Self { from, context }
    }
}
