use super::EpochAddress;

/// Caller-minted commitment to one exact predecessor record.
///
/// Minerva treats the bytes as opaque. The carrier owns their authenticated
/// preimage and digest suite; this type prevents predecessor and candidate
/// commitments from crossing lifecycle roles accidentally.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PredecessorRecordCommitment([u8; 32]);

impl PredecessorRecordCommitment {
    /// Brands opaque bytes for the predecessor-record role.
    #[must_use]
    pub const fn new(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// The opaque commitment bytes.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Consumes the role wrapper.
    #[must_use]
    pub const fn into_bytes(self) -> [u8; 32] {
        self.0
    }
}

/// Caller-minted commitment to one scoped candidate's canonical content.
///
/// The carrier computes this role under its frozen domain and scope. Minerva
/// compares it at lifecycle doors and does not import a hash function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CandidateContentCommitment([u8; 32]);

impl CandidateContentCommitment {
    /// Brands opaque bytes for the candidate-content role.
    #[must_use]
    pub const fn new(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// The opaque commitment bytes.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Consumes the role wrapper.
    #[must_use]
    pub const fn into_bytes(self) -> [u8; 32] {
        self.0
    }
}

/// A candidate address bound to its scoped content commitment.
///
/// Recorded-profile reports carry this whole identity. A bare address cannot
/// enter those codecs, and crash-only reports remain a separate type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CandidateReference {
    address: EpochAddress,
    content: CandidateContentCommitment,
}

impl CandidateReference {
    /// Binds an address to the carrier's candidate-content commitment.
    #[must_use]
    pub const fn new(address: EpochAddress, content: CandidateContentCommitment) -> Self {
        Self { address, content }
    }

    /// The candidate's durable epoch address.
    #[must_use]
    pub const fn address(self) -> EpochAddress {
        self.address
    }

    /// The candidate-content commitment.
    #[must_use]
    pub const fn content(self) -> CandidateContentCommitment {
        self.content
    }
}
