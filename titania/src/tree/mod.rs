//! The SHA-256 RFC 9162 Section 2 history-tree profile.
//!
//! A [`TreeHead`] binds a root digest to its leaf count. A
//! [`ConsistencyProof`] proves that a strictly earlier, nonempty tree head is
//! a prefix commitment of a later head. An [`InclusionProof`] binds one leaf
//! to a tree head. [`HeadExtension`] also admits equal heads and growth from
//! the empty tree, which carry no consistency proof.

use sha2::{Digest as _, Sha256};
use std::{error::Error, fmt, num::NonZeroU64, str::FromStr};

/// The byte length of a SHA-256 digest.
pub const SHA256_DIGEST_BYTES: usize = 32;

/// The largest RFC 9162 consistency path representable for a `u64` tree size.
pub const MAX_CONSISTENCY_PROOF_NODES: usize = u64::BITS as usize + 1;

/// The largest RFC 9162 inclusion path representable for a `u64` tree size.
pub const MAX_INCLUSION_PROOF_NODES: usize = u64::BITS as usize;

const _: () = assert!(usize::BITS <= u64::BITS);

/// One SHA-256 output.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Sha256Digest([u8; SHA256_DIGEST_BYTES]);

impl Sha256Digest {
    /// Imports a digest from its byte representation.
    pub const fn from_bytes(bytes: [u8; SHA256_DIGEST_BYTES]) -> Self {
        Self(bytes)
    }

    /// Borrows the digest bytes.
    pub const fn as_bytes(&self) -> &[u8; SHA256_DIGEST_BYTES] {
        &self.0
    }

    /// Returns the digest bytes.
    pub const fn into_bytes(self) -> [u8; SHA256_DIGEST_BYTES] {
        self.0
    }
}

impl AsRef<[u8]> for Sha256Digest {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl From<[u8; SHA256_DIGEST_BYTES]> for Sha256Digest {
    fn from(bytes: [u8; SHA256_DIGEST_BYTES]) -> Self {
        Self::from_bytes(bytes)
    }
}

impl From<Sha256Digest> for [u8; SHA256_DIGEST_BYTES] {
    fn from(digest: Sha256Digest) -> Self {
        digest.into_bytes()
    }
}

/// A SHA-256 digest known by the caller to be an RFC 9162 leaf hash.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LeafHash(Sha256Digest);

impl LeafHash {
    /// Marks an imported digest as a leaf hash.
    pub const fn from_digest(digest: Sha256Digest) -> Self {
        Self(digest)
    }

    /// Returns the underlying digest.
    pub const fn digest(self) -> Sha256Digest {
        self.0
    }
}

/// A host-independent leaf count.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TreeSize(u64);

impl TreeSize {
    /// Creates a tree size.
    pub const fn new(leaves: u64) -> Self {
        Self(leaves)
    }

    /// Returns the leaf count.
    pub const fn get(self) -> u64 {
        self.0
    }

    /// Reports whether the tree is empty.
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    fn from_len(leaves: usize) -> Self {
        Self(leaves as u64)
    }
}

impl fmt::Display for TreeSize {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(out)
    }
}

impl From<u64> for TreeSize {
    fn from(leaves: u64) -> Self {
        Self::new(leaves)
    }
}

impl From<TreeSize> for u64 {
    fn from(size: TreeSize) -> Self {
        size.get()
    }
}

/// A zero-based position in a history tree.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct LeafIndex(u64);

impl LeafIndex {
    /// Creates a leaf index. Its range is checked against a tree head.
    pub const fn new(index: u64) -> Self {
        Self(index)
    }

    /// Returns the zero-based position.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for LeafIndex {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(out)
    }
}

/// A Merkle root bound to the number of leaves it commits to.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TreeHead {
    size: TreeSize,
    root: Sha256Digest,
}

impl TreeHead {
    /// Returns the unique head of the empty tree.
    pub fn empty() -> Self {
        Self {
            size: TreeSize::new(0),
            root: empty_digest(),
        }
    }

    /// Imports a tree head, validating the canonical empty-tree root.
    pub fn try_from_parts(size: TreeSize, root: Sha256Digest) -> Result<Self, TreeHeadError> {
        if size.is_empty() && root != empty_digest() {
            return Err(TreeHeadError::InvalidEmptyRoot);
        }
        Ok(Self { size, root })
    }

    /// Returns the committed leaf count.
    pub const fn size(self) -> TreeSize {
        self.size
    }

    /// Returns the Merkle root.
    pub const fn root(self) -> Sha256Digest {
        self.root
    }
}

/// A malformed imported tree head.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TreeHeadError {
    /// A zero-size tree did not use `SHA-256("")` as its root.
    InvalidEmptyRoot,
}

impl fmt::Display for TreeHeadError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidEmptyRoot => {
                out.write_str("a zero-size tree requires SHA-256 of empty input")
            }
        }
    }
}

impl Error for TreeHeadError {}

/// An owned, globally bounded RFC 9162 inclusion path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InclusionProof(Box<[Sha256Digest]>);

impl InclusionProof {
    /// Borrows the proof nodes in RFC order, from leaf to root.
    pub fn nodes(&self) -> &[Sha256Digest] {
        &self.0
    }

    /// Returns the owned proof nodes.
    pub fn into_nodes(self) -> Box<[Sha256Digest]> {
        self.0
    }
}

impl AsRef<[Sha256Digest]> for InclusionProof {
    fn as_ref(&self) -> &[Sha256Digest] {
        self.nodes()
    }
}

impl TryFrom<Vec<Sha256Digest>> for InclusionProof {
    type Error = InclusionProofError;

    fn try_from(nodes: Vec<Sha256Digest>) -> Result<Self, Self::Error> {
        if nodes.len() > MAX_INCLUSION_PROOF_NODES {
            return Err(InclusionProofError::TooManyNodes { nodes: nodes.len() });
        }
        Self::try_from(nodes.into_boxed_slice())
    }
}

impl TryFrom<Box<[Sha256Digest]>> for InclusionProof {
    type Error = InclusionProofError;

    fn try_from(nodes: Box<[Sha256Digest]>) -> Result<Self, Self::Error> {
        if nodes.len() > MAX_INCLUSION_PROOF_NODES {
            return Err(InclusionProofError::TooManyNodes { nodes: nodes.len() });
        }
        Ok(Self(nodes))
    }
}

/// An inclusion proof that cannot be constructed safely.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InclusionProofError {
    /// The requested position is not in the supplied tree.
    IndexOutOfRange {
        /// The requested leaf index.
        index: LeafIndex,
        /// The available tree size.
        size: TreeSize,
    },
    /// An imported path exceeded the global `u64` tree bound.
    TooManyNodes {
        /// The supplied node count.
        nodes: usize,
    },
}

impl fmt::Display for InclusionProofError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IndexOutOfRange { index, size } => {
                write!(out, "leaf index {index} is outside tree size {size}")
            }
            Self::TooManyNodes { nodes } => write!(
                out,
                "inclusion proof has {nodes} nodes; maximum is {MAX_INCLUSION_PROOF_NODES}"
            ),
        }
    }
}

impl Error for InclusionProofError {}

/// A rejected leaf inclusion claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InclusionVerificationError {
    /// The claimed position is not in the committed tree.
    IndexOutOfRange {
        /// The claimed leaf index.
        index: LeafIndex,
        /// The committed tree size.
        size: TreeSize,
    },
    /// The path cannot reach the claimed tree shape exactly.
    MalformedProof,
    /// The path does not reconstruct the committed root.
    RootMismatch,
}

impl fmt::Display for InclusionVerificationError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IndexOutOfRange { index, size } => {
                write!(out, "leaf index {index} is outside tree size {size}")
            }
            Self::MalformedProof => out.write_str("inclusion proof does not match the tree shape"),
            Self::RootMismatch => {
                out.write_str("inclusion proof does not reconstruct the tree root")
            }
        }
    }
}

impl Error for InclusionVerificationError {}

/// An owned, globally bounded RFC 9162 consistency path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConsistencyProof(Box<[Sha256Digest]>);

impl ConsistencyProof {
    /// Borrows the proof nodes in RFC order.
    pub fn nodes(&self) -> &[Sha256Digest] {
        &self.0
    }

    /// Returns the owned proof nodes.
    pub fn into_nodes(self) -> Box<[Sha256Digest]> {
        self.0
    }
}

impl AsRef<[Sha256Digest]> for ConsistencyProof {
    fn as_ref(&self) -> &[Sha256Digest] {
        self.nodes()
    }
}

impl TryFrom<Vec<Sha256Digest>> for ConsistencyProof {
    type Error = ProofError;

    fn try_from(nodes: Vec<Sha256Digest>) -> Result<Self, Self::Error> {
        Self::try_from(nodes.into_boxed_slice())
    }
}

impl TryFrom<Box<[Sha256Digest]>> for ConsistencyProof {
    type Error = ProofError;

    fn try_from(nodes: Box<[Sha256Digest]>) -> Result<Self, Self::Error> {
        if nodes.is_empty() {
            return Err(ProofError::Empty);
        }
        if nodes.len() > MAX_CONSISTENCY_PROOF_NODES {
            return Err(ProofError::TooManyNodes { nodes: nodes.len() });
        }
        Ok(Self(nodes))
    }
}

/// A consistency proof that cannot be constructed safely.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofError {
    /// A strict consistency proof cannot have an empty path.
    Empty,
    /// RFC 9162 requires a nonempty prefix strictly smaller than the tree.
    InvalidRange {
        /// The requested earlier size.
        prefix: TreeSize,
        /// The available later size.
        total: TreeSize,
    },
    /// An imported path exceeded the global `u64` tree bound.
    TooManyNodes {
        /// The supplied node count.
        nodes: usize,
    },
}

impl fmt::Display for ProofError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => out.write_str("strict consistency proof is empty"),
            Self::InvalidRange { prefix, total } => {
                write!(
                    out,
                    "consistency proof requires 0 < prefix < total, got {prefix}/{total}"
                )
            }
            Self::TooManyNodes { nodes } => write!(
                out,
                "consistency proof has {nodes} nodes; maximum is {MAX_CONSISTENCY_PROOF_NODES}"
            ),
        }
    }
}

impl Error for ProofError {}

/// A rejected consistency claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VerificationError {
    /// The heads do not satisfy `0 < earlier.size < later.size`.
    InvalidSizeOrder {
        /// The claimed earlier size.
        earlier: TreeSize,
        /// The claimed later size.
        later: TreeSize,
    },
    /// The path cannot reach the claimed tree shape exactly.
    MalformedProof,
    /// The path does not reconstruct the earlier root.
    EarlierRootMismatch,
    /// The path does not reconstruct the later root.
    LaterRootMismatch,
}

impl fmt::Display for VerificationError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSizeOrder { earlier, later } => write!(
                out,
                "consistency verification requires 0 < earlier < later, got {earlier}/{later}"
            ),
            Self::MalformedProof => {
                out.write_str("consistency proof does not match the tree shape")
            }
            Self::EarlierRootMismatch => {
                out.write_str("consistency proof does not reconstruct the earlier root")
            }
            Self::LaterRootMismatch => {
                out.write_str("consistency proof does not reconstruct the later root")
            }
        }
    }
}

impl Error for VerificationError {}

fn empty_digest() -> Sha256Digest {
    Sha256Digest(Sha256::digest([]).into())
}

/// Computes `SHA-256(0x00 || entry)`.
pub fn leaf_hash(entry: &[u8]) -> LeafHash {
    let mut hasher = Sha256::new();
    hasher.update([0x00]);
    hasher.update(entry);
    LeafHash(Sha256Digest(hasher.finalize().into()))
}

fn node_hash(left: &Sha256Digest, right: &Sha256Digest) -> Sha256Digest {
    let mut hasher = Sha256::new();
    hasher.update([0x01]);
    hasher.update(left);
    hasher.update(right);
    Sha256Digest(hasher.finalize().into())
}

/// Computes the RFC 9162 Merkle tree head for prehashed leaves.
pub fn tree_head(leaves: &[LeafHash]) -> TreeHead {
    TreeHead {
        size: TreeSize::from_len(leaves.len()),
        root: merkle_tree_hash(leaves),
    }
}

fn merkle_tree_hash(leaves: &[LeafHash]) -> Sha256Digest {
    if leaves.is_empty() {
        empty_digest()
    } else if leaves.len() == 1 {
        leaves[0].digest()
    } else {
        let split = split_point(leaves.len());
        node_hash(
            &merkle_tree_hash(&leaves[..split]),
            &merkle_tree_hash(&leaves[split..]),
        )
    }
}

fn split_point(count: usize) -> usize {
    debug_assert!(count >= 2);
    1 << (count - 1).ilog2()
}

/// Generates the unique minimal proof for a leaf in the supplied tree.
pub fn inclusion_proof(
    leaves: &[LeafHash],
    index: LeafIndex,
) -> Result<InclusionProof, InclusionProofError> {
    let size = TreeSize::from_len(leaves.len());
    if index.get() >= size.get() {
        return Err(InclusionProofError::IndexOutOfRange { index, size });
    }

    let mut nodes = Vec::new();
    inclusion_path(leaves, index.get() as usize, &mut nodes);
    InclusionProof::try_from(nodes)
}

fn inclusion_path(leaves: &[LeafHash], index: usize, nodes: &mut Vec<Sha256Digest>) {
    if leaves.len() == 1 {
        return;
    }
    let split = split_point(leaves.len());
    if index < split {
        inclusion_path(&leaves[..split], index, nodes);
        nodes.push(merkle_tree_hash(&leaves[split..]));
    } else {
        inclusion_path(&leaves[split..], index - split, nodes);
        nodes.push(merkle_tree_hash(&leaves[..split]));
    }
}

/// Verifies that a leaf at an index belongs to the supplied tree head.
pub fn verify_inclusion(
    leaf: LeafHash,
    index: LeafIndex,
    head: TreeHead,
    proof: &InclusionProof,
) -> Result<(), InclusionVerificationError> {
    let size = head.size().get();
    if index.get() >= size {
        return Err(InclusionVerificationError::IndexOutOfRange {
            index,
            size: head.size(),
        });
    }

    let mut leaf_index = index.get();
    let mut last_index = size - 1;
    let mut root = leaf.digest();
    for sibling in proof.nodes() {
        if last_index == 0 {
            return Err(InclusionVerificationError::MalformedProof);
        }
        if leaf_index & 1 == 1 || leaf_index == last_index {
            root = node_hash(sibling, &root);
            while leaf_index != 0 && leaf_index & 1 == 0 {
                leaf_index >>= 1;
                last_index >>= 1;
            }
        } else {
            root = node_hash(&root, sibling);
        }
        leaf_index >>= 1;
        last_index >>= 1;
    }

    if last_index != 0 {
        return Err(InclusionVerificationError::MalformedProof);
    }
    if root != head.root() {
        return Err(InclusionVerificationError::RootMismatch);
    }
    Ok(())
}

/// Generates the unique minimal proof for a strict earlier prefix.
pub fn consistency_proof(
    leaves: &[LeafHash],
    prefix: NonZeroU64,
) -> Result<ConsistencyProof, ProofError> {
    let prefix_size = TreeSize::new(prefix.get());
    let total = TreeSize::from_len(leaves.len());
    if prefix_size >= total {
        return Err(ProofError::InvalidRange {
            prefix: prefix_size,
            total,
        });
    }

    let nodes = subproof(leaves, prefix.get() as usize, true);
    ConsistencyProof::try_from(nodes)
}

fn subproof(leaves: &[LeafHash], prefix: usize, whole: bool) -> Vec<Sha256Digest> {
    if prefix == leaves.len() {
        return if whole {
            Vec::new()
        } else {
            vec![merkle_tree_hash(leaves)]
        };
    }
    let split = split_point(leaves.len());
    if prefix <= split {
        let mut proof = subproof(&leaves[..split], prefix, whole);
        proof.push(merkle_tree_hash(&leaves[split..]));
        proof
    } else {
        let mut proof = subproof(&leaves[split..], prefix - split, false);
        proof.push(merkle_tree_hash(&leaves[..split]));
        proof
    }
}

/// Verifies an RFC 9162 consistency proof between two strict tree snapshots.
pub fn verify_consistency(
    earlier: TreeHead,
    later: TreeHead,
    proof: &ConsistencyProof,
) -> Result<(), VerificationError> {
    let prefix = earlier.size.get();
    let total = later.size.get();
    if prefix == 0 || prefix >= total {
        return Err(VerificationError::InvalidSizeOrder {
            earlier: earlier.size,
            later: later.size,
        });
    }
    let nodes = proof.nodes();
    let (seed, mut proof_index) = if prefix.is_power_of_two() {
        (earlier.root, 0)
    } else {
        (nodes[0], 1)
    };
    let mut from_earlier = seed;
    let mut from_later = seed;
    let mut prefix_index = prefix - 1;
    let mut total_index = total - 1;
    let shared = prefix_index.trailing_ones();
    prefix_index >>= shared;
    total_index >>= shared;

    while proof_index < nodes.len() && total_index != 0 {
        let sibling = nodes[proof_index];
        if prefix_index & 1 == 1 || prefix_index == total_index {
            from_earlier = node_hash(&sibling, &from_earlier);
            from_later = node_hash(&sibling, &from_later);
            if prefix_index & 1 == 0 {
                let align = prefix_index.trailing_zeros();
                prefix_index >>= align;
                total_index >>= align;
            }
        } else {
            from_later = node_hash(&from_later, &sibling);
        }
        prefix_index >>= 1;
        total_index >>= 1;
        proof_index += 1;
    }

    if proof_index != nodes.len() || total_index != 0 {
        return Err(VerificationError::MalformedProof);
    }
    if from_earlier != earlier.root {
        return Err(VerificationError::EarlierRootMismatch);
    }
    if from_later != later.root {
        return Err(VerificationError::LaterRootMismatch);
    }
    Ok(())
}

// The text codecs follow the extracted graph, keeping its recorded source
// spans fixed.

const SHA256_HEX_DIGITS: usize = 2 * SHA256_DIGEST_BYTES;

impl Sha256Digest {
    /// Parses exactly 64 lowercase hex digits, the [`fmt::LowerHex`] form.
    ///
    /// Uppercase digits, whitespace, and a `0x` prefix are refused.
    pub const fn from_lower_hex(text: &str) -> Result<Self, DigestHexError> {
        let digits = text.as_bytes();
        if digits.len() != SHA256_HEX_DIGITS {
            return Err(DigestHexError::InvalidLength {
                length: digits.len(),
            });
        }
        let mut bytes = [0; SHA256_DIGEST_BYTES];
        let mut index = 0;
        while index < SHA256_HEX_DIGITS {
            let nibble = match digits[index] {
                digit @ b'0'..=b'9' => digit - b'0',
                digit @ b'a'..=b'f' => digit - b'a' + 10,
                _ => return Err(DigestHexError::InvalidDigit { index }),
            };
            bytes[index / 2] |= nibble << (4 * (1 - index % 2));
            index += 1;
        }
        Ok(Self(bytes))
    }
}

/// Writes 64 lowercase hex digits. Formatter flags are ignored, so `{:#x}`
/// adds no `0x` prefix.
impl fmt::LowerHex for Sha256Digest {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(out, "{byte:02x}"))
    }
}

/// A refused digest spelling. It never retains the rejected text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DigestHexError {
    /// The text is not exactly 64 bytes long.
    InvalidLength {
        /// The supplied byte length.
        length: usize,
    },
    /// A byte is not a lowercase hex digit.
    InvalidDigit {
        /// The zero-based byte offset.
        index: usize,
    },
}

impl fmt::Display for DigestHexError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLength { length } => write!(
                out,
                "digest hex has {length} bytes; expected {SHA256_HEX_DIGITS}"
            ),
            Self::InvalidDigit { index } => {
                write!(out, "digest hex byte {index} is not a lowercase hex digit")
            }
        }
    }
}

impl Error for DigestHexError {}

/// The length of the longest canonical decimal `u64`.
const TREE_SIZE_MAX_DIGITS: usize = u64::MAX.ilog10() as usize + 1;

/// Parses the canonical decimal form, exactly the plain `{}` output.
///
/// A sign, whitespace, a leading zero other than `0` itself, and a value above
/// `u64::MAX` are refused. Refusals apply in the order of
/// [`TreeSizeParseError`]'s variants: the length is judged before any byte, so
/// at most 20 bytes are read.
impl FromStr for TreeSize {
    type Err = TreeSizeParseError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let digits = text.as_bytes();
        if digits.is_empty() {
            return Err(TreeSizeParseError::Empty);
        }
        if digits.len() > TREE_SIZE_MAX_DIGITS {
            return Err(TreeSizeParseError::TooLong {
                length: digits.len(),
            });
        }
        if let Some(index) = digits.iter().position(|digit| !digit.is_ascii_digit()) {
            return Err(TreeSizeParseError::InvalidDigit { index });
        }
        if digits.len() > 1 && digits[0] == b'0' {
            return Err(TreeSizeParseError::LeadingZero);
        }
        // Only overflow remains: `u64` parsing accepts every unsigned digit run.
        text.parse()
            .map(Self)
            .map_err(|_| TreeSizeParseError::Overflow)
    }
}

/// A refused tree-size spelling. It never retains the rejected text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TreeSizeParseError {
    /// The text is empty.
    Empty,
    /// The text is longer than any decimal `u64`. Its bytes were not read.
    TooLong {
        /// The supplied byte length.
        length: usize,
    },
    /// A byte is not an ASCII digit.
    InvalidDigit {
        /// The zero-based byte offset.
        index: usize,
    },
    /// A multi-digit size starts with `0`.
    LeadingZero,
    /// The value exceeds `u64::MAX`.
    Overflow,
}

impl fmt::Display for TreeSizeParseError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => out.write_str("tree size is empty"),
            Self::TooLong { length } => write!(
                out,
                "tree size has {length} bytes; at most {TREE_SIZE_MAX_DIGITS} fit a u64"
            ),
            Self::InvalidDigit { index } => {
                write!(out, "tree size byte {index} is not an ASCII digit")
            }
            Self::LeadingZero => out.write_str("tree size has a leading zero"),
            Self::Overflow => out.write_str("tree size exceeds u64::MAX"),
        }
    }
}

impl Error for TreeSizeParseError {}

#[cfg(test)]
mod tests;

mod extension;
pub use extension::{
    ExtensionError, HeadExtension, NonEmptyHead, SpliceError, VerifiedExtension, try_splice,
};
