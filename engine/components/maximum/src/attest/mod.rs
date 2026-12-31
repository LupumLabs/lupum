//! SHA-256 receipts and the public inputs to gateway provenance and SBOM verification.
//! Signing authority and archival effects stay in the host.

mod component;
pub use component::{
    AttestError, CheckProvenance, CheckSbom, Commit, Comparison, DigestReceipt, Hash, Payload,
    SbomReceipt, Subject, VerifyProvenance, VerifySbom,
};

use crate::input::Object;
use alloc::{string::String, vec::Vec};
use core::fmt;
use serde::{Deserialize, Deserializer, Serialize};
use sha2::{Digest, Sha256};

/// One step in a binary SHA-256 Merkle inclusion proof.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct MerkleProofStep {
    /// Sibling node lowercase hex SHA-256 digest.
    pub sibling_sha256: String,
    /// True if sibling is on the right (`H(cur || sibling)`); false if on the left.
    pub sibling_on_right: bool,
}

/// One CycloneDX component entry extracted from a manifest.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SbomComponent {
    /// Package name.
    pub name: String,
    /// Declared version requirement or exact version.
    pub version: String,
    /// Package URL (`pkg:cargo/...` or `pkg:npm/...`).
    pub purl: String,
    /// Scope (`"required"` or `"dev"`).
    pub scope: String,
}

/// CycloneDX 1.5 summary returned by the gateway.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SbomDocument {
    /// Always `"CycloneDX"`.
    #[serde(rename = "bomFormat")]
    pub bom_format: String,
    /// Always `"1.5"`.
    #[serde(rename = "specVersion")]
    pub spec_version: String,
    /// Source manifest filename.
    pub source_manifest: String,
    /// Detected package name from manifest.
    pub root_package: String,
    /// Detected SPDX license expression, if present.
    pub root_license: Option<String>,
    /// Extracted components.
    #[serde(deserialize_with = "read_components")]
    pub components: Vec<SbomComponent>,
    /// Legacy digest of the root package and ordered package URLs.
    pub sbom_sha256: String,
}

fn read_components<'de, D: Deserializer<'de>>(de: D) -> Result<Vec<SbomComponent>, D::Error> {
    Ok(crate::input::list::<_, Object<SbomComponent>, 128>(de)?
        .into_iter()
        .map(|Object(item)| item)
        .collect())
}

fn leaf_hash(s: &str) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update([0x00]);
    h.update(s.as_bytes());
    h.finalize().into()
}

fn node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update([0x01]);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

fn build_merkle_root_and_proof(
    leaves: &[[u8; 32]],
    mut index: usize,
) -> (String, Vec<MerkleProofStep>) {
    let mut level = leaves.to_vec();
    let mut proof = Vec::new();
    while level.len() > 1 {
        if level.len() % 2 == 1 {
            let last = *level.last().expect("non-empty");
            level.push(last);
        }
        let sibling_idx = if index.is_multiple_of(2) {
            index + 1
        } else {
            index - 1
        };
        proof.push(MerkleProofStep {
            sibling_sha256: hex_encode(&level[sibling_idx]),
            sibling_on_right: index.is_multiple_of(2),
        });
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.as_chunks::<2>().0 {
            next.push(node_hash(&pair[0], &pair[1]));
        }
        level = next;
        index /= 2;
    }
    (hex_encode(&level[0]), proof)
}

/// Checks the subject digest's inclusion under the supplied root.
/// The signed gateway envelope authenticates the root separately.
pub fn verify_subject_proof(
    subject_sha256: &str,
    proof: &[MerkleProofStep],
    expected_root: &str,
) -> bool {
    if proof.len() > 8 || !is_digest(subject_sha256) || !is_digest(expected_root) {
        return false;
    }
    let mut cur = leaf_hash(subject_sha256);
    for step in proof {
        if !step.sibling_on_right {
            return false;
        }
        let Some(sib) = hex_decode_32(&step.sibling_sha256) else {
            return false;
        };
        cur = node_hash(&cur, &sib);
    }
    hex_encode(&cur) == expected_root
}

/// Lowercase SHA-256 digest of the exact bytes.
pub fn sha256_hex(bytes: &[u8]) -> String {
    hex_encode(&Sha256::digest(bytes))
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use core::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn hex_decode_32(s: &str) -> Option<[u8; 32]> {
    if !is_digest(s) {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).ok()?;
    }
    Some(out)
}

fn is_digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

// The gateway also reads MerkleProofStep in existing signed envelopes.
// Only the component's closed input schema rejects extension fields.
fn read_proof<'de, D: Deserializer<'de>>(de: D) -> Result<Vec<MerkleProofStep>, D::Error> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Step {
        sibling_sha256: String,
        sibling_on_right: bool,
    }
    Ok(crate::input::list::<_, Object<Step>, 8>(de)?
        .into_iter()
        .map(|Object(step)| MerkleProofStep {
            sibling_sha256: step.sibling_sha256,
            sibling_on_right: step.sibling_on_right,
        })
        .collect())
}

/// Public provenance committed by the gateway signature.
/// A receipt alone does not authenticate a builder.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Provenance {
    /// SHA-256 of the UTF-8 subject, in lowercase hexadecimal.
    pub subject_sha256: String,
    /// Root over the subject digest followed by the trimmed material labels.
    pub materials_merkle_root: String,
    /// Inclusion path of the subject digest in the first leaf.
    #[serde(deserialize_with = "read_proof")]
    pub subject_merkle_proof: Vec<MerkleProofStep>,
    /// Count before padding odd levels of the tree.
    pub leaf_count: usize,
}

/// A request outside the gateway's provenance contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProvenanceError {
    /// No subject payload was supplied.
    EmptySubject,
    /// The material list exceeded 128 entries.
    TooManyMaterials,
}

impl fmt::Display for ProvenanceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EmptySubject => "subject_payload must not be empty",
            Self::TooManyMaterials => "materials list exceeds maximum of 128 entries",
        })
    }
}

impl core::error::Error for ProvenanceError {}

impl Provenance {
    /// Builds the gateway commitment over a nonempty subject and up to 128 materials.
    pub fn new(subject_payload: &str, materials: &[String]) -> Result<Self, ProvenanceError> {
        if subject_payload.is_empty() {
            return Err(ProvenanceError::EmptySubject);
        }
        if materials.len() > 128 {
            return Err(ProvenanceError::TooManyMaterials);
        }
        let subject_sha256 = sha256_hex(subject_payload.as_bytes());
        let mut leaves = Vec::with_capacity(1 + materials.len());
        leaves.push(leaf_hash(&subject_sha256));
        leaves.extend(materials.iter().map(|m| leaf_hash(m.trim())));
        let (materials_merkle_root, subject_merkle_proof) = build_merkle_root_and_proof(&leaves, 0);
        Ok(Self {
            subject_sha256,
            materials_merkle_root,
            subject_merkle_proof,
            leaf_count: leaves.len(),
        })
    }
}

/// The existing gateway digest covers the root package and ordered package URLs.
/// Pin the full document receipt separately to cover license and scope.
pub fn sbom_sha256(root_package: &str, components: &[SbomComponent]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.sbom.cyclonedx.1.5\0");
    hasher.update(root_package.as_bytes());
    for component in components {
        hasher.update(b"\0");
        hasher.update(component.purl.as_bytes());
    }
    hex_encode(&hasher.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn rejects_material_leaf_proof_as_subject() {
        let fake_subject = sha256_hex(b"material-payload");
        let prov = Provenance::new("real-subject", core::slice::from_ref(&fake_subject))
            .expect("provenance builds");
        assert!(verify_subject_proof(
            &prov.subject_sha256,
            &prov.subject_merkle_proof,
            &prov.materials_merkle_root
        ));

        // Build an authentic Merkle inclusion proof for leaf index 1 (the material leaf).
        let leaves = vec![leaf_hash(&prov.subject_sha256), leaf_hash(&fake_subject)];
        let (root, material_proof) = build_merkle_root_and_proof(&leaves, 1);
        assert_eq!(root, prov.materials_merkle_root);
        assert!(!material_proof[0].sibling_on_right);
        assert!(!verify_subject_proof(
            &fake_subject,
            &material_proof,
            &prov.materials_merkle_root
        ));
    }

    #[test]
    fn rejects_uppercase_hex_in_sibling_digest() {
        let prov =
            Provenance::new("subject-payload", &["material-0".into()]).expect("provenance builds");
        let mut proof = prov.subject_merkle_proof.clone();
        proof[0].sibling_sha256 = proof[0].sibling_sha256.to_ascii_uppercase();
        assert_ne!(
            proof[0].sibling_sha256,
            prov.subject_merkle_proof[0].sibling_sha256
        );
        assert!(!verify_subject_proof(
            &prov.subject_sha256,
            &proof,
            &prov.materials_merkle_root
        ));
    }
}
