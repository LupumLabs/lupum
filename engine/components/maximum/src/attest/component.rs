//! Unsigned commitments over exact input. Trust in a comparison comes from
//! pinning the expected receipt outside the request.

use super::{Provenance, ProvenanceError, SbomDocument, is_digest, sbom_sha256, sha256_hex};
use crate::input::Object;
use alloc::{collections::BTreeSet, format, string::String, vec::Vec};
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Serialize};

const MAX_BYTES: usize = 64 * 1024;

/// Hash the decoded UTF-8 bytes of one string.
pub struct Hash;
/// Compute the public portion of a gateway provenance envelope.
pub struct Commit;
/// Compare a reconstructed commitment to the supplied receipt.
pub struct VerifyProvenance;
/// Hash a validated gateway SBOM, including its scope and license metadata.
pub struct SbomReceipt;
/// Compare a validated SBOM to the supplied full-document digest.
pub struct VerifySbom;

/// Exact UTF-8 content, including whitespace.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Payload {
    /// Content to hash.
    pub payload: String,
}

/// Subject bytes and ordered gateway material labels.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Subject {
    /// Nonempty artifact content.
    pub subject_payload: String,
    /// Up to 128 nonblank labels. The gateway trims surrounding whitespace.
    #[serde(default, deserialize_with = "crate::input::list::<_, _, 128>")]
    pub materials: Vec<String>,
}

/// Inputs and an independently obtained provenance receipt.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckProvenance {
    /// Nonempty artifact content.
    pub subject_payload: String,
    /// Ordered material labels.
    #[serde(default, deserialize_with = "crate::input::list::<_, _, 128>")]
    pub materials: Vec<String>,
    /// All fields participate in the comparison.
    pub expected: Object<Provenance>,
}

/// Full gateway SBOM and its expected canonical digest.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckSbom {
    /// Gateway summary, including its legacy package-URL digest.
    pub document: Object<SbomDocument>,
    /// Digest from [`SbomReceipt`].
    pub expected_sha256: String,
}

/// Digest without the original content.
#[derive(Deserialize, Serialize)]
pub struct DigestReceipt {
    /// Lowercase hexadecimal SHA-256.
    pub sha256: String,
    /// Exact number of bytes hashed.
    pub bytes: usize,
}

impl DigestReceipt {
    fn new(bytes: &[u8]) -> Self {
        Self {
            sha256: sha256_hex(bytes),
            bytes: bytes.len(),
        }
    }
}

/// Equality with the supplied receipt. This does not authenticate its issuer.
#[derive(Deserialize, Serialize)]
pub struct Comparison {
    /// Whether the complete commitment matches.
    pub matches: bool,
}

fn manifest(name: &'static str) -> Result<Manifest, DefinitionError> {
    Manifest::new(
        name,
        CapabilitySet::EMPTY,
        Limits::new(32, 2 << 20, MAX_BYTES)?,
    )
}

fn charge(work: &mut Work<'_>, bytes: usize) -> Result<(), AttestError> {
    let units = u64::try_from(bytes).map_err(|_| AttestError::Budget)?;
    work.charge(units).map_err(|_| AttestError::Budget)
}

impl Hash {
    fn measure(input: &Payload, work: &mut Work<'_>) -> Result<DigestReceipt, AttestError> {
        let bytes = input.payload.as_bytes();
        charge(work, bytes.len())?;
        Ok(DigestReceipt::new(bytes))
    }
}

measurement!(Hash, Object<Payload>, DigestReceipt, AttestError);

impl Operation for Hash {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.receipt")
    }
}

fn commitment(
    subject: &str,
    materials: &[String],
    work: &mut Work<'_>,
) -> Result<Provenance, AttestError> {
    charge(work, subject.len())?;
    for material in materials {
        // Reserve the label plus a leaf and an internal node before hashing.
        charge(work, material.len().saturating_add(128))?;
        if material.len() > 512 || material.trim().is_empty() {
            return Err(AttestError::Material);
        }
    }
    Provenance::new(subject, materials).map_err(AttestError::Provenance)
}

impl Commit {
    fn measure(input: &Subject, work: &mut Work<'_>) -> Result<Provenance, AttestError> {
        commitment(&input.subject_payload, &input.materials, work)
    }
}

measurement!(Commit, Object<Subject>, Provenance, AttestError);

impl Operation for Commit {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.provenance")
    }
}

impl VerifyProvenance {
    fn measure(input: &CheckProvenance, work: &mut Work<'_>) -> Result<Comparison, AttestError> {
        let expected = &input.expected.0;
        if !(1..=129).contains(&expected.leaf_count)
            || !is_digest(&expected.subject_sha256)
            || !is_digest(&expected.materials_merkle_root)
            || expected
                .subject_merkle_proof
                .iter()
                .any(|step| !is_digest(&step.sibling_sha256))
        {
            return Err(AttestError::Receipt);
        }
        let actual = commitment(&input.subject_payload, &input.materials, work)?;
        // Odd levels duplicate their final leaf. Bind the count and path too.
        Ok(Comparison {
            matches: actual == *expected,
        })
    }
}

measurement!(
    VerifyProvenance,
    Object<CheckProvenance>,
    Comparison,
    AttestError
);

impl Operation for VerifyProvenance {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.verify_provenance")
    }
}

fn label(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 512
        && value.trim() == value
        && !value.contains(char::is_control)
}

fn full_receipt(doc: &SbomDocument, work: &mut Work<'_>) -> Result<DigestReceipt, AttestError> {
    // Reserve a full packet for structural checks and another for encoding.
    charge(work, 2 * MAX_BYTES)?;
    let ecosystem = match doc.source_manifest.as_str() {
        "Cargo.toml" => "cargo",
        "package.json" => "npm",
        _ => return Err(AttestError::Document),
    };
    if doc.bom_format != "CycloneDX"
        || doc.spec_version != "1.5"
        || !label(&doc.root_package)
        || doc.root_license.as_deref().is_some_and(|s| !label(s))
        || doc.sbom_sha256 != sbom_sha256(&doc.root_package, &doc.components)
    {
        return Err(AttestError::Document);
    }
    let mut seen = BTreeSet::new();
    for item in &doc.components {
        if !label(&item.name)
            || !label(&item.version)
            || !matches!(item.scope.as_str(), "required" | "dev")
            || !seen.insert((&item.scope, &item.name))
            || item.purl != format!("pkg:{ecosystem}/{}@{}", item.name, item.version)
        {
            return Err(AttestError::Document);
        }
    }
    // The typed encoding fixes field order and normalizes an absent license
    // to null. The package sequence remains significant.
    let bytes = serde_json::to_vec(doc).map_err(|_| AttestError::Document)?;
    Ok(DigestReceipt::new(&bytes))
}

impl SbomReceipt {
    fn measure(input: &SbomDocument, work: &mut Work<'_>) -> Result<DigestReceipt, AttestError> {
        full_receipt(input, work)
    }
}

measurement!(
    SbomReceipt,
    Object<SbomDocument>,
    DigestReceipt,
    AttestError
);

impl Operation for SbomReceipt {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.sbom_receipt")
    }
}

impl VerifySbom {
    fn measure(input: &CheckSbom, work: &mut Work<'_>) -> Result<Comparison, AttestError> {
        if !is_digest(&input.expected_sha256) {
            return Err(AttestError::Receipt);
        }
        let actual = full_receipt(&input.document.0, work)?;
        Ok(Comparison {
            matches: actual.sha256 == input.expected_sha256,
        })
    }
}

measurement!(VerifySbom, Object<CheckSbom>, Comparison, AttestError);

impl Operation for VerifySbom {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.verify_sbom")
    }
}

/// Refusals contain neither artifacts nor package names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttestError {
    /// Invalid subject or count.
    Provenance(ProvenanceError),
    /// A material was blank or over 512 bytes.
    Material,
    /// A supplied commitment was malformed.
    Receipt,
    /// An invalid or inconsistent gateway SBOM.
    Document,
    /// Insufficient remaining work.
    Budget,
}

impl fmt::Display for AttestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Provenance(err) => return err.fmt(f),
            Self::Material => "invalid material label",
            Self::Receipt => "invalid reference receipt",
            Self::Document => "invalid SBOM",
            Self::Budget => "insufficient attestation budget",
        })
    }
}

impl core::error::Error for AttestError {}
