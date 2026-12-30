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

    fn view(&self, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Bytes hashed", self.bytes as f64)
    }
}

/// Equality with the supplied receipt. This does not authenticate its issuer.
#[derive(Deserialize, Serialize)]
pub struct Comparison {
    /// Whether the complete commitment matches.
    pub matches: bool,
}

impl Comparison {
    fn view(&self, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Receipt matches", u8::from(self.matches).into())
    }
}

fn manifest(name: &'static str) -> Result<Manifest, DefinitionError> {
    Manifest::new(
        name,
        CapabilitySet::EMPTY,
        Limits::new(32, 2 << 20, MAX_BYTES)?,
    )
}

fn request<'a, I>(event: Event<'a, Object<I>>) -> Result<&'a I, AttestError> {
    match event {
        Event::Run(Object(input)) => Ok(input),
        Event::Select { .. } => Err(AttestError::Control),
    }
}

fn charge(work: &mut Work<'_>, bytes: usize) -> Result<(), AttestError> {
    let units = u32::try_from(bytes).map_err(|_| AttestError::Budget)?;
    work.charge(units).map_err(|_| AttestError::Budget)
}

impl Component for Hash {
    type State = ();
    type Input = Object<Payload>;
    type Output = DigestReceipt;
    type Error = AttestError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.receipt")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), DigestReceipt>, AttestError> {
        let bytes = request(event)?.payload.as_bytes();
        charge(work, bytes.len())?;
        Ok(Step::new((), DigestReceipt::new(bytes)))
    }

    fn view(visible: &DigestReceipt, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        visible.view(frame)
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

impl Component for Commit {
    type State = ();
    type Input = Object<Subject>;
    type Output = Provenance;
    type Error = AttestError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.provenance")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Provenance>, AttestError> {
        let input = request(event)?;
        let receipt = commitment(&input.subject_payload, &input.materials, work)?;
        Ok(Step::new((), receipt))
    }

    fn view(visible: &Provenance, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Leaves", visible.leaf_count as f64)?;
        frame.metric("Proof depth", visible.subject_merkle_proof.len() as f64)
    }
}

impl Component for VerifyProvenance {
    type State = ();
    type Input = Object<CheckProvenance>;
    type Output = Comparison;
    type Error = AttestError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.verify_provenance")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Comparison>, AttestError> {
        let input = request(event)?;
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
        Ok(Step::new(
            (),
            Comparison {
                matches: actual == *expected,
            },
        ))
    }

    fn view(visible: &Comparison, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        visible.view(frame)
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

impl Component for SbomReceipt {
    type State = ();
    type Input = Object<SbomDocument>;
    type Output = DigestReceipt;
    type Error = AttestError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.sbom_receipt")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), DigestReceipt>, AttestError> {
        Ok(Step::new((), full_receipt(request(event)?, work)?))
    }

    fn view(visible: &DigestReceipt, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        visible.view(frame)
    }
}

impl Component for VerifySbom {
    type State = ();
    type Input = Object<CheckSbom>;
    type Output = Comparison;
    type Error = AttestError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.attest.verify_sbom")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Comparison>, AttestError> {
        let input = request(event)?;
        if !is_digest(&input.expected_sha256) {
            return Err(AttestError::Receipt);
        }
        let actual = full_receipt(&input.document.0, work)?;
        Ok(Step::new(
            (),
            Comparison {
                matches: actual.sha256 == input.expected_sha256,
            },
        ))
    }

    fn view(visible: &Comparison, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        visible.view(frame)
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
    /// Attestations have no mutable controls.
    Control,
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
            Self::Control => "unexpected control",
            Self::Budget => "insufficient attestation budget",
        })
    }
}

impl core::error::Error for AttestError {}
