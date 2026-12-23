//! Clean-room cryptographic provenance attestation, Merkle inclusion proofs, and
//! CycloneDX SBOM generation for `lupum` (`MIT OR Apache-2.0`).
//!
//! Zero `unsafe` code, zero external crypto dependencies beyond `sha2`:
//! - RFC 2104 HMAC-SHA256 signing & constant-time verification over canonical
//!   SLSA-style provenance envelopes.
//! - Deterministic SHA-256 binary Merkle tree roots and inclusion proof verification.
//! - CycloneDX 1.5 JSON SBOM extraction from `Cargo.toml` or `package.json`.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::plethos::hmac_sha256;

/// Request body for `POST /api/v1/attest/sign`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct AttestSignRequest {
    /// Artifact name (for example `"lupum-0.1.1-x86_64-unknown-linux-gnu.tar.gz"`).
    pub subject_name: String,
    /// Subject UTF-8 payload (or precomputed digest text) to attest.
    pub subject_payload: String,
    /// Builder identity URI (for example `"https://lupum.io/builders/halina-boston"`).
    #[serde(default = "default_builder_id")]
    pub builder_id: String,
    /// Input material labels/digests hashed into the Merkle provenance tree.
    #[serde(default)]
    pub materials: Vec<String>,
    /// Optional archive flag to mirror the signed envelope to Plethos + Cloudflare R2.
    #[serde(default)]
    pub archive_to_plethos: bool,
}

fn default_builder_id() -> String {
    "https://lupum.io/builders/deterministic-v1".into()
}

/// One step in a binary SHA-256 Merkle inclusion proof.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct MerkleProofStep {
    /// Sibling node lowercase hex SHA-256 digest.
    pub sibling_sha256: String,
    /// True if sibling is on the right (`H(cur || sibling)`); false if on the left.
    pub sibling_on_right: bool,
}

/// Signed SLSA-style provenance attestation envelope.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct AttestationEnvelope {
    /// Envelope schema version.
    pub schema: String,
    /// Attested artifact name.
    pub subject_name: String,
    /// Lowercase hex SHA-256 digest of the attested subject payload.
    pub subject_sha256: String,
    /// Builder URI.
    pub builder_id: String,
    /// Merkle root over `[subject_sha256, material_0, ...]` leaves.
    pub materials_merkle_root: String,
    /// Inclusion proof for leaf index 0 (`subject_sha256`) inside `materials_merkle_root`.
    pub subject_merkle_proof: Vec<MerkleProofStep>,
    /// Total leaves committed in the Merkle tree.
    pub leaf_count: usize,
    /// HMAC-SHA256 hex signature minted by the gateway's attestation key.
    pub signature_hmac_sha256: String,
    /// Optional Plethos/R2 archival key when archived.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub archived_key: Option<String>,
    /// Optional Cloudflare R2 sync status.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub r2_sync: Option<String>,
}

/// Request body for `POST /api/v1/attest/verify`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct AttestVerifyRequest {
    /// Original payload bytes (UTF-8) to re-hash against `envelope.subject_sha256`.
    pub subject_payload: String,
    /// Envelope to verify fail-closed.
    pub envelope: AttestationEnvelope,
}

/// Verification report returned by `POST /api/v1/attest/verify`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct AttestVerifyReport {
    /// True iff subject hash, Merkle proof, AND HMAC signature all verified cleanly.
    pub valid: bool,
    /// True iff `SHA256(subject_payload) == envelope.subject_sha256`.
    pub subject_digest_match: bool,
    /// True iff the Merkle inclusion proof reconstructs `materials_merkle_root`.
    pub merkle_proof_valid: bool,
    /// True iff the HMAC-SHA256 envelope signature matches in constant time.
    pub signature_valid: bool,
    /// Human-readable verification verdict.
    pub detail: String,
}

/// Request body for `POST /api/v1/attest/sbom`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SbomRequest {
    /// Manifest filename (`"Cargo.toml"` or `"package.json"`).
    pub filename: String,
    /// Raw manifest UTF-8 content.
    pub content: String,
}

/// One CycloneDX component entry extracted from a manifest.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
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

/// CycloneDX 1.5 JSON SBOM summary returned by `POST /api/v1/attest/sbom`.
#[derive(Clone, Debug, Serialize)]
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
    pub components: Vec<SbomComponent>,
    /// SHA-256 digest of the canonical SBOM payload.
    pub sbom_sha256: String,
}

/// Signs a canonical SLSA-style provenance attestation envelope using `signing_key`.
///
/// # Errors
/// Refuses empty signing keys, empty subject names, or empty payloads.
pub fn sign_attestation(
    req: &AttestSignRequest,
    signing_key: &[u8],
) -> Result<AttestationEnvelope, String> {
    if signing_key.is_empty() {
        return Err("attestation signing key must not be empty".into());
    }
    let name = req.subject_name.trim();
    if name.is_empty() || name.len() > 160 {
        return Err("subject_name must be 1..=160 characters".into());
    }
    if req.subject_payload.is_empty() {
        return Err("subject_payload must not be empty".into());
    }
    if req.materials.len() > 128 {
        return Err("materials list exceeds maximum of 128 entries".into());
    }

    let subject_sha256 = sha256_hex(req.subject_payload.as_bytes());
    let mut leaves = Vec::with_capacity(1 + req.materials.len());
    leaves.push(leaf_hash(&subject_sha256));
    for mat in &req.materials {
        leaves.push(leaf_hash(mat.trim()));
    }
    let leaf_count = leaves.len();
    let (root, proof) = build_merkle_root_and_proof(&leaves, 0);
    let builder_id = req.builder_id.trim().to_owned();
    let canonical = canonical_envelope_bytes(name, &subject_sha256, &builder_id, &root, leaf_count);
    let sig = hex_encode(&hmac_sha256(signing_key, &canonical));

    Ok(AttestationEnvelope {
        schema: "lupum.slsa.provenance@1".into(),
        subject_name: name.to_owned(),
        subject_sha256,
        builder_id,
        materials_merkle_root: root,
        subject_merkle_proof: proof,
        leaf_count,
        signature_hmac_sha256: sig,
        archived_key: None,
        r2_sync: None,
    })
}

/// Verifies an [`AttestationEnvelope`] fail-closed against `subject_payload` and `signing_key`.
#[must_use]
pub fn verify_attestation(req: &AttestVerifyRequest, signing_key: &[u8]) -> AttestVerifyReport {
    let env = &req.envelope;
    let computed_subject = sha256_hex(req.subject_payload.as_bytes());
    let subject_digest_match =
        constant_time_eq(computed_subject.as_bytes(), env.subject_sha256.as_bytes());

    let merkle_proof_valid = verify_merkle_proof(
        &leaf_hash(&env.subject_sha256),
        &env.subject_merkle_proof,
        &env.materials_merkle_root,
    );

    if signing_key.is_empty() {
        return AttestVerifyReport {
            valid: false,
            subject_digest_match,
            merkle_proof_valid,
            signature_valid: false,
            detail: "attestation refused: signing key is not configured".into(),
        };
    }

    let canonical = canonical_envelope_bytes(
        &env.subject_name,
        &env.subject_sha256,
        &env.builder_id,
        &env.materials_merkle_root,
        env.leaf_count,
    );
    let expected_sig = hex_encode(&hmac_sha256(signing_key, &canonical));
    let signature_valid = constant_time_eq(
        expected_sig.as_bytes(),
        env.signature_hmac_sha256.as_bytes(),
    );

    let valid = subject_digest_match && merkle_proof_valid && signature_valid;
    let detail = if valid {
        "attestation verified: subject digest, Merkle inclusion proof, and HMAC-SHA256 signature all match".into()
    } else {
        format!(
            "attestation failed (subject_digest_match={subject_digest_match}, merkle_proof_valid={merkle_proof_valid}, signature_valid={signature_valid})"
        )
    };
    AttestVerifyReport {
        valid,
        subject_digest_match,
        merkle_proof_valid,
        signature_valid,
        detail,
    }
}

/// Extracts a CycloneDX 1.5 SBOM from a `Cargo.toml` or `package.json` manifest.
///
/// # Errors
/// Refuses empty manifests or invalid JSON for `package.json`.
pub fn generate_sbom(req: &SbomRequest) -> Result<SbomDocument, String> {
    if req.content.trim().is_empty() {
        return Err("manifest content must not be empty".into());
    }
    let lower = req.filename.trim().to_ascii_lowercase();
    let (root_package, root_license, components) =
        if lower.ends_with("package.json") || req.content.trim_start().starts_with('{') {
            parse_package_json_sbom(&req.content)?
        } else {
            parse_cargo_toml_sbom(&req.content)
        };

    let mut hasher = Sha256::new();
    hasher.update(b"lupum.sbom.cyclonedx.1.5\0");
    hasher.update(root_package.as_bytes());
    for c in &components {
        hasher.update(b"\0");
        hasher.update(c.purl.as_bytes());
    }
    let sbom_sha256 = hex_encode(&hasher.finalize());

    Ok(SbomDocument {
        bom_format: "CycloneDX".into(),
        spec_version: "1.5".into(),
        source_manifest: req.filename.trim().to_owned(),
        root_package,
        root_license,
        components,
        sbom_sha256,
    })
}

fn parse_cargo_toml_sbom(content: &str) -> (String, Option<String>, Vec<SbomComponent>) {
    let mut section = "";
    let mut root_pkg = "unknown-crate".to_owned();
    let mut root_lic = None;
    let mut components = Vec::new();

    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = &trimmed[1..trimmed.len() - 1];
            continue;
        }
        let Some((k, v)) = trimmed.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        if section == "package" {
            if key == "name" {
                root_pkg = strip_quotes(val);
            } else if key == "license" {
                root_lic = Some(strip_quotes(val));
            }
        } else if section == "dependencies" || section == "dev-dependencies" {
            let scope = if section == "dev-dependencies" {
                "dev"
            } else {
                "required"
            };
            let version = extract_cargo_version(val);
            let purl = format!("pkg:cargo/{key}@{version}");
            components.push(SbomComponent {
                name: key.to_owned(),
                version,
                purl,
                scope: scope.to_owned(),
            });
        }
    }
    (root_pkg, root_lic, components)
}

fn extract_cargo_version(val: &str) -> String {
    if val.starts_with('"') {
        return strip_quotes(val);
    }
    if let Some(idx) = val.find("version") {
        let rest = &val[idx + 7..];
        if let Some((_, rhs)) = rest.split_once('=') {
            let token = rhs.trim().split([',', '}']).next().unwrap_or("");
            let cleaned = strip_quotes(token.trim());
            if !cleaned.is_empty() {
                return cleaned;
            }
        }
    }
    "workspace".to_owned()
}

fn strip_quotes(s: &str) -> String {
    s.trim().trim_matches('"').trim_matches('\'').to_owned()
}

fn parse_package_json_sbom(
    content: &str,
) -> Result<(String, Option<String>, Vec<SbomComponent>), String> {
    let val: serde_json::Value =
        serde_json::from_str(content).map_err(|e| format!("invalid package.json: {e}"))?;
    let root_pkg = val
        .get("name")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown-npm-pkg")
        .to_owned();
    let root_lic = val
        .get("license")
        .and_then(|v| v.as_str())
        .map(ToOwned::to_owned);
    let mut components = Vec::new();
    for (field, scope) in [("dependencies", "required"), ("devDependencies", "dev")] {
        if let Some(obj) = val.get(field).and_then(|v| v.as_object()) {
            for (k, v) in obj {
                let ver = v.as_str().unwrap_or("*").to_owned();
                components.push(SbomComponent {
                    name: k.clone(),
                    version: ver.clone(),
                    purl: format!("pkg:npm/{k}@{ver}"),
                    scope: scope.to_owned(),
                });
            }
        }
    }
    Ok((root_pkg, root_lic, components))
}

fn canonical_envelope_bytes(
    subject_name: &str,
    subject_sha256: &str,
    builder_id: &str,
    merkle_root: &str,
    leaf_count: usize,
) -> Vec<u8> {
    format!(
        "lupum.slsa.provenance@1\n{subject_name}\n{subject_sha256}\n{builder_id}\n{merkle_root}\n{leaf_count}"
    )
    .into_bytes()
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

fn verify_merkle_proof(leaf: &[u8; 32], proof: &[MerkleProofStep], expected_root: &str) -> bool {
    let mut cur = *leaf;
    for step in proof {
        let Some(sib) = hex_decode_32(&step.sibling_sha256) else {
            return false;
        };
        cur = if step.sibling_on_right {
            node_hash(&cur, &sib)
        } else {
            node_hash(&sib, &cur)
        };
    }
    constant_time_eq(hex_encode(&cur).as_bytes(), expected_root.as_bytes())
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex_encode(&Sha256::digest(bytes))
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn hex_decode_32(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).ok()?;
    }
    Some(out)
}

pub(crate) fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signs_verifies_and_detects_tampering_on_attestation_and_generates_sbom() {
        let key = b"test-attestation-key";
        let env = sign_attestation(
            &AttestSignRequest {
                subject_name: "lupum-0.1.1.tar.gz".into(),
                subject_payload: "release-tarball-manifest-bytes".into(),
                builder_id: default_builder_id(),
                materials: vec!["git:abc123".into(), "rustc:1.98.0".into()],
                archive_to_plethos: false,
            },
            key,
        )
        .expect("sign succeeds");

        let ok = verify_attestation(
            &AttestVerifyRequest {
                subject_payload: "release-tarball-manifest-bytes".into(),
                envelope: env.clone(),
            },
            key,
        );
        assert!(ok.valid);

        let bad = verify_attestation(
            &AttestVerifyRequest {
                subject_payload: "tampered-bytes".into(),
                envelope: env,
            },
            key,
        );
        assert!(!bad.valid);
        assert!(!bad.subject_digest_match);

        let sbom = generate_sbom(&SbomRequest {
            filename: "Cargo.toml".into(),
            content: "[package]\nname = \"lupum\"\nlicense = \"MIT OR Apache-2.0\"\n[dependencies]\naxum = \"0.8\"\nsha2 = \"0.10\"\n".into(),
        })
        .expect("sbom parses");
        assert_eq!(sbom.bom_format, "CycloneDX");
        assert_eq!(sbom.components.len(), 2);
        assert_eq!(sbom.root_license.as_deref(), Some("MIT OR Apache-2.0"));
    }
}
