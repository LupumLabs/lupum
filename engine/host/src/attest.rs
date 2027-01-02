//! Gateway signing, authentication and manifest extraction.
//! The public commitments are shared with `maximum::attest`.

pub use maximum::attest::{MerkleProofStep, SbomComponent, SbomDocument};
use maximum::attest::{Provenance, sbom_sha256, sha256_hex, verify_subject_proof};
use serde::{Deserialize, Serialize};

use crate::plethos::hmac_sha256;
use maximum::audit::toml_license;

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

const ATTESTATION_SCHEMA_V1: &str = "lupum.slsa.provenance@1";
const ATTESTATION_CANONICAL_DOMAIN_V2: &[u8] = b"lupum.slsa.canonical.v2";

fn is_valid_label(s: &str, max: usize) -> bool {
    !s.is_empty() && s.len() <= max && s.trim() == s && !s.chars().any(char::is_control)
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn validate_attestation_envelope(env: &AttestationEnvelope) -> Result<(), &'static str> {
    if env.schema != ATTESTATION_SCHEMA_V1 {
        Err("unsupported attestation schema")
    } else if !is_valid_label(&env.subject_name, 160) {
        Err("invalid subject_name")
    } else if !is_valid_label(&env.builder_id, 256) {
        Err("invalid builder_id")
    } else if !is_valid_sha256_hex(&env.subject_sha256) {
        Err("invalid subject_sha256")
    } else if !is_valid_sha256_hex(&env.materials_merkle_root) {
        Err("invalid materials_merkle_root")
    } else if env.leaf_count == 0 {
        Err("invalid leaf_count")
    } else {
        Ok(())
    }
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
    if req.subject_name.chars().any(char::is_control)
        || req.builder_id.chars().any(char::is_control)
    {
        return Err("attestation metadata must not contain control characters".into());
    }
    let name = req.subject_name.trim();
    if name.is_empty() || name.len() > 160 {
        return Err("subject_name must be 1..=160 characters".into());
    }
    let Provenance {
        subject_sha256,
        materials_merkle_root: root,
        subject_merkle_proof: proof,
        leaf_count,
    } = Provenance::new(&req.subject_payload, &req.materials).map_err(|err| err.to_string())?;
    let builder_id = req.builder_id.trim().to_owned();
    if !is_valid_label(&builder_id, 256) || leaf_count == 0 {
        return Err("invalid builder_id or empty provenance".into());
    }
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
    let subject_digest_match = is_valid_sha256_hex(&env.subject_sha256)
        && constant_time_eq(computed_subject.as_bytes(), env.subject_sha256.as_bytes());

    let merkle_proof_valid = verify_subject_proof(
        &env.subject_sha256,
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

    if let Err(reason) = validate_attestation_envelope(env) {
        return AttestVerifyReport {
            valid: false,
            subject_digest_match,
            merkle_proof_valid,
            signature_valid: false,
            detail: format!("attestation refused: {reason}"),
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

    let sbom_sha256 = sbom_sha256(&root_package, &components);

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
    // As the audit reads it, so that both come to the same.
    let root_lic = toml_license(content);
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
    let fields = [
        ATTESTATION_CANONICAL_DOMAIN_V2,
        ATTESTATION_SCHEMA_V1.as_bytes(),
        subject_name.as_bytes(),
        subject_sha256.as_bytes(),
        builder_id.as_bytes(),
        merkle_root.as_bytes(),
    ];
    let mut out = Vec::with_capacity(8 * 7 + fields.iter().map(|f| f.len()).sum::<usize>());
    for f in fields {
        out.extend_from_slice(&(f.len() as u64).to_be_bytes());
        out.extend_from_slice(f);
    }
    out.extend_from_slice(&(leaf_count as u64).to_be_bytes());
    out
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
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
    fn an_sbom_has_the_license_that_cargo_reads() {
        let shared = "[workspace.package]\nlicense = 'GPL-3.0-only'\n";
        for (manifest, license) in [
            (
                "[package]\nlicense = \"\"\"\nGPL-3.0-only\"\"\"".into(),
                Some("GPL-3.0-only"),
            ),
            (
                "[package]\nlicense = '''\r\nGPL-3.0-only'''".into(),
                Some("GPL-3.0-only"),
            ),
            ("[package]\nlicense = '''\n\nMIT'''".into(), Some("\nMIT")),
            (
                "[package]\nlicense = \"\"\"\\\n  MIT\"\"\"".into(),
                Some("MIT"),
            ),
            (
                format!("[package]\nlicense.workspace = true\n{shared}"),
                Some("GPL-3.0-only"),
            ),
            (
                format!("{shared}[package]\nlicense = {{ workspace = true }}"),
                Some("GPL-3.0-only"),
            ),
            (
                format!("{shared}[package.license]\nworkspace = true # a"),
                Some("GPL-3.0-only"),
            ),
            (format!("{shared}[package]\nlicense = 'MIT'"), Some("MIT")),
            (format!("{shared}[package]\nname = 'a'"), None),
            ("[package]\nlicense.workspace = true".into(), None),
            (
                "[package]\r\nlicense = \"\"\"MIT\r\nOR ISC\"\"\"\r\n".into(),
                Some("MIT\r\nOR ISC"),
            ),
            (
                "[package]\r\nlicense = '''MIT\r\nOR ISC'''\r\n".into(),
                Some("MIT\r\nOR ISC"),
            ),
            (
                "[package]\nlicense = \"\"\"MIT\\r\\nOR ISC\"\"\"".into(),
                Some("MIT\r\nOR ISC"),
            ),
            (
                "[package]\r\nlicense = \"\"\"MIT \\\r\n  OR ISC\"\"\"\r\n".into(),
                Some("MIT OR ISC"),
            ),
            // That space is a part of the text.
            (
                "[package]\nlicense = \"\"\"M\\\n \u{a0}IT\"\"\"".into(),
                Some("M\u{a0}IT"),
            ),
            // Only as much is kept as is needed, and there can be a million of these.
            (
                format!(
                    "[a{}]\nb = [{}]\n[package]\nlicense = \"MIT\"",
                    ".a".repeat(1_000_000),
                    "1,".repeat(6_000_000)
                ),
                Some("MIT"),
            ),
            // Cargo reads none of these.
            (
                format!("{shared}[package]\nlicense.workspace = \"true\""),
                None,
            ),
            (
                format!("{shared}[package]\nlicense.workspace = false"),
                None,
            ),
            ("[package]\nlicense = true".into(), None),
            ("[package]\nlicense = 3".into(), None),
            ("[package]\nlicense = MIT".into(), None),
            ("[package]\nlicense = ['MIT', 'GPL-3.0-only']".into(), None),
            ("[package]\nlicense = { text = 'MIT' }".into(), None),
        ] {
            let manifest: String = manifest;
            let shown = &manifest[..manifest.len().min(200)];
            assert_eq!(toml_license(&manifest).as_deref(), license, "{shown}");
            let sbom = crate::attest::generate_sbom(&crate::attest::SbomRequest {
                filename: "Cargo.toml".into(),
                content: manifest,
            });
            assert_eq!(sbom.unwrap().root_license.as_deref(), license);
        }
    }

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

    #[test]
    fn v2_framing_rejects_control_chars_schema_legacy_v1_and_forgery() {
        let k = b"sec1a-signing-key";
        let mk = |sub: &str, bld: &str| AttestSignRequest {
            subject_name: sub.into(),
            subject_payload: "bytes".into(),
            builder_id: bld.into(),
            materials: vec!["git:1".into()],
            archive_to_plethos: false,
        };
        let chk = |envelope| {
            let r = AttestVerifyRequest {
                subject_payload: "bytes".into(),
                envelope,
            };
            verify_attestation(&r, k)
        };
        let s = sign_attestation(&mk("lupum.tar.gz", &default_builder_id()), k).unwrap();
        assert!(chk(s.clone()).valid);

        let fs = [
            s.schema.as_str(),
            &s.subject_name,
            &s.subject_sha256,
            &s.builder_id,
            &s.materials_merkle_root,
        ];
        let mut v2 = Vec::new();
        for p in [ATTESTATION_CANONICAL_DOMAIN_V2]
            .into_iter()
            .chain(fs.map(str::as_bytes))
        {
            v2.extend_from_slice(&(p.len() as u64).to_be_bytes());
            v2.extend_from_slice(p);
        }
        v2.extend_from_slice(&(s.leaf_count as u64).to_be_bytes());
        assert_eq!(s.signature_hmac_sha256, hex_encode(&hmac_sha256(k, &v2)));
        let v1 = format!("{}\n{}", fs.join("\n"), s.leaf_count);
        let mut leg = s.clone();
        leg.signature_hmac_sha256 = hex_encode(&hmac_sha256(k, v1.as_bytes()));
        assert!(!chk(leg).valid);

        for bad in ["a\nb", "a\rb", "a\0b", "a\u{007f}b", "ok\n", "\nok"] {
            assert!(sign_attestation(&mk(bad, "b"), k).is_err());
            assert!(sign_attestation(&mk("a", bad), k).is_err());
        }
        assert!(sign_attestation(&mk("a", "   "), k).is_err());
        assert!(sign_attestation(&mk("a", &"b".repeat(257)), k).is_err());

        let mut envs = vec![s.clone(); 6];
        envs[0].schema = "lupum.slsa.provenance@2".into();
        envs[1].subject_name = format!(" {} ", s.subject_name);
        envs[2].builder_id = format!("{}\nforged", s.builder_id);
        envs[3].builder_id = "x".repeat(257);
        envs[4].builder_id.clear();
        envs[5].leaf_count = 0;
        assert!(envs.into_iter().all(|e| {
            let r = chk(e);
            !r.valid && !r.signature_valid
        }));

        let ea = sign_attestation(&mk("ab", "cd"), k).unwrap();
        let mut eb = sign_attestation(&mk("a", "bcd"), k).unwrap();
        assert_ne!(ea.signature_hmac_sha256, eb.signature_hmac_sha256);
        eb.signature_hmac_sha256 = ea.signature_hmac_sha256;
        assert!(!chk(eb).valid);
    }
}
