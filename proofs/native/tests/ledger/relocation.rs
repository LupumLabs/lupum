//! Explicit reviewed anchor changes, separate from hash-only renewal.
//!
//! A request changes an existing anchor or enrolls an explicit dependency in
//! one existing evidence record.
//! The ordinary renewal validator checks the original reviewed set first, then
//! applies the same safe-path, needle and live-hash rules to the destination.
//! Explicit operator review supplies the semantic justification; needle
//! presence establishes anchoring only.

use std::collections::BTreeSet;
use std::io::Read as _;
use std::path::Path;

use super::{Value, is_safe_path, text};

#[derive(Clone, Debug)]
pub(super) struct Request {
    claim: String,
    touchpoint: String,
    change: Change,
}

#[derive(Clone, Debug)]
enum Change {
    Relocation {
        from: String,
        to: String,
    },
    Reanchor {
        file: String,
        from_needle: String,
        to_needle: String,
    },
    AddDependency {
        evidence: String,
        kind: String,
        file: String,
        needle: String,
    },
}

impl Change {
    fn name(&self) -> &'static str {
        match self {
            Self::Relocation { .. } => "relocation",
            Self::Reanchor { .. } => "reanchor",
            Self::AddDependency { .. } => "dependency",
        }
    }
}

fn validate_requests(requests: &[Request]) -> Result<(), String> {
    let mut targets = BTreeSet::new();
    for request in requests {
        let name = request.change.name();
        if request.claim.is_empty() || request.touchpoint.is_empty() {
            return Err(format!("{name} requires a claim and touchpoint"));
        }
        match &request.change {
            Change::Relocation { from, to } => {
                if !is_safe_path(from) || !is_safe_path(to) {
                    return Err("relocation path escapes the tree".to_string());
                }
                if from == to {
                    return Err(
                        "relocation requires distinct source and destination paths".to_string()
                    );
                }
            }
            Change::Reanchor {
                file,
                from_needle,
                to_needle,
            } => {
                if !is_safe_path(file) {
                    return Err("reanchor path escapes the tree".to_string());
                }
                if from_needle.is_empty() || to_needle.is_empty() {
                    return Err(
                        "reanchor requires nonempty source and destination needles".to_string()
                    );
                }
                if from_needle == to_needle {
                    return Err(
                        "reanchor requires distinct source and destination needles".to_string()
                    );
                }
            }
            Change::AddDependency {
                evidence,
                kind,
                file,
                needle,
            } => {
                // New metadata stays in the ledger's printable-ASCII domain.
                for value in [&request.touchpoint, evidence, kind, file, needle] {
                    if value.is_empty()
                        || value.len() > 4096
                        || !value.bytes().all(|byte| matches!(byte, 0x20..=0x7e))
                    {
                        return Err("dependency fields must be bounded printable ASCII".to_string());
                    }
                }
                if !is_safe_path(file) {
                    return Err("dependency path escapes the tree".to_string());
                }
                if !super::TOUCHPOINT_KINDS.contains(&kind.as_str()) {
                    return Err("dependency kind is outside the schema".to_string());
                }
            }
        }
        if !targets.insert((&request.claim, &request.touchpoint)) {
            return Err(format!("duplicate or ambiguous {name} request"));
        }
    }
    Ok(())
}

fn parse_requests(value: &Value) -> Result<Vec<Request>, String> {
    let rows = value
        .as_array()
        .filter(|rows| !rows.is_empty())
        .ok_or_else(|| "relocations must be a nonempty array".to_string())?;
    let mut requests = Vec::new();
    for row in rows {
        let fields = row
            .as_object()
            .ok_or_else(|| "relocation must be an object".to_string())?;
        let dependency = fields
            .keys()
            .any(|key| ["evidence", "kind", "needle"].contains(&key.as_str()));
        let reanchor = fields
            .keys()
            .any(|key| ["file", "from_needle", "to_needle"].contains(&key.as_str()));
        let (name, expected): (&str, &[&str]) = if dependency {
            (
                "dependency",
                &["claim", "touchpoint", "evidence", "kind", "file", "needle"],
            )
        } else if reanchor {
            (
                "reanchor",
                &["claim", "touchpoint", "file", "from_needle", "to_needle"],
            )
        } else {
            ("relocation", &["claim", "touchpoint", "from", "to"])
        };
        if fields.len() != expected.len()
            || fields.keys().any(|key| !expected.contains(&key.as_str()))
        {
            return Err(format!("{name} has unknown or missing fields"));
        }
        let field = |key| text(row, key).ok_or_else(|| format!("{name} lacks nonempty {key}"));
        let claim = field("claim")?;
        let touchpoint = field("touchpoint")?;
        let change = if dependency {
            Change::AddDependency {
                evidence: field("evidence")?,
                kind: field("kind")?,
                file: field("file")?,
                needle: field("needle")?,
            }
        } else if reanchor {
            Change::Reanchor {
                file: field("file")?,
                from_needle: field("from_needle")?,
                to_needle: field("to_needle")?,
            }
        } else {
            Change::Relocation {
                from: field("from")?,
                to: field("to")?,
            }
        };
        requests.push(Request {
            claim,
            touchpoint,
            change,
        });
    }
    validate_requests(&requests)?;
    Ok(requests)
}

fn match_claims(ledger: &Value, requests: &[Request]) -> Result<(), String> {
    validate_requests(requests)?;
    for request in requests {
        let matches = super::claims(ledger)
            .into_iter()
            .filter(|(id, _)| id == &request.claim)
            .count();
        if matches != 1 {
            return Err(format!(
                "unmatched or ambiguous {} claim {}",
                request.change.name(),
                request.claim
            ));
        }
    }
    Ok(())
}

/// Called only after the original reviewed-set digest agrees. Renewal clones
/// the input; only the requested file or needle changes in the candidate.
pub(super) fn apply(
    claim: &Value,
    touchpoints: &mut [Value],
    requests: &[Request],
) -> Result<BTreeSet<String>, String> {
    validate_requests(requests)?;
    let Some(claim_id) = text(claim, "id") else {
        if requests.is_empty() {
            return Ok(BTreeSet::new());
        }
        return Err("relocation claim lacks id".to_string());
    };
    let mut changed = BTreeSet::new();
    for request in requests.iter().filter(|request| request.claim == claim_id) {
        let matches: Vec<_> = touchpoints
            .iter()
            .enumerate()
            .filter(|(_, point)| text(point, "id").as_deref() == Some(&request.touchpoint))
            .map(|(index, _)| index)
            .collect();
        if matches.len() != 1 {
            return Err(format!(
                "unmatched or ambiguous {} touchpoint {}",
                request.change.name(),
                request.touchpoint
            ));
        }
        let point = &mut touchpoints[matches[0]];
        let (field, replacement) = match &request.change {
            Change::Relocation { from, to } => {
                if text(point, "file").as_deref() != Some(from) {
                    return Err(format!(
                        "relocation source does not match {}",
                        request.touchpoint
                    ));
                }
                ("file", to)
            }
            Change::Reanchor {
                file,
                from_needle,
                to_needle,
            } => {
                if text(point, "file").as_deref() != Some(file) {
                    return Err(format!(
                        "reanchor file does not match {}",
                        request.touchpoint
                    ));
                }
                if text(point, "needle").as_deref() != Some(from_needle) {
                    return Err(format!(
                        "reanchor source needle does not match {}",
                        request.touchpoint
                    ));
                }
                ("needle", to_needle)
            }
            Change::AddDependency { .. } => {
                return Err("dependency addition requires the maintenance candidate".to_string());
            }
        };
        point
            .as_object_mut()
            .ok_or_else(|| format!("{} touchpoint must be an object", request.change.name()))?
            .insert(field.to_string(), Value::String(replacement.clone()));
        changed.insert(request.touchpoint.clone());
    }
    Ok(changed)
}

fn reanchor_record(touchpoint: &str, file: &str, from_needle: &str, to_needle: &str) -> String {
    let payload = serde_json::json!({
        "touchpoint": touchpoint,
        "file": file,
        "from_needle": from_needle,
        "to_needle": to_needle
    });
    format!(
        "reanchor\t{}",
        serde_json::to_string(&payload).expect("reanchor record serializes")
    )
}

#[derive(Debug)]
struct Dependency {
    evidence: String,
    touchpoint: Value,
}

#[derive(Debug)]
struct Candidate {
    claim: Value,
    drifted: Vec<super::TouchpointDrift>,
    dependencies: Vec<Dependency>,
}

/// Ordinary renewal validates the complete original reviewed set before any
/// dependency is appended. All other claim and evidence fields remain cloned.
fn maintenance_candidate(
    repository: &Path,
    claim: &Value,
    requests: &[Request],
) -> Result<Option<Candidate>, String> {
    validate_requests(requests)?;
    let anchors: Vec<_> = requests
        .iter()
        .filter(|request| !matches!(request.change, Change::AddDependency { .. }))
        .cloned()
        .collect();
    let renewed = super::renewal_with_relocations(repository, claim, &anchors)?;
    let claim_id = text(claim, "id").ok_or("dependency claim lacks id")?;
    let additions: Vec<_> = requests
        .iter()
        .filter(|request| {
            request.claim == claim_id && matches!(request.change, Change::AddDependency { .. })
        })
        .collect();
    if renewed.is_none() && additions.is_empty() {
        return Ok(None);
    }
    let mut candidate = claim.clone();
    let drifted = if let Some(renewed) = renewed {
        candidate["touchpoints"] = Value::Array(renewed.touchpoints);
        renewed.drifted
    } else {
        Vec::new()
    };
    let root = std::fs::canonicalize(repository).map_err(|error| error.to_string())?;
    let mut dependencies = Vec::new();
    for request in additions {
        let Change::AddDependency {
            evidence,
            kind,
            file,
            needle,
        } = &request.change
        else {
            unreachable!("filtered dependency requests");
        };
        if candidate["touchpoints"]
            .as_array()
            .expect("renewal validated touchpoints")
            .iter()
            .any(|point| text(point, "id").as_deref() == Some(&request.touchpoint))
        {
            return Err(format!(
                "dependency touchpoint already exists: {}",
                request.touchpoint
            ));
        }
        let evidence_rows = candidate["evidence"]
            .as_array_mut()
            .ok_or("dependency claim lacks evidence")?;
        let matches: Vec<_> = evidence_rows
            .iter()
            .enumerate()
            .filter(|(_, row)| text(row, "id").as_deref() == Some(evidence))
            .map(|(index, _)| index)
            .collect();
        if matches.len() != 1 {
            return Err(format!(
                "unmatched or ambiguous dependency evidence {evidence}"
            ));
        }
        let references = evidence_rows[matches[0]]["touchpoints"]
            .as_array_mut()
            .ok_or("dependency evidence lacks touchpoint references")?;
        let reference = Value::String(request.touchpoint.clone());
        if references.contains(&reference) {
            return Err(format!(
                "dependency evidence already references {}",
                request.touchpoint
            ));
        }
        let path = std::fs::canonicalize(root.join(file))
            .map_err(|error| format!("dependency {file}: {error}"))?;
        if !path.starts_with(&root) {
            return Err(format!("dependency {file} escapes the tree"));
        }
        // A request selects a source file, never an unbounded stream or device.
        const MAX_BYTES: u64 = 4 * 1024 * 1024;
        if !std::fs::metadata(&path)
            .map_err(|error| format!("dependency {file}: {error}"))?
            .is_file()
        {
            return Err(format!("dependency {file} is not a regular file"));
        }
        let input =
            std::fs::File::open(&path).map_err(|error| format!("dependency {file}: {error}"))?;
        if !input
            .metadata()
            .map_err(|error| error.to_string())?
            .is_file()
        {
            return Err(format!("dependency {file} is not a regular file"));
        }
        let mut bytes = Vec::new();
        input
            .take(MAX_BYTES + 1)
            .read_to_end(&mut bytes)
            .map_err(|error| format!("dependency {file}: {error}"))?;
        if bytes.len() as u64 > MAX_BYTES {
            return Err(format!("dependency {file} exceeds the source byte limit"));
        }
        if !String::from_utf8_lossy(&bytes).contains(needle) {
            return Err(format!("dependency {file} no longer contains `{needle}`"));
        }
        let point = serde_json::json!({
            "id": request.touchpoint,
            "kind": kind,
            "file": file,
            "needle": needle,
            "sha256": super::sha256_hex(&bytes)
        });
        references.push(reference);
        candidate["touchpoints"]
            .as_array_mut()
            .expect("renewal validated touchpoints")
            .push(point.clone());
        dependencies.push(Dependency {
            evidence: evidence.clone(),
            touchpoint: point,
        });
    }
    Ok(Some(Candidate {
        claim: candidate,
        drifted,
        dependencies,
    }))
}

fn dependency_record(dependency: &Dependency) -> String {
    let payload = serde_json::json!({
        "evidence": dependency.evidence,
        "touchpoint": dependency.touchpoint
    });
    format!(
        "dependency\t{}",
        serde_json::to_string(&payload).expect("dependency record serializes")
    )
}

/// Canonical maintenance output only. The explicit request file records the
/// operator's reviewed anchor change; this tool does not endorse its semantics.
#[test]
#[ignore = "explicit anchor and dependency maintenance tool, run on demand"]
fn emit_relocation_renewal_rows() {
    let request_file = std::env::var("MINERVA_LEDGER_RELOCATIONS")
        .expect("set MINERVA_LEDGER_RELOCATIONS to the reviewed request JSON");
    let requests = parse_requests(
        &serde_json::from_slice(&std::fs::read(request_file).expect("read relocation requests"))
            .expect("parse relocation JSON"),
    )
    .expect("valid explicit relocation requests");
    let ledger = super::ledger();
    match_claims(&ledger, &requests).expect("every relocation claim matches exactly once");
    let tree_size = ledger["history_commitment"]["tree_size"]
        .as_u64()
        .expect("nonnegative tree size");
    let mut watch = super::Watch::over("ledger");
    let count = super::history_leaves(&ledger, &mut watch)
        .expect("lawful original history")
        .len();
    assert_eq!(usize::try_from(tree_size).expect("tree size fits"), count);
    let renewals: Vec<_> = super::claims(&ledger)
        .into_iter()
        .filter_map(|(id, claim)| {
            maintenance_candidate(&super::repo(""), claim, &requests)
                .unwrap_or_else(|error| panic!("{id}: {error}"))
                .map(|renewal| (id, claim, renewal))
        })
        .collect();
    let date = super::utc_date(std::time::SystemTime::now()).expect("current UTC date");
    for (offset, (id, claim, renewal)) in renewals.iter().enumerate() {
        println!("claim\t{id}");
        for request in requests.iter().filter(|request| &request.claim == id) {
            match &request.change {
                Change::Relocation { from, to } => {
                    println!("relocation\t{}\t{from}\t{to}", request.touchpoint);
                }
                Change::Reanchor {
                    file,
                    from_needle,
                    to_needle,
                } => {
                    println!(
                        "{}",
                        reanchor_record(&request.touchpoint, file, from_needle, to_needle)
                    );
                }
                Change::AddDependency { .. } => {}
            }
        }
        for dependency in &renewal.dependencies {
            println!("{}", dependency_record(dependency));
        }
        for drift in &renewal.drifted {
            println!(
                "touchpoint\t{}\t{}\t{}\t{}",
                drift.id, drift.file, drift.recorded, drift.actual
            );
        }
        let sequence = tree_size
            .checked_add(u64::try_from(offset).expect("offset fits"))
            .expect("sequence fits");
        let row = super::renewal_row(
            claim,
            sequence,
            &date,
            renewal.claim["touchpoints"]
                .as_array()
                .expect("candidate touchpoints"),
        )
        .expect("canonical renewal row");
        println!(
            "row\t{}",
            serde_json::to_string(&row).expect("row serializes")
        );
    }
    println!(
        "tree_size\t{}",
        tree_size
            .checked_add(u64::try_from(renewals.len()).expect("renewal count fits"))
            .expect("tree size fits")
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static FIXTURE_SEQUENCE: AtomicUsize = AtomicUsize::new(0);

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            let nonce = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("time")
                .as_nanos();
            let sequence = FIXTURE_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let root = std::env::temp_dir().join(format!(
                "minerva-relocation-{}-{nonce}-{sequence}",
                std::process::id()
            ));
            std::fs::create_dir(&root).expect("create fixture");
            std::fs::write(root.join("old.lean"), b"anchor moved away").expect("old file");
            std::fs::write(root.join("new.lean"), b"def operation = old semantics")
                .expect("new file");
            Self(root)
        }

        fn claim(&self) -> Value {
            let points = serde_json::json!([{"id":"operation","kind":"lean-external-model","file":"old.lean","needle":"def operation","sha256":super::super::sha256_hex(b"def operation = old semantics")}]);
            serde_json::json!({"id":"CLAIM","touchpoints":points,"evidence_policy":{"required":["proof"]},"review_history":[{"date":"2026-01-01","touchpoint_set_sha256":super::super::touchpoint_set_digest(points.as_array().expect("points"))}]})
        }

        fn request(&self) -> Request {
            Request {
                claim: "CLAIM".to_string(),
                touchpoint: "operation".to_string(),
                change: Change::Relocation {
                    from: "old.lean".to_string(),
                    to: "new.lean".to_string(),
                },
            }
        }

        fn reanchor_claim(&self) -> Value {
            let bytes = b"import Dependency.Types\nstructure Carrier where\n  value : Nat";
            std::fs::write(self.0.join("old.lean"), bytes).expect("reanchor file");
            let mut claim = self.claim();
            claim["touchpoints"][0]["kind"] = Value::from("generated-definition");
            claim["touchpoints"][0]["needle"] = Value::from("import Dependency.Types");
            claim["touchpoints"][0]["sha256"] = Value::from(super::super::sha256_hex(bytes));
            claim["review_history"][0]["touchpoint_set_sha256"] =
                Value::from(super::super::touchpoint_set_digest(
                    claim["touchpoints"].as_array().expect("points"),
                ));
            claim["contract"] = serde_json::json!({"declaration":"original contract"});
            claim["logical_status"] = Value::from("proved-generated-model");
            claim["corroboration_status"] = Value::from("current");
            claim["grades"] = serde_json::json!({"logical":"original grade"});
            claim
        }

        fn reanchor_request(&self) -> Request {
            Request {
                claim: "CLAIM".to_string(),
                touchpoint: "operation".to_string(),
                change: Change::Reanchor {
                    file: "old.lean".to_string(),
                    from_needle: "import Dependency.Types".to_string(),
                    to_needle: "structure Carrier".to_string(),
                },
            }
        }

        fn dependency_claim(&self) -> Value {
            let mut claim = self.reanchor_claim();
            claim["evidence"] = serde_json::json!([
                {"id":"artifact-identity", "touchpoints":["operation"],
                 "result":"supports", "corroboration_status":"current",
                 "scope":{"preserve":"original artifact scope"}},
                {"id":"proof", "touchpoints":["operation"], "result":"supports"}
            ]);
            claim
        }

        fn dependency_request(&self) -> Request {
            Request {
                claim: "CLAIM".to_string(),
                touchpoint: "shared-owner".to_string(),
                change: Change::AddDependency {
                    evidence: "artifact-identity".to_string(),
                    kind: "generated-definition".to_string(),
                    file: "new.lean".to_string(),
                    needle: "def operation".to_string(),
                },
            }
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).expect("remove fixture");
        }
    }

    #[test]
    fn explicit_relocation_preserves_fields_and_uses_canonical_row() {
        let fixture = Fixture::new();
        let claim = fixture.claim();
        assert!(
            super::super::renewal(&fixture.0, &claim)
                .unwrap_err()
                .contains("no longer contains")
        );
        let renewed =
            super::super::renewal_with_relocations(&fixture.0, &claim, &[fixture.request()])
                .expect("valid relocation")
                .expect("path change renews even identical bytes");
        let mut restored = renewed.touchpoints.clone();
        restored[0]["file"] = Value::String("old.lean".to_string());
        assert_eq!(Value::Array(restored), claim["touchpoints"]);
        let row =
            super::super::renewal_row(&claim, 7, "2026-10-14", &renewed.touchpoints).expect("row");
        assert_eq!(row["review_seq"], 7);
        assert_eq!(
            row["touchpoint_set_sha256"],
            super::super::touchpoint_set_digest(&renewed.touchpoints)
        );
        assert_eq!(
            row["evidence_reviewed"],
            claim["evidence_policy"]["required"]
        );
    }

    #[test]
    fn preedited_metadata_is_refused_before_relocation() {
        let fixture = Fixture::new();
        let mut claim = fixture.claim();
        claim["touchpoints"][0]["file"] = Value::String("new.lean".to_string());
        let error =
            super::super::renewal_with_relocations(&fixture.0, &claim, &[fixture.request()])
                .unwrap_err();
        assert!(error.contains("touchpoint set changed before renewal"));
    }

    #[test]
    fn duplicate_ambiguous_unmatched_and_wrong_source_requests_are_refused() {
        let fixture = Fixture::new();
        let claim = fixture.claim();
        let first = fixture.request();
        let mut duplicate = fixture.request();
        duplicate.change = Change::Relocation {
            from: "old.lean".to_string(),
            to: "other.lean".to_string(),
        };
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[first, duplicate])
                .unwrap_err()
                .contains("duplicate or ambiguous")
        );
        let mut request = fixture.request();
        request.touchpoint = "unknown".to_string();
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[request])
                .unwrap_err()
                .contains("unmatched or ambiguous")
        );
        let mut request = fixture.request();
        request.change = Change::Relocation {
            from: "other.lean".to_string(),
            to: "new.lean".to_string(),
        };
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[request])
                .unwrap_err()
                .contains("source does not match")
        );
        let mut request = fixture.request();
        request.claim = "UNKNOWN".to_string();
        assert!(
            match_claims(&serde_json::json!({"claims":[claim]}), &[request])
                .unwrap_err()
                .contains("unmatched or ambiguous")
        );
    }

    #[test]
    fn unsafe_paths_missing_anchors_and_ambiguous_touchpoints_are_refused() {
        let fixture = Fixture::new();
        let claim = fixture.claim();
        let mut request = fixture.request();
        request.change = Change::Relocation {
            from: "old.lean".to_string(),
            to: "../escape.lean".to_string(),
        };
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[request])
                .unwrap_err()
                .contains("escapes")
        );
        std::fs::write(fixture.0.join("new.lean"), b"no anchor").expect("replace destination");
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[fixture.request()])
                .unwrap_err()
                .contains("no longer contains")
        );
        let mut points = vec![
            claim["touchpoints"][0].clone(),
            claim["touchpoints"][0].clone(),
        ];
        assert!(
            apply(&claim, &mut points, &[fixture.request()])
                .unwrap_err()
                .contains("ambiguous relocation touchpoint")
        );
    }

    #[test]
    fn explicit_same_file_reanchor_preserves_fields_and_uses_canonical_row() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        let original = claim.clone();
        assert!(
            super::super::renewal(&fixture.0, &claim)
                .expect("unchanged hash")
                .is_none()
        );
        let renewed = super::super::renewal_with_relocations(
            &fixture.0,
            &claim,
            &[fixture.reanchor_request()],
        )
        .expect("valid reanchor")
        .expect("needle change renews even identical bytes");
        assert_eq!(renewed.drifted.len(), 1);
        assert_eq!(renewed.drifted[0].id, "operation");
        assert_eq!(renewed.drifted[0].file, "old.lean");
        assert_eq!(renewed.drifted[0].recorded, renewed.drifted[0].actual);
        assert_eq!(renewed.touchpoints[0]["needle"], "structure Carrier");
        let mut restored = renewed.touchpoints.clone();
        restored[0]["needle"] = claim["touchpoints"][0]["needle"].clone();
        assert_eq!(Value::Array(restored), claim["touchpoints"]);
        assert_eq!(claim, original);
        let digest = super::super::touchpoint_set_digest(&renewed.touchpoints);
        assert_ne!(digest, claim["review_history"][0]["touchpoint_set_sha256"]);
        assert_eq!(
            super::super::renewal_row(&claim, 7, "2026-10-14", &renewed.touchpoints).expect("row"),
            serde_json::json!({
                "review_seq":7, "date":"2026-10-14", "decision":"renewed",
                "touchpoint_set_sha256":digest, "evidence_reviewed":["proof"],
                "rationale":"RENEWAL RATIONALE"
            })
        );
    }

    #[test]
    fn reanchor_can_replace_a_removed_live_source_needle() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        let bytes = b"structure Carrier where\n  value : Nat";
        std::fs::write(fixture.0.join("old.lean"), bytes).expect("remove old live anchor");
        assert!(
            super::super::renewal(&fixture.0, &claim)
                .unwrap_err()
                .contains("no longer contains")
        );
        let renewed = super::super::renewal_with_relocations(
            &fixture.0,
            &claim,
            &[fixture.reanchor_request()],
        )
        .expect("recorded source needle matches")
        .expect("new anchor renews");
        assert_eq!(
            renewed.touchpoints[0]["sha256"],
            super::super::sha256_hex(bytes)
        );
        assert_ne!(renewed.drifted[0].recorded, renewed.drifted[0].actual);
    }

    #[test]
    fn preedited_metadata_is_refused_before_reanchor() {
        let fixture = Fixture::new();
        let original = fixture.reanchor_claim();
        for (field, replacement) in [
            ("needle", "structure Carrier"),
            ("file", "new.lean"),
            ("kind", "lean-external-model"),
            ("sha256", "preedited hash"),
        ] {
            let mut claim = original.clone();
            claim["touchpoints"][0][field] = Value::from(replacement);
            let error = super::super::renewal_with_relocations(
                &fixture.0,
                &claim,
                &[fixture.reanchor_request()],
            )
            .unwrap_err();
            assert!(
                error.contains("touchpoint set changed before renewal"),
                "{field}: {error}"
            );
        }
    }

    #[test]
    fn reanchor_refuses_wrong_source_needle_and_mismatched_file() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        for (file, from_needle, refusal) in [
            (
                "old.lean",
                "wrong source needle",
                "source needle does not match",
            ),
            ("new.lean", "import Dependency.Types", "file does not match"),
        ] {
            let mut request = fixture.reanchor_request();
            request.change = Change::Reanchor {
                file: file.to_string(),
                from_needle: from_needle.to_string(),
                to_needle: "structure Carrier".to_string(),
            };
            let error =
                super::super::renewal_with_relocations(&fixture.0, &claim, &[request]).unwrap_err();
            assert!(error.contains(refusal), "{error}");
        }
    }

    #[test]
    fn reanchor_requires_a_live_destination_anchor() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        std::fs::write(fixture.0.join("old.lean"), b"import Dependency.Types")
            .expect("remove destination anchor");
        let error = super::super::renewal_with_relocations(
            &fixture.0,
            &claim,
            &[fixture.reanchor_request()],
        )
        .unwrap_err();
        assert!(
            error.contains("no longer contains `structure Carrier`"),
            "{error}"
        );
    }

    #[test]
    fn mixed_requests_cannot_target_the_same_touchpoint() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        let path = fixture.request();
        let needle = fixture.reanchor_request();
        for requests in [[path.clone(), needle.clone()], [needle, path]] {
            let mut points = claim["touchpoints"].as_array().expect("points").clone();
            let original = points.clone();
            assert!(
                apply(&claim, &mut points, &requests)
                    .unwrap_err()
                    .contains("duplicate or ambiguous")
            );
            assert_eq!(points, original);
        }
        let mixed = serde_json::json!([
            {"claim":"C", "touchpoint":"T", "from":"a", "to":"b"},
            {"claim":"C", "touchpoint":"T", "file":"a", "from_needle":"old", "to_needle":"new"}
        ]);
        assert!(
            parse_requests(&mixed)
                .unwrap_err()
                .contains("duplicate or ambiguous")
        );
    }

    #[test]
    fn reanchor_refuses_unmatched_and_ambiguous_claims_and_touchpoints() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        let mut request = fixture.reanchor_request();
        request.touchpoint = "unknown".to_string();
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[request])
                .unwrap_err()
                .contains("unmatched or ambiguous reanchor touchpoint")
        );
        let mut request = fixture.reanchor_request();
        request.claim = "UNKNOWN".to_string();
        assert!(
            match_claims(&serde_json::json!({"claims":[claim.clone()]}), &[request])
                .unwrap_err()
                .contains("unmatched or ambiguous reanchor claim")
        );
        assert!(
            match_claims(
                &serde_json::json!({"claims":[claim.clone(), claim.clone()]}),
                &[fixture.reanchor_request()]
            )
            .unwrap_err()
            .contains("unmatched or ambiguous reanchor claim")
        );
        let mut points = vec![
            claim["touchpoints"][0].clone(),
            claim["touchpoints"][0].clone(),
        ];
        assert!(
            apply(&claim, &mut points, &[fixture.reanchor_request()])
                .unwrap_err()
                .contains("ambiguous reanchor touchpoint")
        );
    }

    #[cfg(unix)]
    #[test]
    fn reanchor_still_refuses_a_live_path_outside_the_repository() {
        let fixture = Fixture::new();
        let outside = Fixture::new();
        let mut claim = fixture.reanchor_claim();
        outside.reanchor_claim();
        std::os::unix::fs::symlink(outside.0.join("old.lean"), fixture.0.join("linked.lean"))
            .expect("external anchor symlink");
        claim["touchpoints"][0]["file"] = Value::from("linked.lean");
        claim["review_history"][0]["touchpoint_set_sha256"] = Value::from(
            super::super::touchpoint_set_digest(claim["touchpoints"].as_array().expect("points")),
        );
        let mut request = fixture.reanchor_request();
        request.change = Change::Reanchor {
            file: "linked.lean".to_string(),
            from_needle: "import Dependency.Types".to_string(),
            to_needle: "structure Carrier".to_string(),
        };
        assert!(
            super::super::renewal_with_relocations(&fixture.0, &claim, &[request])
                .unwrap_err()
                .contains("escapes the tree")
        );
    }

    #[test]
    fn reanchor_audit_is_one_json_record_with_exact_needle_contents() {
        let from_needle = "old\t\"anchor\"\nrow\t{\"review_seq\":0}\nclaim\tOTHER";
        let to_needle = "new\t\"anchor\"\r\nclaim\tOTHER\nreanchor\t{}\nrow\t{}";
        let record = reanchor_record("generated-types", "model.lean", from_needle, to_needle);
        assert!(!record.contains('\n'));
        assert!(!record.contains('\r'));
        assert_eq!(record.matches('\t').count(), 1);
        let (kind, payload) = record.split_once('\t').expect("record separator");
        assert_eq!(kind, "reanchor");
        assert_eq!(
            serde_json::from_str::<Value>(payload).expect("one JSON object"),
            serde_json::json!({
                "touchpoint":"generated-types", "file":"model.lean",
                "from_needle":from_needle, "to_needle":to_needle
            })
        );
    }

    #[test]
    fn mixed_dependency_enrollment_preserves_original_claim_and_canonical_review() {
        let fixture = Fixture::new();
        let claim = fixture.dependency_claim();
        let original = claim.clone();
        let mut requests = vec![fixture.reanchor_request()];
        for index in 0..4 {
            let mut request = fixture.dependency_request();
            request.touchpoint = format!("shared-owner-{index}");
            let file = format!("owner-{index}.lean");
            std::fs::write(
                fixture.0.join(&file),
                format!("def owner_{index} := {index}\n"),
            )
            .expect("dependency source");
            request.change = Change::AddDependency {
                evidence: "artifact-identity".to_string(),
                kind: if index == 3 {
                    "lean-external-model"
                } else {
                    "generated-definition"
                }
                .to_string(),
                file,
                needle: format!("def owner_{index}"),
            };
            requests.push(request);
        }
        match_claims(&serde_json::json!({"claims":[claim.clone()]}), &requests)
            .expect("exact existing claim");
        let candidate = maintenance_candidate(&fixture.0, &claim, &requests)
            .expect("reviewed mixed request")
            .expect("dependency additions renew");
        assert_eq!(candidate.dependencies.len(), 4);
        assert_eq!(candidate.drifted.len(), 1);
        assert_eq!(candidate.claim["touchpoints"].as_array().unwrap().len(), 5);
        for (index, dependency) in candidate.dependencies.iter().enumerate() {
            assert_eq!(dependency.evidence, "artifact-identity");
            assert_eq!(dependency.touchpoint["id"], format!("shared-owner-{index}"));
            assert_eq!(
                dependency.touchpoint["sha256"],
                super::super::sha256_hex(format!("def owner_{index} := {index}\n").as_bytes())
            );
            assert_eq!(
                candidate.claim["touchpoints"][index + 1],
                dependency.touchpoint
            );
        }
        let mut restored = candidate.claim.clone();
        restored["touchpoints"].as_array_mut().unwrap().truncate(1);
        restored["touchpoints"][0]["needle"] = claim["touchpoints"][0]["needle"].clone();
        restored["evidence"][0]["touchpoints"]
            .as_array_mut()
            .unwrap()
            .truncate(1);
        assert_eq!(
            restored, original,
            "only approved anchors and references change"
        );
        assert_eq!(claim, original, "the input is never mutated");
        let points = candidate.claim["touchpoints"].as_array().unwrap();
        let row = super::super::renewal_row(&candidate.claim, 7, "2026-10-14", points)
            .expect("canonical review");
        assert_eq!(row["review_seq"], 7);
        assert_eq!(
            row["touchpoint_set_sha256"],
            super::super::touchpoint_set_digest(points)
        );
        assert_eq!(
            row["evidence_reviewed"],
            claim["evidence_policy"]["required"]
        );
        assert_eq!(candidate.claim["review_history"], claim["review_history"]);
    }

    #[test]
    fn dependency_only_enrollment_renews_without_fingerprint_drift() {
        let fixture = Fixture::new();
        let claim = fixture.dependency_claim();
        let candidate = maintenance_candidate(&fixture.0, &claim, &[fixture.dependency_request()])
            .unwrap()
            .expect("new dependency requires review");
        assert!(candidate.drifted.is_empty());
        assert_eq!(candidate.dependencies.len(), 1);
        assert_eq!(
            candidate.claim["evidence"][0]["touchpoints"],
            serde_json::json!(["operation", "shared-owner"])
        );
        assert_ne!(
            super::super::touchpoint_set_digest(candidate.claim["touchpoints"].as_array().unwrap()),
            claim["review_history"][0]["touchpoint_set_sha256"]
        );
    }

    #[test]
    fn maintenance_without_dependencies_retains_ordinary_relocation_behavior() {
        let fixture = Fixture::new();
        let claim = fixture.claim();
        let requests = [fixture.request()];
        let ordinary = super::super::renewal_with_relocations(&fixture.0, &claim, &requests)
            .unwrap()
            .unwrap();
        let candidate = maintenance_candidate(&fixture.0, &claim, &requests)
            .unwrap()
            .unwrap();
        assert_eq!(
            candidate.claim["touchpoints"],
            Value::Array(ordinary.touchpoints)
        );
        assert_eq!(candidate.drifted.len(), ordinary.drifted.len());
        assert!(candidate.dependencies.is_empty());
        let mut restored = candidate.claim;
        restored["touchpoints"] = claim["touchpoints"].clone();
        assert_eq!(restored, claim);
    }

    #[test]
    fn original_reviewed_set_is_validated_before_dependency_lookup() {
        let fixture = Fixture::new();
        let original = fixture.dependency_claim();
        std::fs::remove_file(fixture.0.join("new.lean")).unwrap();
        for (field, replacement) in [
            ("needle", "structure Carrier"),
            ("file", "new.lean"),
            ("kind", "lean-external-model"),
            ("sha256", "preedited hash"),
        ] {
            let mut claim = original.clone();
            claim["touchpoints"][0][field] = Value::from(replacement);
            let error = maintenance_candidate(&fixture.0, &claim, &[fixture.dependency_request()])
                .unwrap_err();
            assert!(
                error.contains("touchpoint set changed before renewal"),
                "{field}: {error}"
            );
        }
    }

    #[test]
    fn dependency_refuses_point_collisions_and_missing_or_ambiguous_evidence() {
        let fixture = Fixture::new();
        let original = fixture.dependency_claim();
        let mut request = fixture.dependency_request();
        request.touchpoint = "operation".to_string();
        assert!(
            maintenance_candidate(&fixture.0, &original, &[request])
                .unwrap_err()
                .contains("touchpoint already exists")
        );
        let requests = [fixture.dependency_request(), fixture.dependency_request()];
        assert!(
            maintenance_candidate(&fixture.0, &original, &requests)
                .unwrap_err()
                .contains("duplicate or ambiguous dependency request")
        );
        for (evidence, refusal) in [
            (
                serde_json::json!([]),
                "unmatched or ambiguous dependency evidence",
            ),
            (
                serde_json::json!([original["evidence"][0], original["evidence"][0]]),
                "unmatched or ambiguous dependency evidence",
            ),
            (
                serde_json::json!([{"id":"artifact-identity"}]),
                "lacks touchpoint references",
            ),
            (
                serde_json::json!([{"id":"artifact-identity","touchpoints":["shared-owner"]}]),
                "already references",
            ),
        ] {
            let mut claim = original.clone();
            claim["evidence"] = evidence;
            let before = claim.clone();
            let error = maintenance_candidate(&fixture.0, &claim, &[fixture.dependency_request()])
                .unwrap_err();
            assert!(error.contains(refusal), "{error}");
            assert_eq!(claim, before);
        }
        let mut unknown = fixture.dependency_request();
        unknown.claim = "UNKNOWN".to_string();
        assert!(
            match_claims(
                &serde_json::json!({"claims":[original.clone()]}),
                &[unknown]
            )
            .unwrap_err()
            .contains("unmatched or ambiguous dependency claim")
        );
        assert!(
            match_claims(
                &serde_json::json!({"claims":[original.clone(), original]}),
                &[fixture.dependency_request()]
            )
            .unwrap_err()
            .contains("unmatched or ambiguous dependency claim")
        );
    }

    #[test]
    fn dependency_refuses_unsafe_missing_and_unbounded_sources() {
        let fixture = Fixture::new();
        let claim = fixture.dependency_claim();
        for (file, needle, refusal) in [
            ("../outside.lean", "def operation", "escapes the tree"),
            ("/absolute.lean", "def operation", "escapes the tree"),
            ("missing.lean", "def operation", "dependency missing.lean"),
            ("new.lean", "missing needle", "no longer contains"),
            ("new.lean", "", "bounded printable ASCII"),
            (".", "def operation", "not a regular file"),
        ] {
            let mut request = fixture.dependency_request();
            let Change::AddDependency {
                file: target,
                needle: anchor,
                ..
            } = &mut request.change
            else {
                unreachable!()
            };
            *target = file.to_string();
            *anchor = needle.to_string();
            let error = maintenance_candidate(&fixture.0, &claim, &[request]).unwrap_err();
            assert!(error.contains(refusal), "{error}");
        }
        std::fs::write(fixture.0.join("new.lean"), vec![b'x'; 4 * 1024 * 1024 + 1]).unwrap();
        assert!(
            maintenance_candidate(&fixture.0, &claim, &[fixture.dependency_request()])
                .unwrap_err()
                .contains("exceeds the source byte limit")
        );
    }

    #[cfg(unix)]
    #[test]
    fn dependency_refuses_symlinks_outside_the_repository() {
        let fixture = Fixture::new();
        let outside = Fixture::new();
        let claim = fixture.dependency_claim();
        std::fs::remove_file(fixture.0.join("new.lean")).unwrap();
        std::os::unix::fs::symlink(outside.0.join("new.lean"), fixture.0.join("new.lean")).unwrap();
        assert!(
            maintenance_candidate(&fixture.0, &claim, &[fixture.dependency_request()])
                .unwrap_err()
                .contains("escapes the tree")
        );
    }

    #[test]
    fn dependency_audit_is_one_json_record_with_exact_contents() {
        let dependency = Dependency {
            evidence: "artifact-identity".to_string(),
            touchpoint: serde_json::json!({"id":"owner", "needle":"old\t\"anchor\"\nrow\t{}\r\nclaim\tOTHER"}),
        };
        let record = dependency_record(&dependency);
        assert!(!record.contains('\n') && !record.contains('\r'));
        assert_eq!(record.matches('\t').count(), 1);
        let (kind, payload) = record.split_once('\t').unwrap();
        assert_eq!(kind, "dependency");
        assert_eq!(
            serde_json::from_str::<Value>(payload).unwrap(),
            serde_json::json!({
                "evidence":"artifact-identity", "touchpoint":dependency.touchpoint
            })
        );
    }

    #[test]
    fn request_parser_accepts_all_closed_shapes() {
        let requests = parse_requests(&serde_json::json!([
            {"claim":"C", "touchpoint":"T", "from":"a", "to":"b"},
            {"claim":"C", "touchpoint":"U", "file":"a", "from_needle":"old", "to_needle":"new"},
            {"claim":"C", "touchpoint":"V", "evidence":"artifact-identity", "kind":"generated-definition", "file":"a", "needle":"definition"}
        ]))
        .expect("all explicit request kinds");
        assert_eq!(requests.len(), 3);
        assert!(
            matches!(&requests[0].change, Change::Relocation { from, to } if from == "a" && to == "b")
        );
        assert!(
            matches!(&requests[1].change, Change::Reanchor { file, from_needle, to_needle }
            if file == "a" && from_needle == "old" && to_needle == "new")
        );
        assert!(
            matches!(&requests[2].change, Change::AddDependency { evidence, kind, file, needle }
            if evidence == "artifact-identity" && kind == "generated-definition" && file == "a" && needle == "definition")
        );
    }

    #[test]
    fn request_parser_refuses_unknown_fields_and_empty_requests() {
        for value in [
            Value::Null,
            serde_json::json!({}),
            serde_json::json!([]),
            serde_json::json!([true]),
        ] {
            assert!(parse_requests(&value).is_err(), "{value}");
        }
        for row in [
            serde_json::json!({"claim":"C", "touchpoint":"T", "from":"a", "to":"b"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "file":"a", "from_needle":"old", "to_needle":"new"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "evidence":"artifact-identity", "kind":"generated-definition", "file":"a", "needle":"definition"}),
        ] {
            for name in row.as_object().expect("request object").keys() {
                let mut missing = row.clone();
                missing
                    .as_object_mut()
                    .expect("request object")
                    .remove(name);
                assert!(
                    parse_requests(&Value::Array(vec![missing])).is_err(),
                    "missing {name}"
                );
                for bad in [Value::Null, Value::from(1), Value::from("")] {
                    let mut invalid = row.clone();
                    invalid[name] = bad;
                    assert!(
                        parse_requests(&Value::Array(vec![invalid])).is_err(),
                        "invalid {name}"
                    );
                }
            }
            let mut unknown = row;
            unknown["endorsement"] = Value::from(true);
            assert!(parse_requests(&Value::Array(vec![unknown])).is_err());
        }
        for row in [
            serde_json::json!({"claim":"C", "touchpoint":"T", "from":"a", "to":"a"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "file":"a", "from_needle":"old", "to_needle":"old"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "from":"a", "to":"b", "file":"a", "from_needle":"old", "to_needle":"new"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "from":"a", "to":"b", "file":"a"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "evidence":"artifact-identity", "kind":"generated-definition", "file":"a", "needle":"definition", "sha256":"caller supplied"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "evidence":"artifact-identity", "kind":"unknown-kind", "file":"a", "needle":"definition"}),
            serde_json::json!({"claim":"C", "touchpoint":"T", "evidence":"artifact-identity", "kind":"generated-definition", "file":"a", "needle":"x".repeat(4097)}),
        ] {
            assert!(parse_requests(&Value::Array(vec![row])).is_err());
        }
    }

    #[test]
    fn reanchor_refuses_unsafe_files_and_empty_or_equal_needles() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        for (file, from_needle, to_needle, refusal) in [
            ("../outside.lean", "old", "new", "escapes the tree"),
            ("/absolute.lean", "old", "new", "escapes the tree"),
            ("", "old", "new", "escapes the tree"),
            ("old.lean", "", "new", "nonempty"),
            ("old.lean", "old", "", "nonempty"),
            ("old.lean", "old", "old", "distinct"),
        ] {
            let mut request = fixture.reanchor_request();
            request.change = Change::Reanchor {
                file: file.to_string(),
                from_needle: from_needle.to_string(),
                to_needle: to_needle.to_string(),
            };
            let error =
                super::super::renewal_with_relocations(&fixture.0, &claim, &[request]).unwrap_err();
            assert!(error.contains(refusal), "{error}");
        }
    }

    #[test]
    fn repeated_reanchor_requests_are_refused() {
        let fixture = Fixture::new();
        let claim = fixture.reanchor_claim();
        assert!(
            super::super::renewal_with_relocations(
                &fixture.0,
                &claim,
                &[fixture.reanchor_request(), fixture.reanchor_request()]
            )
            .unwrap_err()
            .contains("duplicate or ambiguous reanchor request")
        );
    }
}
