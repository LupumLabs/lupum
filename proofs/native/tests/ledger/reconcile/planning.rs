//! Integration obligations derived from the validated saved-candidate account.
//!
//! Bookkeeping validation, replay provenance and evidence execution are distinct.

use super::{Value, all_reviews, claim_map, explanation, fingerprint, metadata};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub(super) enum Refusal {
    #[error("reconciliation plan account refused: {0}")]
    Account(String),
    #[error("reconciliation plan checkpoint refused: {0}")]
    Checkpoint(String),
    #[error("reconciliation plan lacks valid {0}")]
    Malformed(&'static str),
    #[error("reconciliation plan provenance does not match the saved candidate: {0}")]
    Provenance(String),
    #[error("reconciliation plan input selection does not match the resolved report commits")]
    Selection,
}

fn array<'a>(value: &'a Value, field: &'static str) -> Result<&'a [Value], Refusal> {
    value[field]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(Refusal::Malformed(field))
}

fn text<'a>(value: &'a Value, field: &'static str) -> Result<&'a str, Refusal> {
    value[field].as_str().ok_or(Refusal::Malformed(field))
}

fn number(value: &Value, field: &'static str) -> Result<u64, Refusal> {
    value[field].as_u64().ok_or(Refusal::Malformed(field))
}

pub(super) fn compile(
    target: &Value,
    candidate: &Value,
    report: &Value,
    target_pin: &str,
    candidate_pin: &str,
) -> Result<Value, Refusal> {
    let account = explanation::account(target, candidate, report).map_err(Refusal::Account)?;
    if super::checkpoint(target, candidate, target_pin).map_err(Refusal::Checkpoint)?
        != candidate_pin
    {
        return Err(Refusal::Checkpoint(
            "saved candidate pin differs from the retained checkpoint and its derived proof"
                .to_owned(),
        ));
    }
    let (checkpoint_size, checkpoint_root, _) = super::super::parse_checkpoint(target_pin)
        .ok_or_else(|| Refusal::Checkpoint("invalid saved target pin".to_owned()))?;
    if let Some(selection) = report.get("input_selection")
        && (selection["schema"] != 1
            || !matches!(
                selection["base_selection"].as_str(),
                Some("explicit" | "unique_git_merge_base")
            )
            || selection["resolved_commits"]["base"] != report["base_commit"]
            || selection["resolved_commits"]["source"] != report["source_commit"]
            || selection["resolved_commits"]["target"] != report["target_commit"])
    {
        return Err(Refusal::Selection);
    }
    from_account(
        &account,
        target,
        candidate,
        report,
        checkpoint_size,
        &checkpoint_root,
    )
}

// Only the existing account determines anchor/evidence links and obligations.
// Report rows supply replay/renewal provenance, checked against committed rows.
fn from_account(
    account: &Value,
    target: &Value,
    candidate: &Value,
    report: &Value,
    checkpoint_size: usize,
    checkpoint_root: &str,
) -> Result<Value, Refusal> {
    let claims = claim_map(candidate);
    let target_size = number(&target["history_commitment"], "tree_size")?;
    let candidate_size = number(&candidate["history_commitment"], "tree_size")?;
    let candidate_rows = all_reviews(candidate);
    let mut appended = BTreeSet::new();
    let mut retained_replays = Vec::new();
    let mut replays: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
    let mut seen_replays = BTreeSet::new();
    for row in array(report, "replayed_reviews")? {
        let id = text(row, "claim")?;
        let source_seq = number(row, "source_seq")?;
        let target_seq = number(row, "target_seq")?;
        let source_digest = text(row, "source_row_sha256")?;
        let target_digest = text(row, "target_row_sha256")?;
        let Some((actual_id, actual_row)) = candidate_rows.get(&target_seq) else {
            return Err(Refusal::Provenance(format!(
                "unknown replay row {target_seq}"
            )));
        };
        if *actual_id != id
            || fingerprint(actual_row) != target_digest
            || !super::super::is_sha256(source_digest)
            || !seen_replays.insert(target_seq)
        {
            return Err(Refusal::Provenance(format!("replay {id}/{source_seq}")));
        }
        if target_seq < target_size {
            retained_replays.push(row);
        } else {
            appended.insert(target_seq);
            replays.entry(id).or_default().push(row);
        }
    }
    let mut renewals: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
    for row in array(report, "renewals")? {
        let id = text(row, "claim")?;
        let seq = number(row, "review_seq")?;
        let Some(claim) = claims.get(id) else {
            return Err(Refusal::Provenance(format!("unknown renewal claim {id}")));
        };
        let Some((actual_id, actual_row)) = candidate_rows.get(&seq) else {
            return Err(Refusal::Provenance(format!("unknown renewal row {seq}")));
        };
        if *actual_id != id
            || seq < target_size
            || actual_row["decision"] != "renewed"
            || row["required_evidence"] != claim["evidence_policy"]["required"]
            || !appended.insert(seq)
        {
            return Err(Refusal::Provenance(format!("renewal {id}/{seq}")));
        }
        renewals.entry(id).or_default().push(row);
    }
    if appended.len() as u64 != candidate_size - target_size
        || !appended.iter().copied().eq(target_size..candidate_size)
    {
        return Err(Refusal::Provenance(
            "appended review provenance is incomplete".to_owned(),
        ));
    }
    let mut merged_metadata = BTreeSet::new();
    for row in array(report, "changed_metadata")? {
        let id = text(row, "claim")?;
        if !claims.contains_key(id) || !merged_metadata.insert(id) {
            return Err(Refusal::Provenance(format!("metadata claim {id}")));
        }
    }
    let target_claims = claim_map(target);
    let mut affected = Vec::new();
    let mut obligations = Vec::new();
    for claim in array(account, "claims")? {
        let id = text(claim, "id")?;
        let anchor_changes = array(claim, "anchor_changes")?;
        let mut reasons = Vec::new();
        if merged_metadata.contains(id) {
            reasons.push("merged_metadata_changed");
        }
        // Final metadata comparison also covers live-only anchor renewal.
        if target_claims.get(id).map(|claim| metadata(claim)) != Some(metadata(claims[id])) {
            reasons.push("target_metadata_changed");
        }
        if !anchor_changes.is_empty() {
            reasons.push("anchors_changed");
        }
        if replays.contains_key(id) {
            reasons.push("source_reviews_replayed");
        }
        if renewals.contains_key(id) {
            reasons.push("anchor_renewal_appended");
        }
        let is_affected = !reasons.is_empty();
        if is_affected {
            affected.push(serde_json::json!({
                "claim": id, "reasons": reasons,
                "anchor_changes": anchor_changes,
                "replayed_reviews": replays.get(id).cloned().unwrap_or_default(),
                "anchor_renewals": renewals.get(id).cloned().unwrap_or_default(),
            }));
        }
        for evidence in array(claim, "evidence")? {
            // Required obligations from both snapshots remain visible even
            // when direct links do not identify a changed dependency.
            let required = &evidence["required"];
            let basis = if required["saved_candidate"] == true {
                "required_by_candidate_policy"
            } else if required["target"] == true {
                "required_by_target_policy"
            } else {
                "changed_recorded_evidence_or_direct_support"
            };
            obligations.push(serde_json::json!({
                "claim": id, "evidence": text(evidence, "id")?,
                "basis": basis, "claim_affected": is_affected,
                "status": "pending_review",
                "fresh_verification": "unverified",
                "fresh_verification_scope": "combined candidate inputs",
                "evidence_execution": "not_performed_by_this_command",
                "required_in": {"target": required["target"], "candidate": required["saved_candidate"]},
                "direct_changed_anchor_links": evidence["direct_changed_anchor_links"],
                "recorded_human_assertions": evidence["recorded_assertions"],
                "latest_review_id_references": evidence["latest_review_id_reference"],
            }));
        }
    }
    Ok(serde_json::json!({
        "schema": 1,
        "basis": "validated saved target/candidate account",
        "candidate_ledger_sha256": fingerprint(candidate),
        "resolved_commits": {
            "base": report["base_commit"], "source": report["source_commit"], "target": report["target_commit"],
        },
        "checked_bookkeeping": {
            "ledger_structure_and_references": true,
            "target_review_history_retained": true,
            "checkpoint_consistency": true,
        },
        "accepted_checkpoint": {"tree_size": checkpoint_size, "root_hash": checkpoint_root, "preserved": true},
        "retained_replay_mappings": retained_replays,
        "affected_claims": affected,
        "evidence_obligations": obligations,
        "fresh_verification": "unverified",
        "fresh_verification_scope": "combined candidate inputs",
        "evidence_execution": "not_performed_by_this_command",
        "review_required": true,
        "limits": account["account"]["limits"],
    }))
}

pub(super) fn augment(
    files: &mut [(&'static str, String)],
    selection: &super::intent::Selection,
) -> Result<Value, Refusal> {
    let member = |name| {
        files
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, raw)| raw.as_str())
            .ok_or(Refusal::Malformed(name))
    };
    let parse = |name| {
        super::super::admission::parse(member(name)?.as_bytes())
            .map_err(|error| Refusal::Account(format!("{name}: {error}")))
    };
    let target = parse("target-claims.json")?;
    let candidate = parse("claims.json")?;
    let mut report = parse("report.json")?;
    report["input_selection"] = selection.provenance();
    let plan = compile(
        &target,
        &candidate,
        &report,
        member("target-history.pin")?,
        member("history.pin")?,
    )?;
    report["reconciliation_plan"] = plan.clone();
    let (_, raw) = files
        .iter_mut()
        .find(|(name, _)| *name == "report.json")
        .ok_or(Refusal::Malformed("report.json"))?;
    *raw = serde_json::to_string_pretty(&report).expect("JSON value serializes") + "\n";
    Ok(plan)
}

pub(super) fn summary(plan: &Value) -> String {
    let affected = plan["affected_claims"].as_array().expect("compiled claims");
    let obligations = plan["evidence_obligations"]
        .as_array()
        .expect("compiled obligations");
    let mut output = format!(
        "Integration plan: base {}, source {}, target {}.\nAccepted checkpoint retained: {} rows, root {}.\n",
        plan["resolved_commits"]["base"]
            .as_str()
            .expect("resolved base"),
        plan["resolved_commits"]["source"]
            .as_str()
            .expect("resolved source"),
        plan["resolved_commits"]["target"]
            .as_str()
            .expect("resolved target"),
        plan["accepted_checkpoint"]["tree_size"],
        plan["accepted_checkpoint"]["root_hash"]
            .as_str()
            .expect("checkpoint root"),
    );
    for claim in affected {
        let id = claim["claim"].as_str().expect("compiled claim id");
        let pending = obligations.iter().filter(|row| row["claim"] == id).count();
        output.push_str(&format!(
            "  {id}: {} replayed reviews, {} anchor changes, {} renewal rows; {pending} evidence obligations pending.\n",
            claim["replayed_reviews"].as_array().expect("compiled replays").len(),
            claim["anchor_changes"].as_array().expect("compiled anchors").len(),
            claim["anchor_renewals"].as_array().expect("compiled renewals").len(),
        ));
    }
    output.push_str(&format!(
        "{} affected claims; {} evidence obligations pending across all claims.\nThis command performed no evidence checks; fresh verification for the combined candidate is unverified. Recorded evidence assertions remain those of the saved snapshots.\nMachine-readable plan: report.json reconciliation_plan; input provenance: input_selection.\n",
        affected.len(), obligations.len(),
    ));
    output
}

#[cfg(test)]
#[path = "tests/planning.rs"]
mod tests;
