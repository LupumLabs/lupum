//! A deterministic account of saved assertions and direct links, with no external effects.

use super::{Result, ValidatedLedger, Value, claim_map, fingerprint, leaves};
use std::collections::{BTreeMap, BTreeSet};

fn rows<'a>(claim: Option<&'a Value>, field: &str) -> BTreeMap<&'a str, &'a Value> {
    claim.map_or_else(BTreeMap::new, |claim| {
        claim[field]
            .as_array()
            .expect("validated rows")
            .iter()
            .map(|row| (row["id"].as_str().expect("validated id"), row))
            .collect()
    })
}

fn names(value: &Value) -> BTreeSet<&str> {
    value
        .as_array()
        .expect("validated reference array")
        .iter()
        .map(|value| value.as_str().expect("validated reference"))
        .collect()
}

fn required(claim: Option<&Value>) -> BTreeSet<&str> {
    claim.map_or_else(BTreeSet::new, |claim| {
        names(&claim["evidence_policy"]["required"])
    })
}

fn review_references(claim: Option<&Value>) -> BTreeMap<&str, &Value> {
    let mut latest = BTreeMap::new();
    if let Some(claim) = claim {
        // Validated claim order is review_seq order; replacing retains the last actual reference.
        for review in claim["review_history"]
            .as_array()
            .expect("validated history")
        {
            for id in review["evidence_reviewed"]
                .as_array()
                .expect("validated review references")
            {
                latest.insert(id.as_str().expect("validated evidence id"), review);
            }
        }
    }
    latest
}

fn review_summary(review: Option<&Value>, include_evidence: bool) -> Value {
    let Some(review) = review else {
        return Value::Null;
    };
    let mut summary = serde_json::json!({
        "review_seq": review["review_seq"], "date": review["date"],
        "decision": review["decision"], "touchpoint_set_sha256": review["touchpoint_set_sha256"],
    });
    if include_evidence {
        summary["evidence_reviewed"] = serde_json::json!(names(&review["evidence_reviewed"]));
        summary["rationale"] = review["rationale"].clone();
    }
    summary
}

fn latest_claim_review(claim: Option<&Value>) -> Value {
    review_summary(
        claim.and_then(|claim| {
            claim["review_history"]
                .as_array()
                .expect("validated history")
                .last()
        }),
        true,
    )
}

fn statement_context(claim: Option<&Value>) -> Value {
    let Some(claim) = claim else {
        return Value::Null;
    };
    serde_json::json!({
        "clauses": rows(Some(&claim["contract"]), "clauses").into_values().collect::<Vec<_>>(),
        "assumptions": rows(Some(claim), "assumptions").into_values().collect::<Vec<_>>(),
    })
}

fn changed_definitions<'a>(
    before: &BTreeMap<&'a str, &Value>,
    after: &BTreeMap<&'a str, &Value>,
) -> BTreeSet<&'a str> {
    before
        .keys()
        .chain(after.keys())
        .copied()
        .filter(|id| before.get(id) != after.get(id))
        .collect()
}

fn references_changes(entry: Option<&Value>, field: &str, changed: &BTreeSet<&str>) -> bool {
    entry.is_some_and(|entry| names(&entry[field]).iter().any(|id| changed.contains(id)))
}

fn assertion(entry: Option<&Value>) -> Value {
    let Some(entry) = entry else {
        return Value::Null;
    };
    serde_json::json!({
        "type": entry["type"], "recorded_result": entry["result"],
        "recorded_human_health": entry["corroboration_status"],
        "direct_touchpoints": names(&entry["touchpoints"]),
        "supports_clauses": names(&entry["supports_clauses"]),
        "supports_assumptions": names(&entry["supports_assumptions"]),
        "recorded_independence": entry["independence"],
    })
}

fn direct_evidence<'a>(evidence: &BTreeMap<&'a str, &Value>, anchor: &str) -> Vec<&'a str> {
    evidence
        .iter()
        .filter_map(|(id, entry)| names(&entry["touchpoints"]).contains(anchor).then_some(*id))
        .collect()
}

fn changed_links<'a>(entry: Option<&'a Value>, changed_ids: &BTreeSet<&str>) -> BTreeSet<&'a str> {
    entry.map_or_else(BTreeSet::new, |entry| {
        names(&entry["touchpoints"])
            .into_iter()
            .filter(|id| changed_ids.contains(id))
            .collect()
    })
}

fn refreshes<'a>(
    report: &'a Value,
    candidate: &Value,
) -> Result<BTreeMap<(&'a str, &'a str), &'a Value>> {
    let claims = claim_map(candidate);
    let entries = report["changed_anchors"]
        .as_array()
        .ok_or("report lacks changed_anchors array")?;
    let mut refreshes = BTreeMap::new();
    for entry in entries {
        let id = entry["claim"]
            .as_str()
            .ok_or("anchor refresh lacks claim id")?;
        let anchor = entry["touchpoint"]
            .as_str()
            .ok_or("anchor refresh lacks touchpoint id")?;
        let claim = claims
            .get(id)
            .ok_or_else(|| format!("anchor refresh names unknown claim {id}"))?;
        let anchors = rows(Some(claim), "touchpoints");
        let current = anchors
            .get(anchor)
            .ok_or_else(|| format!("anchor refresh names unknown touchpoint {id}/{anchor}"))?;
        if entry["file"] != current["file"] || entry["actual"] != current["sha256"] {
            return Err(format!(
                "anchor refresh does not match saved candidate {id}/{anchor}"
            ));
        }
        if !entry["recorded"]
            .as_str()
            .is_some_and(super::super::is_sha256)
            || entry["recorded"] == entry["actual"]
        {
            return Err(format!(
                "anchor refresh has invalid recorded digest {id}/{anchor}"
            ));
        }
        if refreshes.insert((id, anchor), entry).is_some() {
            return Err(format!("duplicate anchor refresh {id}/{anchor}"));
        }
    }
    Ok(refreshes)
}

pub(super) fn account(target: &Value, candidate: &Value, report: &Value) -> Result<Value> {
    ValidatedLedger::new(target).map_err(|error| format!("target snapshot: {error}"))?;
    ValidatedLedger::new(candidate).map_err(|error| format!("saved candidate: {error}"))?;
    if report["schema"] != 1
        || report["target_ledger_sha256"] != fingerprint(target)
        || report["candidate_history_commitment"] != candidate["history_commitment"]
        || report["review_required"] != true
    {
        return Err("report does not match saved target/candidate snapshots".to_owned());
    }
    let draft = report["placeholder_rationale"]
        .as_bool()
        .ok_or("report lacks placeholder_rationale flag")?;
    if !super::super::chain_findings(target, candidate).is_empty()
        || !leaves(candidate)?.starts_with(&leaves(target)?)
    {
        return Err("saved candidate does not retain target review history".to_owned());
    }
    let refreshes = refreshes(report, candidate)?;
    let (target_claims, candidate_claims) = (claim_map(target), claim_map(candidate));
    let mut claims = Vec::new();
    for (id, candidate_claim) in &candidate_claims {
        let target_claim = target_claims.get(id).copied();
        let (before_anchors, after_anchors) = (
            rows(target_claim, "touchpoints"),
            rows(Some(candidate_claim), "touchpoints"),
        );
        let (before_evidence, after_evidence) = (
            rows(target_claim, "evidence"),
            rows(Some(candidate_claim), "evidence"),
        );
        let before_reviews = review_references(target_claim);
        let after_reviews = review_references(Some(candidate_claim));
        let changed_clauses = changed_definitions(
            &rows(target_claim.map(|claim| &claim["contract"]), "clauses"),
            &rows(Some(&candidate_claim["contract"]), "clauses"),
        );
        let changed_assumptions = changed_definitions(
            &rows(target_claim, "assumptions"),
            &rows(Some(candidate_claim), "assumptions"),
        );
        let anchor_ids: BTreeSet<_> = before_anchors
            .keys()
            .chain(after_anchors.keys())
            .copied()
            .collect();
        let mut changes = Vec::new();
        let mut changed_ids = BTreeSet::new();
        for anchor in anchor_ids {
            let before = before_anchors.get(anchor).copied();
            let after = after_anchors.get(anchor).copied();
            let refresh = refreshes.get(&(*id, anchor));
            if before != after || refresh.is_some() {
                changed_ids.insert(anchor);
                changes.push(serde_json::json!({
                    "id": anchor, "target": before, "saved_candidate": after,
                    "recorded_refresh": refresh.map(|entry| serde_json::json!({
                        "file": entry["file"], "recorded": entry["recorded"], "actual": entry["actual"],
                    })),
                    "direct_evidence": {
                        "target": direct_evidence(&before_evidence, anchor),
                        "saved_candidate": direct_evidence(&after_evidence, anchor),
                    },
                }));
            }
        }
        let (before_required, after_required) =
            (required(target_claim), required(Some(candidate_claim)));
        let evidence_ids: BTreeSet<_> = before_evidence
            .keys()
            .chain(after_evidence.keys())
            .copied()
            .collect();
        let mut evidence = Vec::new();
        for evidence_id in evidence_ids {
            let before = before_evidence.get(evidence_id).copied();
            let after = after_evidence.get(evidence_id).copied();
            let before_assertion = assertion(before);
            let after_assertion = assertion(after);
            let (before_links, after_links) = (
                changed_links(before, &changed_ids),
                changed_links(after, &changed_ids),
            );
            let changed = before_assertion != after_assertion
                || [before, after].into_iter().any(|entry| {
                    references_changes(entry, "supports_clauses", &changed_clauses)
                        || references_changes(entry, "supports_assumptions", &changed_assumptions)
                });
            if before_required.contains(evidence_id)
                || after_required.contains(evidence_id)
                || changed
                || !before_links.is_empty()
                || !after_links.is_empty()
            {
                evidence.push(serde_json::json!({
                    "id": evidence_id,
                    "required": {"target": before_required.contains(evidence_id), "saved_candidate": after_required.contains(evidence_id)},
                    "recorded_assertion_or_supported_statement_changed": changed,
                    "direct_changed_anchor_links": {"target": before_links, "saved_candidate": after_links},
                    "recorded_assertions": {"target": before_assertion, "saved_candidate": after_assertion},
                    "latest_review_id_reference": {
                        "target": review_summary(before_reviews.get(evidence_id).copied(), false),
                        "saved_candidate": review_summary(after_reviews.get(evidence_id).copied(), false),
                    },
                }));
            }
        }
        claims.push(serde_json::json!({
            "id": id,
            "recorded_human_health": {
                "target": target_claim.map(|claim| &claim["status"]["corroboration_status"]),
                "saved_candidate": candidate_claim["status"]["corroboration_status"],
            },
            "latest_claim_review": {"target": latest_claim_review(target_claim), "saved_candidate": latest_claim_review(Some(candidate_claim))},
            "required_obligations": {"target": before_required, "saved_candidate": after_required},
            // Each statement occurs once per snapshot, regardless of evidence fan-out.
            "statement_context": {"target": statement_context(target_claim), "saved_candidate": statement_context(Some(candidate_claim))},
            "anchor_changes": changes, "evidence": evidence,
        }));
    }
    Ok(serde_json::json!({
        "account": {
            "comparison": "saved candidate comparison",
            "snapshots": {"target": "target-claims.json", "saved_candidate": "claims.json"},
            "draft_rationale": draft,
            "limits": [
                "Results and evidence health are recorded human assertions, not machine run results.",
                "Links are direct recorded references; dependency completeness and independence are not established.",
                "Review references name evidence IDs; history commits touchpoint sets, not evidence metadata or run results.",
                "All required obligations remain visible and subject to review; this account grants no permission to skip checks.",
                "Other metadata changes remain in report.json. Saved anchors are not checked against live files here.",
            ],
            "effects": {
                "this_command": "reads saved bundle only; no ledger/session/Git writes, installation, staging, or evidence checks",
                "prior_adoption": "unknown", "prior_staging": "unknown", "evidence_check_execution": "not established",
            },
        },
        "claims": claims,
    }))
}
