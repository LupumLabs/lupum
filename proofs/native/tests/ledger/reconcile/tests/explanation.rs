use super::*;
use std::collections::BTreeSet;

fn account(target: &Value, candidate: &Candidate) -> Result<Value> {
    super::super::explanation::account(target, &candidate.ledger, &candidate.report)
}

fn named<'a>(rows: &'a Value, id: &str) -> &'a Value {
    rows.as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == id)
        .unwrap()
}

#[test]
fn drift_traces_direct_support_and_keeps_unrelated_required_evidence_visible() {
    let f = Fixture::new();
    fs::write(f.root.join("anchor-0.txt"), "anchor drifted").unwrap();
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.report["changed_anchors"][0]["unrecognized_run_claim"] = Value::from("checks passed");
    let output = account(&f.base, &candidate).unwrap();
    assert_eq!(
        output["account"]["comparison"],
        "saved candidate comparison"
    );
    let claim = &output["claims"][0];
    let anchor = named(&claim["anchor_changes"], "source");
    assert!(
        anchor["recorded_refresh"]
            .get("unrecognized_run_claim")
            .is_none()
    );
    assert_eq!(
        anchor["direct_evidence"]["saved_candidate"],
        serde_json::json!(["artifact-identity"])
    );
    let evidence = named(&claim["evidence"], "artifact-identity");
    assert_eq!(
        evidence["direct_changed_anchor_links"]["saved_candidate"],
        serde_json::json!(["source"])
    );
    assert_eq!(
        evidence["recorded_assertions"]["saved_candidate"]["supports_assumptions"][0],
        "patches"
    );
    let unrelated = named(&claim["evidence"], "rust-properties");
    assert_eq!(unrelated["required"]["saved_candidate"], true);
    assert_eq!(
        unrelated["direct_changed_anchor_links"]["saved_candidate"],
        serde_json::json!([])
    );
    assert_eq!(
        unrelated["recorded_assertions"]["saved_candidate"]["recorded_result"],
        "supports"
    );
    assert_eq!(
        unrelated["recorded_assertions"]["saved_candidate"]["recorded_human_health"],
        "current"
    );
    assert_eq!(
        output["account"]["effects"]["evidence_check_execution"],
        "not established"
    );
    assert_eq!(output["account"]["effects"]["prior_adoption"], "unknown");
    assert_eq!(output["account"]["effects"]["prior_staging"], "unknown");
    assert_eq!(account(&f.base, &candidate).unwrap(), output);
}

#[test]
fn metadata_edge_additions_and_removals_are_visible_without_anchor_drift() {
    let f = Fixture::new();
    let mut source = f.base.clone();
    let proof = &mut source["claims"][0]["evidence"][0];
    proof["touchpoints"]
        .as_array_mut()
        .unwrap()
        .retain(|id| id != "generated");
    proof["touchpoints"]
        .as_array_mut()
        .unwrap()
        .push(Value::from("source"));
    proof["supports_clauses"]
        .as_array_mut()
        .unwrap()
        .retain(|id| id != "ceiling");
    proof["supports_assumptions"] = serde_json::json!(["translation"]);
    append(&mut source, 0, "2026-09-11");
    let candidate = f.candidate(&f.base, &f.base, &source, None).unwrap();
    let output = account(&f.base, &candidate).unwrap();
    let claim = &output["claims"][0];
    assert_eq!(claim["anchor_changes"], serde_json::json!([]));
    let proof = named(&claim["evidence"], "formal-proof");
    assert_eq!(
        proof["recorded_assertion_or_supported_statement_changed"],
        true
    );
    let (before, after) = (
        &proof["recorded_assertions"]["target"],
        &proof["recorded_assertions"]["saved_candidate"],
    );
    assert!(
        before["direct_touchpoints"]
            .as_array()
            .unwrap()
            .contains(&Value::from("generated"))
    );
    assert!(
        !after["direct_touchpoints"]
            .as_array()
            .unwrap()
            .contains(&Value::from("generated"))
    );
    assert!(
        after["direct_touchpoints"]
            .as_array()
            .unwrap()
            .contains(&Value::from("source"))
    );
    assert!(
        before["supports_clauses"]
            .as_array()
            .unwrap()
            .contains(&Value::from("ceiling"))
    );
    assert!(
        !after["supports_clauses"]
            .as_array()
            .unwrap()
            .contains(&Value::from("ceiling"))
    );
    assert_eq!(after["supports_assumptions"][0], "translation");
    assert_eq!(
        named(
            &claim["statement_context"]["saved_candidate"]["assumptions"],
            "translation"
        )["kind"],
        "translation-adequacy"
    );
}

#[test]
fn statement_changes_remain_visible_when_support_ids_are_unchanged() {
    let f = Fixture::new();
    let mut source = f.base.clone();
    source["claims"][0]["contract"]["clauses"][0]["statement"] =
        Value::from("changed construction statement");
    append(&mut source, 0, "2026-09-11");
    let candidate = f.candidate(&f.base, &f.base, &source, None).unwrap();
    let output = account(&f.base, &candidate).unwrap();
    let claim = &output["claims"][0];
    let proof = named(&claim["evidence"], "formal-proof");
    assert_eq!(
        proof["recorded_assertion_or_supported_statement_changed"],
        true
    );
    assert_eq!(
        proof["recorded_assertions"]["target"]["supports_clauses"],
        proof["recorded_assertions"]["saved_candidate"]["supports_clauses"]
    );
    assert_eq!(
        named(
            &claim["statement_context"]["saved_candidate"]["clauses"],
            "construction"
        )["statement"],
        "changed construction statement"
    );
    assert_ne!(
        claim["statement_context"]["target"],
        claim["statement_context"]["saved_candidate"]
    );
}

#[test]
fn many_evidence_links_do_not_multiply_substantial_statement_text() {
    let f = Fixture::new();
    let mut target = f.base.clone();
    let statement = "x".repeat(256 * 1024);
    let claim = &mut target["claims"][0];
    claim["contract"]["clauses"][0]["statement"] = Value::from(statement.clone());
    let template = claim["evidence"][0].clone();
    for index in 0..256 {
        let id = format!("additional-proof-{index:03}");
        let mut entry = template.clone();
        entry["id"] = Value::from(id.clone());
        entry["supports_clauses"] = serde_json::json!(["construction"]);
        claim["evidence"].as_array_mut().unwrap().push(entry);
        claim["evidence_policy"]["required"]
            .as_array_mut()
            .unwrap()
            .push(Value::from(id));
    }
    let candidate = f.candidate(&target, &target, &target, None).unwrap();
    let output = account(&target, &candidate).unwrap();
    let serialized = encoded(&output);
    let input_bytes = encoded(&target).len()
        + encoded(&candidate.ledger).len()
        + encoded(&candidate.report).len();
    assert!(
        serialized.len() < 4 * input_bytes,
        "explanation must not amplify statement payload per evidence link"
    );
    assert_eq!(
        serialized.matches(&statement).count(),
        2,
        "one statement per before/after context"
    );
    assert_eq!(
        output["claims"][0]["evidence"].as_array().unwrap().len(),
        260
    );
    assert_eq!(
        output["claims"][0]["required_obligations"]["saved_candidate"]
            .as_array()
            .unwrap()
            .len(),
        260
    );
}

#[test]
fn policy_additions_and_removals_keep_both_sets_of_obligations() {
    let f = Fixture::new();
    let mut source = f.base.clone();
    let claim = &mut source["claims"][0];
    let mut added = claim["evidence"][2].clone();
    added["id"] = Value::from("additional-property");
    claim["evidence"].as_array_mut().unwrap().push(added);
    let required = claim["evidence_policy"]["required"].as_array_mut().unwrap();
    required.retain(|id| id != "kani-harnesses");
    required.push(Value::from("additional-property"));
    append(&mut source, 0, "2026-09-11");
    let candidate = f.candidate(&f.base, &f.base, &source, None).unwrap();
    let output = account(&f.base, &candidate).unwrap();
    let claim = &output["claims"][0];
    assert_eq!(
        named(&claim["evidence"], "kani-harnesses")["required"],
        serde_json::json!({"target":true, "saved_candidate":false})
    );
    let added = named(&claim["evidence"], "additional-property");
    assert_eq!(
        added["required"],
        serde_json::json!({"target":false, "saved_candidate":true})
    );
    assert!(added["recorded_assertions"]["target"].is_null());
    let ids: Vec<_> = claim["evidence"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["id"].as_str().unwrap())
        .collect();
    assert!(ids.windows(2).all(|pair| pair[0] < pair[1]));
    assert_eq!(
        claim["required_obligations"]["saved_candidate"][0],
        "additional-property"
    );
}

#[test]
fn latest_id_reference_is_distinct_from_latest_claim_review() {
    let f = Fixture::new();
    fs::write(f.root.join("anchor-0.txt"), "anchor drifted").unwrap();
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.ledger["claims"][0]["review_history"][1]["evidence_reviewed"] =
        serde_json::json!(["formal-proof", "formal-proof"]);
    let claim = &mut candidate.ledger["claims"][0];
    let template = claim["evidence"][0].clone();
    for index in 0..32 {
        let id = format!("additional-proof-{index:03}");
        let mut entry = template.clone();
        entry["id"] = Value::from(id.clone());
        claim["evidence"].as_array_mut().unwrap().push(entry);
        claim["evidence_policy"]["required"]
            .as_array_mut()
            .unwrap()
            .push(Value::from(id));
    }
    for sequence in 2..=65 {
        let mut review = claim["review_history"][1].clone();
        review["review_seq"] = Value::from(sequence);
        review["evidence_reviewed"] = match sequence {
            2 => serde_json::json!(["rust-properties"]),
            3 => serde_json::json!(["additional-proof-000"]),
            4 => serde_json::json!(["formal-proof", "rust-properties", "rust-properties"]),
            _ => serde_json::json!(["formal-proof", "formal-proof"]),
        };
        claim["review_history"].as_array_mut().unwrap().push(review);
    }
    commit(&mut candidate.ledger);
    candidate.report["candidate_history_commitment"] =
        candidate.ledger["history_commitment"].clone();
    let output = account(&f.base, &candidate).unwrap();
    let claim = &output["claims"][0];
    assert_eq!(
        claim["latest_claim_review"]["saved_candidate"]["review_seq"],
        65
    );
    let required = named(&claim["evidence"], "rust-properties");
    assert_eq!(required["required"]["saved_candidate"], true);
    assert_eq!(
        required["latest_review_id_reference"]["saved_candidate"]["review_seq"],
        4
    );
    assert!(named(&claim["evidence"], "additional-proof-001")["latest_review_id_reference"]["saved_candidate"].is_null());
    for (side, snapshot) in [("target", &f.base), ("saved_candidate", &candidate.ledger)] {
        let reviews = snapshot["claims"][0]["review_history"].as_array().unwrap();
        for evidence in claim["evidence"].as_array().unwrap() {
            let expected = reviews
                .iter()
                .filter(|review| {
                    review["evidence_reviewed"]
                        .as_array()
                        .unwrap()
                        .contains(&evidence["id"])
                })
                .max_by_key(|review| review["review_seq"].as_u64().unwrap());
            let expected = expected.map_or(Value::Null, |review| serde_json::json!({
                "review_seq":review["review_seq"], "date":review["date"],
                "decision":review["decision"], "touchpoint_set_sha256":review["touchpoint_set_sha256"],
            }));
            assert_eq!(evidence["latest_review_id_reference"][side], expected);
        }
        let latest = reviews.last().unwrap();
        let reviewed: BTreeSet<_> = latest["evidence_reviewed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| id.as_str().unwrap())
            .collect();
        assert_eq!(
            claim["latest_claim_review"][side],
            serde_json::json!({
                "review_seq":latest["review_seq"], "date":latest["date"],
                "decision":latest["decision"], "touchpoint_set_sha256":latest["touchpoint_set_sha256"],
                "evidence_reviewed":reviewed, "rationale":latest["rationale"],
            })
        );
    }
}

#[test]
fn malformed_snapshots_and_dangling_report_links_refuse() {
    let f = Fixture::new();
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.ledger["claims"][0]["evidence"][0]["touchpoints"] = serde_json::json!(["missing"]);
    assert!(
        account(&f.base, &candidate)
            .unwrap_err()
            .contains("does not exist")
    );
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.report["changed_anchors"] = serde_json::json!([{
        "claim":"FIXTURE", "touchpoint":"missing", "file":"anchor-0.txt", "recorded":"old", "actual":"new"
    }]);
    assert!(
        account(&f.base, &candidate)
            .unwrap_err()
            .contains("unknown touchpoint")
    );
    candidate.report["changed_anchors"] = Value::Null;
    assert!(
        account(&f.base, &candidate)
            .unwrap_err()
            .contains("changed_anchors array")
    );
    candidate.report["target_ledger_sha256"] = Value::from("mismatched");
    assert!(
        account(&f.base, &candidate)
            .unwrap_err()
            .contains("does not match")
    );
}
