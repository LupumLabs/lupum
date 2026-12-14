use super::*;
use crate::ledger::reconcile::tests::{Fixture, append};
use crate::ledger::reconcile::{
    Candidate, PLACEHOLDER, checkpoint, fs, git, intent::Selection, prepare_bundle_at, reviews,
    revision,
};

fn plan(f: &Fixture, target: &Value, candidate: &Candidate) -> Result<Value, Refusal> {
    let pin = checkpoint(&f.base, target, &f.pin).unwrap();
    compile(
        target,
        &candidate.ledger,
        &candidate.report,
        &pin,
        &candidate.pin,
    )
}

#[test]
fn replay_and_renewal_provenance_never_discharge_evidence_obligations() {
    let f = Fixture::new();
    let target = f.changed(0, "anchor target", "2026-09-11");
    let source = f.changed(1, "anchor source", "2026-09-10");
    let candidate = f.candidate(&f.base, &target, &source, None).unwrap();
    let output = plan(&f, &target, &candidate).unwrap();
    let affected = &output["affected_claims"][0];
    assert_eq!(affected["claim"], "FIXTURE");
    assert_eq!(affected["replayed_reviews"].as_array().unwrap().len(), 1);
    assert_eq!(affected["anchor_renewals"].as_array().unwrap().len(), 1);
    assert!(
        affected["reasons"]
            .as_array()
            .unwrap()
            .contains(&Value::from("source_reviews_replayed"))
    );
    assert_eq!(output["fresh_verification"], "unverified");
    assert_eq!(
        output["fresh_verification_scope"],
        "combined candidate inputs"
    );
    assert_eq!(
        output["evidence_execution"],
        "not_performed_by_this_command"
    );
    let obligations = output["evidence_obligations"].as_array().unwrap();
    for id in target["claims"][0]["evidence_policy"]["required"]
        .as_array()
        .unwrap()
    {
        let obligation = obligations
            .iter()
            .find(|row| row["evidence"] == *id)
            .unwrap();
        assert_eq!(obligation["status"], "pending_review");
        assert_eq!(obligation["fresh_verification"], "unverified");
        assert_eq!(
            obligation["evidence_execution"],
            "not_performed_by_this_command"
        );
        assert_eq!(obligation["required_in"]["candidate"], true);
    }
    assert_eq!(output["accepted_checkpoint"]["tree_size"], 1);
    assert_eq!(
        output["accepted_checkpoint"]["root_hash"],
        f.base["history_commitment"]["root_hash"]
    );
    assert_eq!(output["accepted_checkpoint"]["preserved"], true);
    assert_eq!(plan(&f, &target, &candidate).unwrap(), output);
}

#[test]
fn live_anchor_renewal_keeps_recorded_current_evidence_unverified() {
    let f = Fixture::new();
    fs::write(f.root.join("anchor-0.txt"), "anchor drift").unwrap();
    let candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    let output = plan(&f, &f.base, &candidate).unwrap();
    assert_eq!(
        output["affected_claims"][0]["replayed_reviews"],
        serde_json::json!([])
    );
    assert_eq!(
        output["affected_claims"][0]["anchor_renewals"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let evidence = output["evidence_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["evidence"] == "rust-properties")
        .unwrap();
    assert_eq!(
        evidence["recorded_human_assertions"]["saved_candidate"]["recorded_human_health"],
        "current"
    );
    assert_eq!(evidence["status"], "pending_review");
    assert_eq!(evidence["fresh_verification"], "unverified");
    assert_eq!(
        evidence["evidence_execution"],
        "not_performed_by_this_command"
    );
    assert_eq!(
        evidence["direct_changed_anchor_links"]["saved_candidate"],
        serde_json::json!([])
    );
}

#[test]
fn unchanged_claims_keep_required_obligations_visible() {
    let f = Fixture::new();
    let candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    let output = plan(&f, &f.base, &candidate).unwrap();
    assert_eq!(output["affected_claims"], serde_json::json!([]));
    let obligations = output["evidence_obligations"].as_array().unwrap();
    assert_eq!(
        obligations.len(),
        f.base["claims"][0]["evidence_policy"]["required"]
            .as_array()
            .unwrap()
            .len()
    );
    assert!(
        obligations
            .iter()
            .all(|row| row["claim_affected"] == false && row["status"] == "pending_review")
    );
}

#[test]
fn distinguishes_retained_receipts_from_reviews_replayed_this_time() {
    let f = Fixture::new();
    let target = f.changed(0, "anchor target", "2026-09-11");
    let source = f.changed(1, "anchor source", "2026-09-10");
    let first = f.candidate(&f.base, &target, &source, None).unwrap();
    let mut next = source.clone();
    next["claims"][0]["scope"]["operations"]
        .as_array_mut()
        .unwrap()
        .push(Value::from("another operation"));
    append(&mut next, 0, "2026-09-11");
    let second = f
        .candidate(&source, &first.ledger, &next, Some(&first.report))
        .unwrap();
    let output = plan(&f, &first.ledger, &second).unwrap();
    assert_eq!(
        output["retained_replay_mappings"].as_array().unwrap().len(),
        1
    );
    assert_eq!(
        output["affected_claims"][0]["replayed_reviews"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn refuses_incomplete_or_inconsistent_review_provenance_and_checkpoint() {
    let f = Fixture::new();
    fs::write(f.root.join("anchor-0.txt"), "anchor drift").unwrap();
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.report["renewals"] = serde_json::json!([]);
    assert!(matches!(
        plan(&f, &f.base, &candidate),
        Err(Refusal::Provenance(_))
    ));
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.report["renewals"][0]["claim"] = Value::from("unknown");
    assert!(matches!(
        plan(&f, &f.base, &candidate),
        Err(Refusal::Provenance(_))
    ));
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.pin = "1\tbad\n".to_owned();
    assert!(matches!(
        plan(&f, &f.base, &candidate),
        Err(Refusal::Checkpoint(_))
    ));
}

#[test]
fn refuses_unbound_replay_rows_and_mismatched_input_selection() {
    let f = Fixture::new();
    let source = f.changed(0, "anchor source", "2026-09-11");
    let mut candidate = f.candidate(&f.base, &f.base, &source, None).unwrap();
    candidate.report["replayed_reviews"][0]["target_row_sha256"] = Value::from("a".repeat(64));
    assert!(matches!(
        plan(&f, &f.base, &candidate),
        Err(Refusal::Provenance(_))
    ));
    let mut candidate = f.candidate(&f.base, &f.base, &source, None).unwrap();
    candidate.report["input_selection"] = serde_json::json!({"schema": 1, "base_selection": "explicit", "resolved_commits": {"source": "different"}});
    assert_eq!(plan(&f, &f.base, &candidate), Err(Refusal::Selection));
}

#[test]
fn readable_summary_matches_machine_plan_and_retains_draft_rationale() {
    let f = Fixture::new();
    fs::write(f.root.join("anchor-0.txt"), "anchor drift").unwrap();
    let mut candidate = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
    candidate.report["base_commit"] = Value::from("b".repeat(40));
    candidate.report["target_commit"] = Value::from("c".repeat(40));
    let output = plan(&f, &f.base, &candidate).unwrap();
    let readable = summary(&output);
    assert!(readable.contains("0 replayed reviews, 1 anchor changes, 1 renewal rows"));
    assert!(readable.contains("fresh verification for the combined candidate is unverified"));
    assert!(readable.contains("Recorded evidence assertions remain those of the saved snapshots"));
    assert!(readable.contains("Accepted checkpoint retained: 1 rows"));
    assert_eq!(candidate.report["placeholder_rationale"], true);
    assert_eq!(
        reviews(&candidate.ledger["claims"][0]).last().unwrap()["rationale"]
            .as_str()
            .unwrap()
            .split(" Reconciles")
            .next()
            .unwrap(),
        PLACEHOLDER
    );
}

#[test]
fn automatic_bundle_plan_preserves_candidate_bytes_and_legacy_report_fields() {
    let f = Fixture::new();
    git(&f.root, &["init", "--quiet", "--initial-branch=target"]).unwrap();
    for (key, value) in [
        ("user.name", "Fixture"),
        ("user.email", "fixture@example.invalid"),
        ("commit.gpgsign", "false"),
        ("core.hooksPath", "/dev/null"),
    ] {
        git(&f.root, &["config", key, value]).unwrap();
    }
    let write = |ledger: &Value| {
        let path = f.root.join(super::super::LEDGER);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, serde_json::to_string_pretty(ledger).unwrap() + "\n").unwrap();
        fs::write(
            f.root.join(super::super::CHECKPOINT),
            checkpoint(&f.base, ledger, &f.pin).unwrap(),
        )
        .unwrap();
    };
    let commit = || {
        git(&f.root, &["add", "--all"]).unwrap();
        git(&f.root, &["commit", "--quiet", "-m", "fixture"]).unwrap();
        revision(&f.root, "HEAD").unwrap()
    };
    write(&f.base);
    let base = commit();
    git(&f.root, &["branch", "source"]).unwrap();
    let target = f.changed(0, "anchor target", "2026-09-11");
    write(&target);
    let target_id = commit();
    git(&f.root, &["switch", "--quiet", "source"]).unwrap();
    let source = f.changed(1, "anchor source", "2026-09-10");
    write(&source);
    let source_id = commit();
    git(&f.root, &["switch", "--quiet", "target"]).unwrap();
    // Represent already resolved non-ledger inputs without operating a merge.
    fs::write(f.root.join("anchor-1.txt"), "anchor source").unwrap();
    let before_index = fs::read(f.root.join(".git/index")).unwrap();
    let before_ledger = fs::read(f.root.join(super::super::LEDGER)).unwrap();
    let before_pin = fs::read(f.root.join(super::super::CHECKPOINT)).unwrap();
    let selection = Selection::capture(&f.root, None, "source", "HEAD").unwrap();
    assert_eq!(selection.base(), base);
    let mut files = prepare_bundle_at(
        &f.root,
        selection.base(),
        selection.source(),
        selection.target(),
        None,
        PLACEHOLDER,
        "2026-09-12",
    )
    .unwrap();
    let original_files = files.clone();
    let legacy_report: Value = serde_json::from_str(&files[2].1).unwrap();
    let output = augment(&mut files, &selection).unwrap();
    selection.recheck(&f.root).unwrap();
    let report: Value = serde_json::from_str(&files[2].1).unwrap();
    assert_eq!(report["schema"], 1);
    assert_eq!(report["reconciliation_plan"], output);
    assert_eq!(report["input_selection"]["schema"], 1);
    assert_eq!(
        report["input_selection"]["resolved_commits"],
        serde_json::json!({"base": base, "source": source_id, "target": target_id})
    );
    for (key, value) in legacy_report.as_object().unwrap() {
        assert_eq!(&report[key], value, "legacy field {key}");
    }
    for ((name, text), (_, before)) in files.iter().zip(&original_files) {
        if *name != "report.json" {
            assert_eq!(text, before, "unchanged bundle member {name}");
        }
    }
    assert_eq!(fs::read(f.root.join(".git/index")).unwrap(), before_index);
    assert_eq!(
        fs::read(f.root.join(super::super::LEDGER)).unwrap(),
        before_ledger
    );
    assert_eq!(
        fs::read(f.root.join(super::super::CHECKPOINT)).unwrap(),
        before_pin
    );
    assert_eq!(revision(&f.root, "HEAD").unwrap(), target_id);
    assert_eq!(
        output["affected_claims"][0]["replayed_reviews"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        output["affected_claims"][0]["anchor_renewals"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}
