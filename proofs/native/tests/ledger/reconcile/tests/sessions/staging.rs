use super::*;
use session::staging::{Point, stage_with};

#[test]
fn staging_requires_git_with_explicit_object_durability_controls() {
    for version in [
        "git version 2.36.0",
        "git version 2.55.0",
        "git version 3.0.0",
        "git version 2.39.5 (Apple Git-154)",
    ] {
        session::staging::require_git_version(version).unwrap();
    }
    for version in [
        "git version 2.35.9",
        "git version 1.99.0",
        "git version 2.bad.0",
        "unrecognized git",
        "git version 9999999999999999999999.0.0",
    ] {
        assert!(
            session::staging::require_git_version(version).is_err(),
            "{version}"
        );
    }
}

fn record(f: &RebaseFixture, candidate: &Path) -> PathBuf {
    f.ledger
        .root
        .join(".git/minerva-installations")
        .join(fingerprint(&serde_json::json!(
            fs::canonicalize(candidate).unwrap()
        )))
}

fn refs(f: &RebaseFixture) -> String {
    git(&f.ledger.root, &["rev-parse", "HEAD", "source", "dev"]).unwrap()
}

fn index(f: &RebaseFixture) -> Vec<u8> {
    fs::read(f.ledger.root.join(".git/index")).unwrap()
}

fn ready(f: &RebaseFixture) -> PathBuf {
    let candidate = f.prepare("reviewed staging candidate").unwrap();
    session::adopt(&f.ledger.root, &candidate).unwrap();
    candidate
}

fn staged(f: &RebaseFixture, candidate: &Path, tree: &str) {
    assert_eq!(git(&f.ledger.root, &["write-tree"]).unwrap().trim(), tree);
    for (name, path) in [("claims.json", LEDGER), ("history.pin", CHECKPOINT)] {
        assert_eq!(
            git(&f.ledger.root, &["show", &format!(":{path}")]).unwrap(),
            fs::read_to_string(candidate.join(name)).unwrap(),
        );
    }
    assert!(!f.ledger.root.join(".git/index.lock").exists());
    assert!(!record(f, candidate).join("next-index").exists());
}

#[test]
fn staging_is_exact_idempotent_and_preserves_nonledger_entries_and_refs() {
    let f = RebaseFixture::new();
    git(
        &f.ledger.root,
        &["update-index", "--assume-unchanged", "anchor-0.txt"],
    )
    .unwrap();
    let candidate = ready(&f);
    let before_refs = refs(&f);
    let before_flags = git(&f.ledger.root, &["ls-files", "-v", "--", "anchor-0.txt"]).unwrap();
    let tree = session::staging::stage(&f.ledger.root, &candidate).unwrap();
    staged(&f, &candidate, &tree);
    assert_eq!(
        session::staging::stage(&f.ledger.root, &candidate).unwrap(),
        tree
    );
    assert_eq!(refs(&f), before_refs);
    assert_eq!(
        git(&f.ledger.root, &["ls-files", "-v", "--", "anchor-0.txt"]).unwrap(),
        before_flags
    );
    assert!(
        git(
            &f.ledger.root,
            &["-c", "core.editor=true", "rebase", "--continue"]
        )
        .is_err()
    );
    let second = ready(&f);
    let tree = session::staging::stage(&f.ledger.root, &second).unwrap();
    staged(&f, &second, &tree);
    git(
        &f.ledger.root,
        &["-c", "core.editor=true", "rebase", "--continue"],
    )
    .unwrap();
    assert!(session::staging::stage(&f.ledger.root, &second).is_err());
}

#[test]
fn staging_refuses_uninstalled_or_changed_candidates_without_index_changes() {
    for change in ["uninstalled", "ledger", "index", "plan"] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed staging candidate").unwrap();
        if change != "uninstalled" {
            session::adopt(&f.ledger.root, &candidate).unwrap();
        }
        match change {
            "ledger" => fs::write(f.ledger.root.join(LEDGER), "caller edit").unwrap(),
            "index" => {
                git(
                    &f.ledger.root,
                    &["update-index", "--assume-unchanged", "anchor-0.txt"],
                )
                .unwrap();
            }
            "plan" => fs::write(
                f.ledger.root.join(".git/rebase-merge/git-rebase-todo"),
                "break\n",
            )
            .unwrap(),
            "uninstalled" => (),
            _ => unreachable!(),
        }
        let before = index(&f);
        let before_refs = refs(&f);
        assert!(
            session::staging::stage(&f.ledger.root, &candidate).is_err(),
            "{change}"
        );
        assert_eq!(index(&f), before, "{change}");
        assert_eq!(refs(&f), before_refs, "{change}");
        assert!(!f.ledger.root.join(".git/index.lock").exists());
    }
}

#[test]
fn staging_requires_anchor_bytes_in_the_index_even_when_git_hides_a_worktree_edit() {
    let f = RebaseFixture::new();
    git(
        &f.ledger.root,
        &["update-index", "--assume-unchanged", "anchor-0.txt"],
    )
    .unwrap();
    fs::write(
        f.ledger.root.join("anchor-0.txt"),
        "anchor reviewed only in the worktree",
    )
    .unwrap();
    let candidate = ready(&f);
    let before = index(&f);
    assert!(
        session::staging::stage(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("staged anchor differs")
    );
    assert_eq!(index(&f), before);
}

#[test]
fn staging_runs_the_complete_history_sentry_and_refuses_shallow_history() {
    let f = RebaseFixture::new();
    let candidate = ready(&f);
    fs::write(
        f.ledger.root.join(".git/shallow"),
        revision(&f.ledger.root, "HEAD").unwrap() + "\n",
    )
    .unwrap();
    let before = index(&f);
    assert!(
        session::staging::stage(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("shallow")
    );
    assert_eq!(index(&f), before);
}

#[test]
fn staging_refuses_historical_review_rewrites_and_checkpoint_rollbacks() {
    for change in ["review", "checkpoint"] {
        let f = RebaseFixture::with_target_history(None, |fixture, target| {
            match change {
                "review" => {
                    let mut bad = target.clone();
                    bad["claims"][0]["review_history"][0]["rationale"] =
                        Value::from("rewritten historical review");
                    commit(&mut bad);
                    fs::write(
                        fixture.root.join(LEDGER),
                        serde_json::to_string_pretty(&bad).unwrap() + "\n",
                    )
                    .unwrap();
                }
                "checkpoint" => {
                    RebaseFixture::write(fixture, target);
                    let rows = leaves(target).unwrap();
                    fs::write(
                        fixture.root.join(CHECKPOINT),
                        format!(
                            "{}\t{}\n",
                            rows.len(),
                            crate::ledger::hex(titania::tree::tree_head(&rows).root())
                        ),
                    )
                    .unwrap();
                }
                _ => unreachable!(),
            }
            RebaseFixture::commit(&fixture.root);
        });
        let candidate = ready(&f);
        let before = index(&f);
        let error = session::staging::stage(&f.ledger.root, &candidate).unwrap_err();
        assert!(
            error.contains(if change == "review" {
                "rewrites the committed record"
            } else {
                "checkpoint moved backward"
            }),
            "{error}"
        );
        assert_eq!(index(&f), before);
    }
}

#[test]
fn selected_sentry_keeps_the_raw_canonical_domain_guard() {
    let f = RebaseFixture::new();
    let candidate = ready(&f);
    let original = fs::read_to_string(candidate.join("claims.json")).unwrap();
    let raw = original.replace("  ", "\t");
    assert_eq!(
        serde_json::from_str::<Value>(&raw).unwrap(),
        serde_json::from_str::<Value>(&original).unwrap()
    );
    assert!(
        crate::ledger::audit_selected(
            &f.ledger.root,
            raw.as_bytes(),
            &fs::read_to_string(candidate.join("history.pin")).unwrap()
        )
        .unwrap_err()
        .contains("printable-ASCII domain")
    );
}

#[test]
fn staging_materializes_split_indexes_without_changing_unrelated_flags() {
    let f = RebaseFixture::new();
    git(&f.ledger.root, &["config", "core.splitIndex", "true"]).unwrap();
    git(&f.ledger.root, &["update-index", "--split-index"]).unwrap();
    let candidate = ready(&f);
    let tree = session::staging::stage(&f.ledger.root, &candidate).unwrap();
    staged(&f, &candidate, &tree);
    assert_eq!(
        git(&f.ledger.root, &["config", "core.splitIndex"])
            .unwrap()
            .trim(),
        "true"
    );
    assert_eq!(
        session::staging::stage(&f.ledger.root, &candidate).unwrap(),
        tree
    );
}

#[test]
fn staging_recovers_partial_index_scratch_and_preserves_unexpected_pending_files() {
    let f = RebaseFixture::new();
    let candidate = ready(&f);
    assert!(
        stage_with(&f.ledger.root, &candidate, |point| {
            if point == Point::BeforePublish {
                Err("interrupted publication".to_owned())
            } else {
                Ok(())
            }
        })
        .is_err()
    );
    let pending = record(&f, &candidate).join("next-index");
    let bytes = fs::read(&pending).unwrap();
    fs::write(pending, &bytes[..bytes.len() / 2]).unwrap();
    let tree = session::staging::stage(&f.ledger.root, &candidate).unwrap();
    staged(&f, &candidate, &tree);

    let f = RebaseFixture::new();
    let candidate = ready(&f);
    assert!(
        stage_with(&f.ledger.root, &candidate, |point| {
            if point == Point::OriginalSaved {
                Err("interrupted preparation".to_owned())
            } else {
                Ok(())
            }
        })
        .is_err()
    );
    let caller = record(&f, &candidate).join(".staging/caller-note");
    fs::write(&caller, "retain this note").unwrap();
    let before = index(&f);
    assert!(
        session::staging::stage(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("unexpected incomplete staging")
    );
    assert_eq!(fs::read_to_string(caller).unwrap(), "retain this note");
    assert_eq!(index(&f), before);
}

#[test]
fn staging_refuses_a_changed_completed_index_record() {
    let f = RebaseFixture::new();
    let candidate = ready(&f);
    assert!(
        stage_with(&f.ledger.root, &candidate, |point| {
            if point == Point::Planned {
                Err("pause before publication".to_owned())
            } else {
                Ok(())
            }
        })
        .is_err()
    );
    let saved = record(&f, &candidate).join("staging/after-index");
    fs::write(&saved, "caller index record").unwrap();
    let before = index(&f);
    assert!(
        session::staging::stage(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("record was changed")
    );
    assert_eq!(index(&f), before);
    assert_eq!(fs::read_to_string(saved).unwrap(), "caller index record");
}

#[test]
fn staging_preserves_caller_changes_during_index_preparation() {
    for change in ["ledger", "anchor", "scratch"] {
        let f = RebaseFixture::new();
        let candidate = ready(&f);
        let before = index(&f);
        let result = stage_with(&f.ledger.root, &candidate, |point| {
            if point == Point::BeforePublish {
                match change {
                    "ledger" => fs::write(f.ledger.root.join(LEDGER), "caller ledger").unwrap(),
                    "anchor" => {
                        fs::write(f.ledger.root.join("anchor-0.txt"), "caller anchor").unwrap()
                    }
                    "scratch" => {
                        fs::write(record(&f, &candidate).join("next-index"), "caller scratch")
                            .unwrap()
                    }
                    _ => unreachable!(),
                }
            }
            Ok(())
        });
        assert!(result.is_err(), "{change}");
        assert_eq!(index(&f), before, "{change}");
        assert!(!f.ledger.root.join(".git/index.lock").exists());
    }
}

#[test]
fn staging_does_not_reclaim_a_foreign_index_lock() {
    let f = RebaseFixture::new();
    let candidate = ready(&f);
    let lock = f.ledger.root.join(".git/index.lock");
    fs::write(&lock, b"another operation").unwrap();
    let before = index(&f);
    assert!(session::staging::stage(&f.ledger.root, &candidate).is_err());
    assert_eq!(index(&f), before);
    assert_eq!(fs::read(lock).unwrap(), b"another operation");
}

#[test]
#[ignore = "subprocess crash control for index publication"]
fn interrupted_staging_worker() {
    let root = PathBuf::from(std::env::var_os("MINERVA_STAGE_TEST_ROOT").unwrap());
    let candidate = PathBuf::from(std::env::var_os("MINERVA_STAGE_TEST_CANDIDATE").unwrap());
    let requested = std::env::var("MINERVA_STAGE_TEST_POINT").unwrap();
    stage_with(&root, &candidate, |point| {
        if format!("{point:?}") == requested {
            std::process::exit(77);
        }
        Ok(())
    })
    .unwrap();
    panic!("staging did not reach its crash point");
}

#[test]
fn staging_recovers_after_process_death_before_and_after_index_publication() {
    for point in [
        "Locked",
        "OriginalSaved",
        "IndexBuilt",
        "Planned",
        "BeforePublish",
        "Published",
    ] {
        let f = RebaseFixture::new();
        let candidate = ready(&f);
        let before_refs = refs(&f);
        let status = Command::new(std::env::current_exe().unwrap())
            .args([
                "--ignored",
                "--exact",
                "ledger::reconcile::tests::sessions::staging::interrupted_staging_worker",
            ])
            .env("MINERVA_STAGE_TEST_ROOT", &f.ledger.root)
            .env("MINERVA_STAGE_TEST_CANDIDATE", &candidate)
            .env("MINERVA_STAGE_TEST_POINT", point)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(77), "{point}");
        let tree = session::staging::stage(&f.ledger.root, &candidate).unwrap();
        staged(&f, &candidate, &tree);
        assert_eq!(refs(&f), before_refs);
    }
}

fn reseal_candidate(f: &RebaseFixture, candidate: &Path) -> PathBuf {
    // Preserve every receipt and context member; only recompute the existing byte seal.
    let members = [
        "claims.json",
        "history.pin",
        "report.json",
        "base-claims.json",
        "target-claims.json",
        "source-claims.json",
        "target-history.pin",
        "session-context.json",
        "worktree-claims.json",
        "worktree-history.pin",
    ];
    let content: Vec<Value> = members
        .iter()
        .map(|name| {
            serde_json::json!([
                name,
                super::super::super::super::sha256_hex(&fs::read(candidate.join(name)).unwrap())
            ])
        })
        .collect();
    let renamed = f
        .session
        .join(format!("step-{}", fingerprint(&Value::Array(content))));
    fs::rename(candidate, &renamed).unwrap();
    renamed
}

fn selected_raw_is_refused(
    transform: impl FnOnce(&str) -> String,
    expected: &str,
    same_value: bool,
) {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed sealed staging control").unwrap();
    let claims = candidate.join("claims.json");
    let valid = fs::read_to_string(&claims).unwrap();
    let raw = transform(&valid);
    assert!(raw != valid, "the control must change the selected bytes");
    if same_value {
        assert_eq!(
            serde_json::from_str::<Value>(&raw).unwrap(),
            serde_json::from_str::<Value>(&valid).unwrap()
        );
    }
    fs::write(claims, raw).unwrap();
    let candidate = reseal_candidate(&f, &candidate);
    let before = f.state();
    let before_index = index(&f);
    let before_refs = refs(&f);
    let bytes = fs::read(candidate.join("claims.json")).unwrap();
    assert!(!record(&f, &candidate).exists());
    let error = stage_with(&f.ledger.root, &candidate, |_| {
        panic!("raw refusal must precede all staging observation points")
    })
    .unwrap_err();
    assert!(error.contains(expected), "{error}");
    assert_eq!(f.state(), before);
    assert_eq!(index(&f), before_index);
    assert_eq!(refs(&f), before_refs);
    assert_eq!(fs::read(candidate.join("claims.json")).unwrap(), bytes);
    assert!(!record(&f, &candidate).exists());
    assert!(!f.ledger.root.join(".git/minerva-installations").exists());
    assert!(!f.ledger.root.join(".git/index.lock").exists());
}

#[test]
fn staging_refuses_plain_duplicate_in_sealed_candidate_before_side_effects() {
    selected_raw_is_refused(
        |raw| raw.replacen("\"schema\": 3", "\"schema\": 3, \"schema\": 3", 1),
        "duplicate JSON object member name",
        true,
    );
}

#[test]
fn staging_refuses_escaped_duplicate_in_sealed_candidate_before_side_effects() {
    selected_raw_is_refused(
        |raw| raw.replacen("\"schema\": 3", "\"schema\": 3, \"\\u0073chema\": 3", 1),
        "duplicate JSON object member name",
        true,
    );
}

#[test]
fn staging_refuses_nested_duplicate_in_sealed_candidate_before_side_effects() {
    selected_raw_is_refused(
        |raw| raw.replacen("\"review_seq\":0", "\"review_seq\":0, \"review_seq\":0", 1),
        "duplicate JSON object member name",
        true,
    );
}

#[test]
fn staging_refuses_underflow_in_sealed_candidate_before_side_effects() {
    selected_raw_is_refused(
        |raw| raw.replacen("\"review_seq\":0", "\"review_seq\":1e-999", 1),
        "safe-integer domain",
        false,
    );
}

#[test]
fn staging_bounded_reader_refuses_oversized_selected_ledger() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed bounded reader control").unwrap();
    let claims = candidate.join("claims.json");
    fs::File::options()
        .write(true)
        .open(claims)
        .unwrap()
        .set_len(64 * 1024 * 1024 + 1)
        .unwrap();
    let before = f.state();
    let before_index = index(&f);
    let before_refs = refs(&f);
    let error = session::staging::stage(&f.ledger.root, &candidate).unwrap_err();
    assert!(
        error.contains("nonregular or oversized session file"),
        "{error}"
    );
    assert_eq!(f.state(), before);
    assert_eq!(index(&f), before_index);
    assert_eq!(refs(&f), before_refs);
    assert!(!f.ledger.root.join(".git/minerva-installations").exists());
    assert!(!f.ledger.root.join(".git/index.lock").exists());
}
