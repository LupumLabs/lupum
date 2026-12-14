use super::*;

#[cfg(unix)]
mod adoption;
#[cfg(unix)]
mod continuation;
#[cfg(unix)]
mod staging;

struct RebaseFixture {
    ledger: Fixture,
    session: PathBuf,
    first: String,
    second: String,
}

impl RebaseFixture {
    fn new() -> Self {
        Self::with_first_ledger(None)
    }

    fn with_first_ledger(raw: Option<&str>) -> Self {
        Self::with_target_history(raw, |_, _| ())
    }

    fn with_target_history(raw: Option<&str>, history: impl FnOnce(&Fixture, &Value)) -> Self {
        let ledger = Fixture::new();
        let root = &ledger.root;
        git(root, &["init", "--quiet", "--initial-branch=source"]).unwrap();
        for (key, value) in [
            ("user.name", "Fixture"),
            ("user.email", "fixture@example.invalid"),
            ("commit.gpgsign", "false"),
            ("core.hooksPath", "/dev/null"),
            ("core.autocrlf", "false"),
            ("rebase.backend", "merge"),
        ] {
            git(root, &["config", key, value]).unwrap();
        }
        fs::create_dir_all(root.join(LEDGER).parent().unwrap()).unwrap();
        Self::write(&ledger, &ledger.base);
        Self::commit(root);
        git(root, &["branch", "dev"]).unwrap();

        let first_ledger = ledger.changed(1, "anchor source first", "2026-09-10");
        Self::write(&ledger, &first_ledger);
        if let Some(raw) = raw {
            fs::write(root.join(LEDGER), raw).unwrap();
        }
        let first = Self::commit(root);
        fs::write(root.join("intervening.txt"), "no ledger change\n").unwrap();
        Self::commit(root);
        let mut second_ledger = first_ledger;
        let tp = &mut second_ledger["claims"][0]["touchpoints"][1];
        fs::write(
            root.join(tp["file"].as_str().unwrap()),
            "anchor source second",
        )
        .unwrap();
        tp["sha256"] = Value::from(super::super::super::sha256_hex(b"anchor source second"));
        append(&mut second_ledger, 0, "2026-09-11");
        Self::write(&ledger, &second_ledger);
        let second = Self::commit(root);

        git(root, &["switch", "--quiet", "dev"]).unwrap();
        let target = ledger.changed(0, "anchor target", "2026-09-11");
        history(&ledger, &target);
        Self::write(&ledger, &target);
        Self::commit(root);
        git(root, &["switch", "--quiet", "source"]).unwrap();
        assert!(git(root, &["-c", "rebase.updateRefs=false", "rebase", "dev"]).is_err());
        assert_eq!(revision(root, "REBASE_HEAD").unwrap(), first);
        let session = root.with_extension("session");
        Self {
            ledger,
            session,
            first,
            second,
        }
    }

    fn write(f: &Fixture, ledger: &Value) {
        fs::write(
            f.root.join(LEDGER),
            serde_json::to_string_pretty(ledger).unwrap() + "\n",
        )
        .unwrap();
        fs::write(
            f.root.join(CHECKPOINT),
            checkpoint(&f.base, ledger, &f.pin).unwrap(),
        )
        .unwrap();
    }

    fn commit(root: &Path) -> String {
        git(root, &["add", "--all"]).unwrap();
        git(root, &["commit", "--quiet", "-m", "fixture"]).unwrap();
        revision(root, "HEAD").unwrap()
    }

    fn prepare(&self, rationale: &str) -> Result<PathBuf> {
        session::prepare(&self.ledger.root, &self.session, rationale)
    }

    fn adopt_and_continue(&self, candidate: &Path) -> Result<String> {
        for (name, path) in [("claims.json", LEDGER), ("history.pin", CHECKPOINT)] {
            fs::copy(candidate.join(name), self.ledger.root.join(path)).unwrap();
        }
        self.continue_rebase()
    }

    fn continue_rebase(&self) -> Result<String> {
        git(&self.ledger.root, &["add", LEDGER, CHECKPOINT]).unwrap();
        git(
            &self.ledger.root,
            &["-c", "core.editor=true", "rebase", "--continue"],
        )
    }

    fn state(&self) -> Vec<String> {
        let root = &self.ledger.root;
        vec![
            revision(root, "HEAD").unwrap(),
            revision(root, "source").unwrap(),
            revision(root, "dev").unwrap(),
            git(root, &["ls-files", "--stage"]).unwrap(),
            git(root, &["status", "--porcelain=v1"]).unwrap(),
            fs::read_to_string(root.join(LEDGER)).unwrap(),
            fs::read_to_string(root.join(CHECKPOINT)).unwrap(),
        ]
    }
}

impl Drop for RebaseFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.session);
    }
}

#[cfg(unix)]
fn explanation_cli(f: &RebaseFixture, candidate: &Path) -> Command {
    use std::os::unix::fs::PermissionsExt as _;

    let bin = f.session.join("cli-bin");
    if !bin.exists() {
        fs::create_dir(&bin).unwrap();
        // Exercise the real wrapper and maintenance binary without a nested build.
        let cargo = bin.join("cargo");
        fs::write(
            &cargo,
            r#"#!/bin/bash
printf 'EXPLAIN_OUTPUT=%s\n' "$MINERVA_RECONCILE_EXPLAIN_OUTPUT" >&2
"$MINERVA_RECONCILE_TEST_BINARY" ledger::reconcile::emit_candidate --ignored --exact --nocapture
result=$?
if [[ ${MINERVA_RECONCILE_TEST_DRIVER_FAILURE+x} ]]; then exit 37; fi
exit "$result"
"#,
        )
        .unwrap();
        fs::set_permissions(cargo, fs::Permissions::from_mode(0o755)).unwrap();
        // Only wrapper utilities are available; Git and proof commands are absent.
        for name in ["dirname", "mktemp", "cat", "rm"] {
            let source = ["/bin", "/usr/bin"]
                .into_iter()
                .map(|dir| Path::new(dir).join(name))
                .find(|path| path.is_file())
                .unwrap();
            std::os::unix::fs::symlink(source, bin.join(name)).unwrap();
        }
    }
    let mut command = Command::new("/bin/bash");
    command
        .arg(repo("proofs/MinervaExtract/reconcile-ledger.sh"))
        .arg("--explain")
        .arg(candidate)
        .env_clear()
        .env("PATH", bin)
        .env(
            "MINERVA_RECONCILE_TEST_BINARY",
            std::env::current_exe().unwrap(),
        );
    command
}

#[cfg(unix)]
fn assert_explanation_scratch_cleaned(output: &std::process::Output) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let path = stderr
        .lines()
        .find_map(|line| line.strip_prefix("EXPLAIN_OUTPUT="))
        .map(PathBuf::from)
        .unwrap();
    assert!(!path.exists());
    assert!(!path.parent().unwrap().exists());
}

#[test]
fn explanation_reads_saved_draft_without_live_git_or_session_changes() {
    let f = RebaseFixture::new();
    let candidate = f.prepare(PLACEHOLDER).unwrap();
    #[cfg(unix)]
    let mut cli = explanation_cli(&f, &candidate);
    let before = f.state();
    let bundle_before: Vec<_> = fs::read_dir(&candidate)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            (path.clone(), fs::read(path).unwrap())
        })
        .collect();
    let mut session_before: Vec<_> = fs::read_dir(&f.session)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    session_before.sort();
    let lock_before = fs::read(f.session.join("lock")).unwrap();
    let hidden = f.ledger.root.with_extension("temporarily-hidden");
    fs::rename(&f.ledger.root, &hidden).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "ledger::reconcile::emit_candidate",
            "--ignored",
            "--exact",
            "--nocapture",
        ])
        .env_clear()
        .env("PATH", "")
        .env("MINERVA_RECONCILE_EXPLAIN", &candidate)
        .output();
    #[cfg(unix)]
    let cli_output = cli.output();
    fs::rename(&hidden, &f.ledger.root).unwrap();
    let output = output.unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("\"comparison\": \"saved candidate comparison\""));
    assert!(stdout.contains("\"draft_rationale\": true"));
    assert!(stdout.contains("\"prior_adoption\": \"unknown\""));
    #[cfg(unix)]
    {
        let cli_output = cli_output.unwrap();
        assert!(cli_output.status.success(), "{cli_output:?}");
        let account: Value = serde_json::from_slice(&cli_output.stdout).unwrap();
        assert_eq!(
            account["account"]["comparison"],
            "saved candidate comparison"
        );
        assert_eq!(account["account"]["draft_rationale"], true);
        assert_eq!(account["account"]["effects"]["prior_adoption"], "unknown");
        assert!(String::from_utf8_lossy(&cli_output.stderr).contains("running 1 test"));
        assert_explanation_scratch_cleaned(&cli_output);
    }
    assert_eq!(f.state(), before);
    for (path, bytes) in bundle_before {
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
    let mut session_after: Vec<_> = fs::read_dir(&f.session)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    session_after.sort();
    assert_eq!(session_after, session_before);
    assert_eq!(fs::read(f.session.join("lock")).unwrap(), lock_before);
    assert!(!f.session.join(".candidate").exists());
    #[cfg(unix)]
    {
        use std::process::Stdio;
        let destination = f.session.join("cli-bin/append-output");
        let prefix = b"existing stdout bytes\n";
        fs::write(&destination, prefix).unwrap();
        cli.stdout(Stdio::from(
            fs::OpenOptions::new()
                .append(true)
                .open(&destination)
                .unwrap(),
        ));
        let appended = cli.output().unwrap();
        assert!(appended.status.success(), "{appended:?}");
        let bytes = fs::read(&destination).unwrap();
        assert!(bytes.starts_with(prefix));
        let _: Value = serde_json::from_slice(&bytes[prefix.len()..]).unwrap();
        assert_explanation_scratch_cleaned(&appended);

        // A runner failure after writing a valid account must publish nothing.
        cli.stdout(Stdio::piped())
            .env("MINERVA_RECONCILE_TEST_DRIVER_FAILURE", "1");
        let failed = cli.output().unwrap();
        assert_eq!(failed.status.code(), Some(37));
        assert!(failed.stdout.is_empty());
        assert_explanation_scratch_cleaned(&failed);

        cli.env_remove("MINERVA_RECONCILE_TEST_DRIVER_FAILURE")
            .arg("--adopt")
            .arg(&candidate);
        let mixed = cli.output().unwrap();
        assert!(!mixed.status.success());
        assert!(mixed.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&mixed.stderr)
                .contains("--explain cannot be combined with ADOPT")
        );
        assert_explanation_scratch_cleaned(&mixed);
    }
    let rejected = Command::new(std::env::current_exe().unwrap())
        .args([
            "ledger::reconcile::emit_candidate",
            "--ignored",
            "--exact",
            "--nocapture",
        ])
        .env_clear()
        .env("PATH", "")
        .env("MINERVA_RECONCILE_EXPLAIN", &candidate)
        .env("MINERVA_RECONCILE_ADOPT", &candidate)
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("--explain cannot be combined with ADOPT")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn explanation_refuses_tampered_bundle_without_opening_session_state() {
    let f = RebaseFixture::new();
    let candidate = f.prepare(PLACEHOLDER).unwrap();
    fs::write(candidate.join("claims.json"), "malformed").unwrap();
    let before = f.state();
    fs::remove_file(f.session.join("lock")).unwrap();
    assert!(
        session::explain(&candidate)
            .unwrap_err()
            .contains("modified after publication")
    );
    assert!(!f.session.join("lock").exists());
    assert_eq!(f.state(), before);
    #[cfg(unix)]
    {
        let rejected = explanation_cli(&f, &candidate).output().unwrap();
        assert!(!rejected.status.success());
        assert!(rejected.stdout.is_empty());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("modified after publication"));
        assert_explanation_scratch_cleaned(&rejected);
        assert!(!f.session.join("lock").exists());
        assert_eq!(f.state(), before);
    }
    assert!(
        session::explain(Path::new("relative/step-invalid"))
            .unwrap_err()
            .contains("absolute")
    );
}

#[test]
fn session_replays_two_conflicts_across_an_unchanged_ledger_commit() {
    let f = RebaseFixture::new();
    let before = f.state();
    let draft = f.prepare(PLACEHOLDER).unwrap();
    assert_eq!(f.prepare(PLACEHOLDER).unwrap(), draft);
    assert_eq!(f.state(), before);

    let first = f.prepare("reviewed first combined anchors").unwrap();
    assert_ne!(first, draft);
    assert_eq!(f.prepare("reviewed first combined anchors").unwrap(), first);
    assert_eq!(f.state(), before);
    assert!(f.adopt_and_continue(&first).is_err());
    assert_eq!(revision(&f.ledger.root, "REBASE_HEAD").unwrap(), f.second);
    assert_ne!(revision(&f.ledger.root, "REBASE_HEAD^1").unwrap(), f.first);

    let second_before = f.state();
    let second = f.prepare("reviewed second combined anchors").unwrap();
    assert_eq!(f.state(), second_before);
    let report: Value =
        serde_json::from_str(&fs::read_to_string(second.join("report.json")).unwrap()).unwrap();
    assert_eq!(report["replayed_reviews"].as_array().unwrap().len(), 2);
    let target: Value =
        serde_json::from_str(&snapshot(&f.ledger.root, "HEAD", LEDGER).unwrap()).unwrap();
    let candidate: Value =
        serde_json::from_str(&fs::read_to_string(second.join("claims.json")).unwrap()).unwrap();
    assert!(
        leaves(&candidate)
            .unwrap()
            .starts_with(&leaves(&target).unwrap())
    );
    checkpoint(
        &candidate,
        &candidate,
        &fs::read_to_string(second.join("history.pin")).unwrap(),
    )
    .unwrap();
    f.adopt_and_continue(&second).unwrap();
    git(
        &f.ledger.root,
        &["merge-base", "--is-ancestor", "dev", "source"],
    )
    .unwrap();
    assert!(
        f.prepare("completed rebase")
            .unwrap_err()
            .contains("paused")
    );
}

#[test]
fn unretained_reviewed_candidate_and_retained_draft_cannot_supply_a_receipt() {
    let f = RebaseFixture::new();
    let draft = f.prepare(PLACEHOLDER).unwrap();
    f.prepare("reviewed but not adopted").unwrap();
    assert!(f.adopt_and_continue(&draft).is_err());
    let before = f.state();
    assert!(
        f.prepare("next step")
            .unwrap_err()
            .contains("no retained receipt with a supplied rationale")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn modified_published_candidate_is_refused_without_git_changes() {
    let f = RebaseFixture::new();
    let first = f.prepare("reviewed candidate").unwrap();
    assert!(f.adopt_and_continue(&first).is_err());
    fs::write(first.join("source-claims.json"), "{}").unwrap();
    let before = f.state();
    assert!(
        f.prepare("next step")
            .unwrap_err()
            .contains("modified after publication")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn interrupted_publication_recovers_and_preserves_completed_candidates() {
    let f = RebaseFixture::new();
    let first = f.prepare(PLACEHOLDER).unwrap();
    let before = fs::read(first.join("report.json")).unwrap();
    let pending = f.session.join(".candidate");
    fs::create_dir(&pending).unwrap();
    fs::write(pending.join("claims.json"), "interrupted write").unwrap();
    let reviewed = f.prepare("reviewed after interruption").unwrap();
    assert!(!pending.exists());
    assert_eq!(fs::read(first.join("report.json")).unwrap(), before);
    assert!(reviewed.join("session-context.json").is_file());
}

#[test]
fn session_lock_and_rebase_identity_refuse_concurrent_or_unrelated_use() {
    let f = RebaseFixture::new();
    f.prepare(PLACEHOLDER).unwrap();
    let lock = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(f.session.join("lock"))
        .unwrap();
    lock.try_lock().unwrap();
    assert!(f.prepare(PLACEHOLDER).unwrap_err().contains("busy"));
    drop(lock);
    git(&f.ledger.root, &["rebase", "--abort"]).unwrap();
    git(&f.ledger.root, &["switch", "--quiet", "dev"]).unwrap();
    fs::write(f.ledger.root.join("new-target.txt"), "new target").unwrap();
    RebaseFixture::commit(&f.ledger.root);
    git(&f.ledger.root, &["switch", "--quiet", "source"]).unwrap();
    assert!(git(&f.ledger.root, &["rebase", "dev"]).is_err());
    let before = f.state();
    assert!(
        f.prepare(PLACEHOLDER)
            .unwrap_err()
            .contains("different worktree or rebase")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn session_refuses_repository_destinations_and_oversized_manifest() {
    let f = RebaseFixture::new();
    for path in [
        &f.ledger.root,
        &f.ledger.root.join(".git"),
        &f.ledger.root.join("session"),
        &f.ledger
            .root
            .join("..")
            .join(f.ledger.root.file_name().unwrap()),
    ] {
        assert!(session::prepare(&f.ledger.root, path, PLACEHOLDER).is_err());
    }
    assert!(!f.ledger.root.join("lock").exists());
    f.prepare(PLACEHOLDER).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(f.session.join("session.json"))
        .unwrap()
        .set_len(64 * 1024 * 1024 + 1)
        .unwrap();
    assert!(f.prepare(PLACEHOLDER).unwrap_err().contains("oversized"));
}

#[test]
fn editing_the_rebase_plan_invalidates_the_session() {
    let f = RebaseFixture::new();
    f.prepare(PLACEHOLDER).unwrap();
    let todo = f.ledger.root.join(".git/rebase-merge/git-rebase-todo");
    let text = fs::read_to_string(&todo).unwrap();
    fs::write(&todo, text.lines().skip(1).collect::<Vec<_>>().join("\n")).unwrap();
    let before = f.state();
    assert!(
        f.prepare(PLACEHOLDER)
            .unwrap_err()
            .contains("different worktree or rebase")
    );
    assert_eq!(f.state(), before);
}

#[cfg(unix)]
#[test]
fn linked_session_members_are_refused_without_changing_the_link_target() {
    for member in ["lock", "session.json", "report.json"] {
        let f = RebaseFixture::new();
        let candidate = f.prepare(PLACEHOLDER).unwrap();
        let path = if member == "report.json" {
            candidate.join(member)
        } else {
            f.session.join(member)
        };
        let target = f.ledger.root.join("anchor-0.txt");
        let before = fs::read(&target).unwrap();
        fs::remove_file(&path).unwrap();
        std::os::unix::fs::symlink(&target, &path).unwrap();
        assert!(f.prepare(PLACEHOLDER).is_err());
        assert_eq!(fs::read(&target).unwrap(), before);
    }
}

#[test]
fn malformed_committed_ledger_is_refused_before_receipt_selection() {
    for raw in ["{}", "[]", "{"] {
        let f = RebaseFixture::with_first_ledger(Some(raw));
        let before = f.state();
        assert!(f.prepare(PLACEHOLDER).is_err());
        assert_eq!(f.state(), before);
    }
}

#[test]
fn interrupted_cleanup_refuses_unexpected_files_without_deleting_them() {
    let f = RebaseFixture::new();
    f.prepare(PLACEHOLDER).unwrap();
    let pending = f.session.join(".candidate");
    fs::create_dir(&pending).unwrap();
    fs::write(pending.join("claims.json"), "partial").unwrap();
    fs::write(pending.join("keep.txt"), "unexpected caller data").unwrap();
    assert!(
        f.prepare("another candidate")
            .unwrap_err()
            .contains("unexpected entry")
    );
    assert_eq!(
        fs::read_to_string(pending.join("claims.json")).unwrap(),
        "partial"
    );
    assert_eq!(
        fs::read_to_string(pending.join("keep.txt")).unwrap(),
        "unexpected caller data"
    );
}

fn ambiguous_committed_source_is_refused(transform: impl FnOnce(&str) -> String) {
    let template = Fixture::new();
    let first = template.changed(1, "anchor source first", "2026-09-10");
    let valid = serde_json::to_string_pretty(&first).unwrap() + "\n";
    let raw = transform(&valid);
    assert_ne!(raw, valid, "the control must change actual committed bytes");
    assert_eq!(serde_json::from_str::<Value>(&raw).unwrap(), first);
    let f = RebaseFixture::with_first_ledger(Some(&raw));
    let before = f.state();
    let index = fs::read(f.ledger.root.join(".git/index")).unwrap();
    let error = f.prepare("reviewed ambiguous raw source").unwrap_err();
    assert!(
        error.contains("duplicate JSON object member name"),
        "{error}"
    );
    assert_eq!(f.state(), before);
    assert_eq!(fs::read(f.ledger.root.join(".git/index")).unwrap(), index);
    assert!(!f.ledger.root.join(".git/index.lock").exists());
    if f.session.exists() {
        for entry in fs::read_dir(&f.session).unwrap() {
            let name = entry.unwrap().file_name();
            let name = name.to_string_lossy();
            assert!(!name.starts_with("step-") && name != ".candidate", "{name}");
        }
    }
}

#[test]
fn reconciliation_refuses_plain_duplicate_source_before_publication() {
    ambiguous_committed_source_is_refused(|raw| {
        raw.replacen("\"schema\": 3", "\"schema\": 3, \"schema\": 3", 1)
    });
}

#[test]
fn reconciliation_refuses_escaped_duplicate_source_before_publication() {
    ambiguous_committed_source_is_refused(|raw| {
        raw.replacen("\"schema\": 3", "\"schema\": 3, \"\\u0073chema\": 3", 1)
    });
}

#[test]
fn reconciliation_refuses_nested_duplicate_source_before_publication() {
    ambiguous_committed_source_is_refused(|raw| {
        raw.replacen(
            "\"review_seq\": 0",
            "\"review_seq\": 0, \"review_seq\": 0",
            1,
        )
    });
}
