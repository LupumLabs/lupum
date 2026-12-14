use super::*;
use session::continuation::{
    observe::Continuation,
    state::{Applied, Progress},
};
use std::process::Command;

fn ready(f: &RebaseFixture) -> (PathBuf, Continuation) {
    let candidate = f.prepare("reviewed continuation candidate").unwrap();
    session::adopt(&f.ledger.root, &candidate).unwrap();
    session::staging::stage(&f.ledger.root, &candidate).unwrap();
    let continuation = Continuation::capture(&f.ledger.root, &candidate).unwrap();
    (candidate, continuation)
}

#[test]
fn continuation_observes_real_pending_next_conflict_and_completed_states() {
    let f = RebaseFixture::new();
    let (_, first) = ready(&f);
    let before = f.state();
    assert_eq!(first.observe().unwrap(), Progress::Pending);
    assert_eq!(f.state(), before);
    assert!(f.continue_rebase().is_err());
    let Progress::Paused {
        applied: Applied::Commit(applied),
        source,
    } = first.observe().unwrap()
    else {
        panic!("expected the next source conflict");
    };
    assert_eq!(source.as_str(), f.second);
    assert_eq!(
        applied.as_str(),
        revision(&f.ledger.root, "HEAD^1").unwrap()
    );
    let (_, second) = ready(&f);
    f.continue_rebase().unwrap();
    let Progress::Finished {
        applied: Applied::Commit(applied),
        tip,
    } = second.observe().unwrap()
    else {
        panic!("expected completed rebase");
    };
    assert_eq!(applied, tip);
    assert_eq!(tip.as_str(), revision(&f.ledger.root, "source").unwrap());
    assert!(matches!(
        first.observe().unwrap(),
        Progress::Finished { .. }
    ));
}

#[test]
fn continuation_recognizes_commit_creation_before_cursor_advance() {
    let f = RebaseFixture::new();
    let (_, continuation) = ready(&f);
    // This is the durable Git state reached before a post-commit hook finishes.
    git(&f.ledger.root, &["commit", "--quiet", "--no-edit"]).unwrap();
    assert_eq!(revision(&f.ledger.root, "REBASE_HEAD").unwrap(), f.first);
    let Progress::Applied(Applied::Commit(applied)) = continuation.observe().unwrap() else {
        panic!("expected a committed step with its old source cursor");
    };
    assert_eq!(applied.as_str(), revision(&f.ledger.root, "HEAD").unwrap());
    assert!(f.continue_rebase().is_err());
    assert!(matches!(
        continuation.observe().unwrap(),
        Progress::Paused { .. }
    ));
}

#[test]
fn continuation_refuses_index_plan_branch_and_worktree_movement() {
    for change in ["index", "plan", "branch", "worktree", "mode"] {
        let f = RebaseFixture::new();
        let (_, continuation) = ready(&f);
        match change {
            "index" => {
                git(
                    &f.ledger.root,
                    &["update-index", "--assume-unchanged", "anchor-0.txt"],
                )
                .unwrap();
            }
            "plan" => {
                fs::write(
                    f.ledger.root.join(".git/rebase-merge/git-rebase-todo"),
                    "break\n",
                )
                .unwrap();
            }
            "branch" => {
                git(&f.ledger.root, &["update-ref", "refs/heads/source", "HEAD"]).unwrap();
            }
            "worktree" => {
                fs::write(f.ledger.root.join("anchor-0.txt"), "unstaged caller change").unwrap();
            }
            "mode" => {
                use std::os::unix::fs::PermissionsExt as _;
                git(&f.ledger.root, &["config", "core.filemode", "true"]).unwrap();
                fs::set_permissions(
                    f.ledger.root.join("anchor-0.txt"),
                    fs::Permissions::from_mode(0o755),
                )
                .unwrap();
            }
            _ => unreachable!(),
        }
        let before = f.state();
        assert!(continuation.observe().is_err(), "{change}");
        assert_eq!(f.state(), before, "{change}");
    }
}

#[test]
fn continuation_requires_a_completed_staging_record() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed but unstaged candidate").unwrap();
    assert!(Continuation::capture(&f.ledger.root, &candidate).is_err());
    session::adopt(&f.ledger.root, &candidate).unwrap();
    assert!(Continuation::capture(&f.ledger.root, &candidate).is_err());
    session::staging::stage(&f.ledger.root, &candidate).unwrap();
    Continuation::capture(&f.ledger.root, &candidate).unwrap();
}

#[test]
fn continuation_refuses_staged_edits_after_commit_creation_and_completion() {
    for completed in [false, true] {
        let f = RebaseFixture::new();
        let (_, mut continuation) = ready(&f);
        if completed {
            assert!(f.continue_rebase().is_err());
            (_, continuation) = ready(&f);
            f.continue_rebase().unwrap();
        } else {
            git(&f.ledger.root, &["commit", "--quiet", "--no-edit"]).unwrap();
        }
        fs::write(f.ledger.root.join("caller.txt"), "staged caller work").unwrap();
        git(&f.ledger.root, &["add", "caller.txt"]).unwrap();
        let before = f.state();
        assert!(continuation.observe().is_err(), "completed: {completed}");
        assert_eq!(f.state(), before);
    }
}

#[test]
fn continuation_refuses_suppressed_tracked_entries_without_clearing_flags_or_edits() {
    for flag in ["--assume-unchanged", "--skip-worktree"] {
        let f = RebaseFixture::new();
        git(&f.ledger.root, &["update-index", flag, "anchor-0.txt"]).unwrap();
        let candidate = f.prepare("candidate with retained index flags").unwrap();
        session::adopt(&f.ledger.root, &candidate).unwrap();
        session::staging::stage(&f.ledger.root, &candidate).unwrap();
        let before = f.state();
        assert!(Continuation::capture(&f.ledger.root, &candidate).is_err());
        assert_eq!(f.state(), before);

        let f = RebaseFixture::new();
        let (_, continuation) = ready(&f);
        git(&f.ledger.root, &["update-index", flag, "anchor-0.txt"]).unwrap();
        fs::write(f.ledger.root.join("anchor-0.txt"), "hidden caller edit").unwrap();
        assert!(
            git(&f.ledger.root, &["diff", "--numstat"])
                .unwrap()
                .is_empty()
        );
        let before = f.state();
        assert!(continuation.observe().unwrap_err().contains("flags"));
        assert_eq!(f.state(), before);
        assert_eq!(
            fs::read_to_string(f.ledger.root.join("anchor-0.txt")).unwrap(),
            "hidden caller edit"
        );
    }
}

#[test]
#[ignore = "subprocess control for an alternate index environment"]
fn alternate_index_observation_worker() {
    let root = PathBuf::from(std::env::var_os("MINERVA_OBSERVATION_TEST_ROOT").unwrap());
    let candidate = PathBuf::from(std::env::var_os("MINERVA_OBSERVATION_TEST_CANDIDATE").unwrap());
    let error = Continuation::capture(&root, &candidate).err().unwrap();
    assert!(error.contains("normal Git index"), "{error}");
}

#[test]
fn continuation_refuses_an_alternate_index_even_when_it_matches_the_saved_stage() {
    let f = RebaseFixture::new();
    let (candidate, _) = ready(&f);
    let alternate = f.session.join("alternate-index");
    fs::copy(f.ledger.root.join(".git/index"), &alternate).unwrap();
    fs::write(f.ledger.root.join("caller.txt"), "changed normal index").unwrap();
    git(&f.ledger.root, &["add", "caller.txt"]).unwrap();
    let before = f.state();
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "--ignored",
            "--exact",
            "ledger::reconcile::tests::sessions::continuation::alternate_index_observation_worker",
        ])
        .env("MINERVA_OBSERVATION_TEST_ROOT", &f.ledger.root)
        .env("MINERVA_OBSERVATION_TEST_CANDIDATE", &candidate)
        .env("GIT_INDEX_FILE", alternate)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    assert_eq!(f.state(), before);
}

#[test]
fn continuation_refuses_replacement_trees_and_parents_without_removing_them() {
    for change in ["tree", "parent"] {
        let f = RebaseFixture::new();
        let (candidate, continuation) = ready(&f);
        let original = revision(&f.ledger.root, "HEAD").unwrap();
        let tree = git(&f.ledger.root, &["rev-parse", "HEAD^{tree}"]).unwrap();
        let (replacement_tree, parent) = match change {
            "tree" => (
                git(&f.ledger.root, &["rev-parse", "source^{tree}"]).unwrap(),
                original.clone(),
            ),
            "parent" => (tree.clone(), f.second.clone()),
            _ => unreachable!(),
        };
        let replacement = git(
            &f.ledger.root,
            &[
                "commit-tree",
                replacement_tree.trim(),
                "-p",
                &parent,
                "-m",
                "replacement control",
            ],
        )
        .unwrap();
        git(&f.ledger.root, &["replace", &original, replacement.trim()]).unwrap();
        assert_eq!(revision(&f.ledger.root, "HEAD").unwrap(), original);
        let before = f.state();
        assert!(
            continuation
                .observe()
                .unwrap_err()
                .contains("replacement objects")
        );
        assert!(
            Continuation::capture(&f.ledger.root, &candidate)
                .err()
                .unwrap()
                .contains("replacement objects")
        );
        assert_eq!(
            git(&f.ledger.root, &["replace", "--list"]).unwrap().trim(),
            original
        );
        assert_eq!(f.state(), before);
    }
}

#[test]
fn continuation_refuses_grafted_and_newly_shallow_history() {
    for path in [".git/info/grafts", ".git/shallow"] {
        let f = RebaseFixture::new();
        let (candidate, continuation) = ready(&f);
        let contents = revision(&f.ledger.root, "HEAD").unwrap() + "\n";
        fs::write(f.ledger.root.join(path), &contents).unwrap();
        let before = f.state();
        assert!(continuation.observe().is_err());
        assert!(Continuation::capture(&f.ledger.root, &candidate).is_err());
        assert_eq!(f.state(), before);
        assert_eq!(
            fs::read_to_string(f.ledger.root.join(path)).unwrap(),
            contents
        );
    }
}

fn with_submodule() -> RebaseFixture {
    RebaseFixture::with_target_history(None, |ledger, _| {
        let submodule = ledger.root.join("sub");
        fs::create_dir(&submodule).unwrap();
        git(&submodule, &["init", "--quiet"]).unwrap();
        for (key, value) in [
            ("user.name", "Fixture"),
            ("user.email", "fixture@example.invalid"),
            ("commit.gpgsign", "false"),
            ("core.hooksPath", "/dev/null"),
        ] {
            git(&submodule, &["config", key, value]).unwrap();
        }
        fs::write(submodule.join("file.txt"), "original submodule contents").unwrap();
        RebaseFixture::commit(&submodule);
        fs::write(
            ledger.root.join(".gitmodules"),
            "[submodule \"sub\"]\n\tpath = sub\n\turl = ./sub\n",
        )
        .unwrap();
        git(&ledger.root, &["config", "diff.ignoreSubmodules", "all"]).unwrap();
        git(&ledger.root, &["config", "submodule.sub.ignore", "all"]).unwrap();
    })
}

#[test]
fn continuation_refuses_a_staged_submodule_change_hidden_by_git_configuration() {
    let f = with_submodule();
    ready(&f);
    assert!(f.continue_rebase().is_err());
    let (_, continuation) = ready(&f);
    f.continue_rebase().unwrap();
    let submodule = f.ledger.root.join("sub");
    fs::write(submodule.join("file.txt"), "new submodule contents").unwrap();
    RebaseFixture::commit(&submodule);
    git(&f.ledger.root, &["add", "sub"]).unwrap();
    assert!(
        git(&f.ledger.root, &["diff", "--cached", "--name-only"])
            .unwrap()
            .is_empty()
    );
    assert!(
        git(
            &f.ledger.root,
            &["diff", "--name-only", "--ignore-submodules=none"]
        )
        .unwrap()
        .is_empty()
    );
    let before = f.state();
    assert!(
        continuation
            .observe()
            .unwrap_err()
            .contains("staged changes remain")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn continuation_rechecks_saved_tree_gitlinks_even_when_git_ignores_submodules() {
    let f = with_submodule();
    let (candidate, _) = ready(&f);
    let submodule = f.ledger.root.join("sub");
    fs::write(submodule.join("file.txt"), "new submodule contents").unwrap();
    let child = RebaseFixture::commit(&submodule);
    let index = f.session.join("different-gitlink-index");
    fs::copy(f.ledger.root.join(".git/index"), &index).unwrap();
    let command = |args: &[&str]| {
        let output = Command::new("git")
            .arg("-C")
            .arg(&f.ledger.root)
            .env("GIT_INDEX_FILE", &index)
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    command(&[
        "update-index",
        "--cacheinfo",
        &format!("160000,{child},sub"),
    ]);
    let wrong_tree = command(&["write-tree"]);
    git(&submodule, &["checkout", "--quiet", "HEAD^1"]).unwrap();
    let record = fs::read_dir(f.ledger.root.join(".git/minerva-installations"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let receipt_path = record.join("staging/receipt.json");
    let mut receipt: Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    receipt["tree"] = Value::from(wrong_tree.trim());
    fs::write(&receipt_path, serde_json::to_string(&receipt).unwrap()).unwrap();
    let before = f.state();
    assert!(Continuation::capture(&f.ledger.root, &candidate).is_err());
    assert_eq!(f.state(), before);
}

#[test]
fn continuation_preserves_index_bytes_when_only_worktree_stat_information_changes() {
    let f = RebaseFixture::new();
    let candidate = f
        .prepare("candidate for read-only index observation")
        .unwrap();
    session::adopt(&f.ledger.root, &candidate).unwrap();
    session::staging::stage(&f.ledger.root, &candidate).unwrap();
    git(&f.ledger.root, &["config", "diff.autoRefreshIndex", "true"]).unwrap();
    let index = f.ledger.root.join(".git/index");
    let anchor = fs::File::options()
        .write(true)
        .open(f.ledger.root.join("anchor-0.txt"))
        .unwrap();
    let change_stat = |second| {
        anchor
            .set_times(
                fs::FileTimes::new()
                    .set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(second)),
            )
            .unwrap();
    };
    let original = fs::read(&index).unwrap();
    change_stat(1);
    let control = Command::new("git")
        .arg("-C")
        .arg(&f.ledger.root)
        .env("GIT_OPTIONAL_LOCKS", "1")
        .args(["diff", "--name-only"])
        .output()
        .unwrap();
    assert!(control.status.success());
    assert!(control.stdout.is_empty());
    assert!(
        fs::read(&index).unwrap() != original,
        "the control did not refresh stat metadata"
    );
    change_stat(2);
    let before = fs::read(&index).unwrap();
    let continuation = Continuation::capture(&f.ledger.root, &candidate).unwrap();
    assert!(
        fs::read(&index).unwrap() == before,
        "capture rewrote the live index"
    );
    change_stat(3);
    assert_eq!(continuation.observe().unwrap(), Progress::Pending);
    assert!(
        fs::read(&index).unwrap() == before,
        "observation rewrote the live index"
    );
}
