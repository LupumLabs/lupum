use super::*;
use session::install::{Point, adopt_with};
use std::os::unix::fs::PermissionsExt as _;

fn git_state(f: &RebaseFixture) -> Vec<String> {
    [
        vec!["rev-parse", "HEAD", "source", "dev"],
        vec!["ls-files", "--stage", "-z"],
        vec!["ls-files", "-v", "-z"],
    ]
    .iter()
    .map(|args| git(&f.ledger.root, args).unwrap())
    .collect()
}

fn marker(f: &RebaseFixture, candidate: &Path) -> PathBuf {
    f.ledger.root.join(".git").join(format!(
        "minerva-install-{}.lock",
        fingerprint(&serde_json::json!(fs::canonicalize(candidate).unwrap()))
    ))
}

fn installed(f: &RebaseFixture, candidate: &Path) {
    for (name, path) in [("claims.json", LEDGER), ("history.pin", CHECKPOINT)] {
        assert_eq!(
            fs::read(f.ledger.root.join(path)).unwrap(),
            fs::read(candidate.join(name)).unwrap()
        );
    }
    assert!(!f.ledger.root.join(".git/index.lock").exists());
    for name in ["claims.json", "history.pin"] {
        let record = journal(f, candidate);
        assert_eq!(
            fs::read(record.join(format!("previous-{name}"))).unwrap(),
            fs::read(candidate.join(format!("worktree-{name}"))).unwrap()
        );
        assert!(!record.join(format!("next-{name}")).exists());
    }
    for directory in [
        f.ledger.root.join(".git"),
        f.ledger.root.join(Path::new(LEDGER).parent().unwrap()),
    ] {
        assert!(fs::read_dir(directory).unwrap().all(|entry| {
            !entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .contains("minerva-install-")
        }));
    }
}

#[test]
fn adoption_installs_exact_bytes_preserves_permissions_and_leaves_git_to_the_caller() {
    let f = RebaseFixture::new();
    for path in [LEDGER, CHECKPOINT] {
        fs::set_permissions(f.ledger.root.join(path), fs::Permissions::from_mode(0o640)).unwrap();
    }
    let first = f.prepare("first integration evidence reviewed").unwrap();
    let before = git_state(&f);
    session::adopt(&f.ledger.root, &first).unwrap();
    installed(&f, &first);
    assert_eq!(git_state(&f), before);
    session::adopt(&f.ledger.root, &first).unwrap();
    installed(&f, &first);
    for path in [LEDGER, CHECKPOINT] {
        assert_eq!(
            fs::metadata(f.ledger.root.join(path))
                .unwrap()
                .permissions()
                .mode()
                & 0o7777,
            0o640
        );
    }
    assert!(f.continue_rebase().is_err());
    let second = f.prepare("second integration evidence reviewed").unwrap();
    let before = git_state(&f);
    session::adopt(&f.ledger.root, &second).unwrap();
    installed(&f, &second);
    assert_eq!(git_state(&f), before);
    f.continue_rebase().unwrap();
    assert!(session::adopt(&f.ledger.root, &second).is_err());
}

#[test]
fn adoption_refuses_drafts_and_changed_git_or_worktree_inputs() {
    for change in [
        "draft",
        "ledger",
        "checkpoint",
        "nonledger",
        "index",
        "plan",
        "mode",
    ] {
        let f = RebaseFixture::new();
        let candidate = f
            .prepare(if change == "draft" {
                PLACEHOLDER
            } else {
                "reviewed candidate"
            })
            .unwrap();
        match change {
            "ledger" => fs::write(f.ledger.root.join(LEDGER), "caller ledger edit").unwrap(),
            "checkpoint" => {
                fs::write(f.ledger.root.join(CHECKPOINT), "caller checkpoint edit").unwrap()
            }
            "nonledger" => {
                fs::write(f.ledger.root.join("anchor-0.txt"), "anchor caller edit").unwrap()
            }
            "index" => {
                git(&f.ledger.root, &["add", LEDGER]).unwrap();
            }
            "plan" => {
                let path = f.ledger.root.join(".git/rebase-merge/git-rebase-todo");
                fs::write(path, "break\n").unwrap();
            }
            "mode" => fs::set_permissions(
                f.ledger.root.join(LEDGER),
                fs::Permissions::from_mode(0o600),
            )
            .unwrap(),
            "draft" => (),
            _ => unreachable!(),
        }
        let before = f.state();
        assert!(
            session::adopt(&f.ledger.root, &candidate).is_err(),
            "{change}"
        );
        assert_eq!(f.state(), before, "{change}");
        assert!(!f.ledger.root.join(".git/index.lock").exists());
    }
}

#[test]
fn adoption_rechecks_live_anchors_hidden_from_git_diff() {
    let f = RebaseFixture::new();
    git(
        &f.ledger.root,
        &["update-index", "--assume-unchanged", "anchor-0.txt"],
    )
    .unwrap();
    let candidate = f.prepare("reviewed anchor before hidden edit").unwrap();
    let diff = git(&f.ledger.root, &["diff", "HEAD", "--", "anchor-0.txt"]).unwrap();
    fs::write(
        f.ledger.root.join("anchor-0.txt"),
        "anchor changed behind Git's cache",
    )
    .unwrap();
    assert_eq!(
        git(&f.ledger.root, &["diff", "HEAD", "--", "anchor-0.txt"]).unwrap(),
        diff
    );
    let before = f.state();
    assert!(
        session::adopt(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("differs from current reconciliation")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn adoption_refuses_a_self_consistent_bundle_that_does_not_reproduce() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed original candidate").unwrap();
    let claims = candidate.join("claims.json");
    fs::write(
        &claims,
        format!("\n{}", fs::read_to_string(&claims).unwrap()),
    )
    .unwrap();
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
    let before = f.state();
    assert!(
        session::adopt(&f.ledger.root, &renamed)
            .unwrap_err()
            .contains("differs from current reconciliation")
    );
    assert_eq!(f.state(), before);
}

#[test]
fn adoption_preserves_a_foreign_git_lock() {
    for contents in [
        b"another Git operation owns this".as_slice(),
        &[0xff, 0x00, 0xfe],
    ] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed candidate").unwrap();
        let lock = f.ledger.root.join(".git/index.lock");
        fs::write(&lock, contents).unwrap();
        let before = f.state();
        assert!(
            session::adopt(&f.ledger.root, &candidate)
                .unwrap_err()
                .contains("another operation")
        );
        assert_eq!(fs::read(lock).unwrap(), contents);
        assert_eq!(f.state(), before);
    }
}

fn scratch(f: &RebaseFixture, candidate: &Path, name: &str) -> PathBuf {
    journal(f, candidate).join(format!("next-{name}"))
}

fn journal(f: &RebaseFixture, candidate: &Path) -> PathBuf {
    f.ledger
        .root
        .join(".git/minerva-installations")
        .join(fingerprint(&serde_json::json!(
            fs::canonicalize(candidate).unwrap()
        )))
}

#[test]
fn adoption_refuses_changed_scratch_without_installing_it() {
    for name in ["claims.json", "history.pin"] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed candidate").unwrap();
        let before_ledger = fs::read(f.ledger.root.join(LEDGER)).unwrap();
        let result = adopt_with(&f.ledger.root, &candidate, |point| {
            if point == Point::Staged {
                fs::write(scratch(&f, &candidate, name), "unrelated caller data").unwrap();
            }
            Ok(())
        });
        assert!(result.unwrap_err().contains("scratch changed"));
        assert_eq!(fs::read(f.ledger.root.join(LEDGER)).unwrap(), before_ledger);
        assert_eq!(
            fs::read_to_string(scratch(&f, &candidate, name)).unwrap(),
            "unrelated caller data"
        );
        assert!(!f.ledger.root.join(".git/index.lock").exists());
    }
}

#[test]
fn adoption_preserves_scratch_replaced_after_publication() {
    for (point, name) in [
        (Point::LedgerPublished, "claims.json"),
        (Point::CheckpointPublished, "history.pin"),
    ] {
        for matching_bytes in [false, true] {
            let f = RebaseFixture::new();
            let candidate = f.prepare("reviewed candidate").unwrap();
            let before = git_state(&f);
            let contents = if matching_bytes {
                fs::read(candidate.join(name)).unwrap()
            } else {
                b"caller replacement".to_vec()
            };
            let result = adopt_with(&f.ledger.root, &candidate, |observed| {
                if observed == point {
                    let replacement = f.ledger.root.join("caller-replacement");
                    fs::write(&replacement, &contents).unwrap();
                    fs::rename(replacement, scratch(&f, &candidate, name)).unwrap();
                }
                Ok(())
            });
            assert!(result.unwrap_err().contains("published scratch"));
            assert_eq!(fs::read(scratch(&f, &candidate, name)).unwrap(), contents);
            assert_eq!(git_state(&f), before);
            assert!(!f.ledger.root.join(".git/index.lock").exists());
        }
    }
}

fn killed_installation(f: &RebaseFixture, candidate: &Path, point: &str) {
    let status = Command::new(std::env::current_exe().unwrap())
        .args([
            "--ignored",
            "--exact",
            "ledger::reconcile::tests::sessions::adoption::interrupted_installation_worker",
        ])
        .env("MINERVA_INSTALL_TEST_ROOT", &f.ledger.root)
        .env("MINERVA_INSTALL_TEST_CANDIDATE", candidate)
        .env("MINERVA_INSTALL_TEST_POINT", point)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(77));
    assert!(f.ledger.root.join(".git/index.lock").is_file());
}

#[test]
#[ignore = "subprocess crash control for installation recovery"]
fn interrupted_installation_worker() {
    let root = PathBuf::from(std::env::var_os("MINERVA_INSTALL_TEST_ROOT").unwrap());
    let candidate = PathBuf::from(std::env::var_os("MINERVA_INSTALL_TEST_CANDIDATE").unwrap());
    let requested = std::env::var("MINERVA_INSTALL_TEST_POINT").unwrap();
    adopt_with(&root, &candidate, |point| {
        if format!("{point:?}") == requested {
            std::process::exit(77);
        }
        Ok(())
    })
    .unwrap();
    panic!("crash control did not reach its requested point");
}

#[test]
fn adoption_recovers_after_process_death_at_each_publication_boundary() {
    for point in [
        "Locked",
        "Staged",
        "LedgerCaptured",
        "LedgerPublished",
        "Ledger",
        "CheckpointCaptured",
        "CheckpointPublished",
        "Checkpoint",
    ] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed recoverable candidate").unwrap();
        let before = git_state(&f);
        killed_installation(&f, &candidate, point);
        assert_eq!(git_state(&f), before);
        session::adopt(&f.ledger.root, &candidate).unwrap();
        installed(&f, &candidate);
        assert_eq!(git_state(&f), before);
    }
}

#[test]
fn adoption_recovers_partial_scratch_and_preserves_edits_after_interruption() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed recoverable candidate").unwrap();
    killed_installation(&f, &candidate, "Staged");
    fs::write(scratch(&f, &candidate, "claims.json"), "").unwrap();
    session::adopt(&f.ledger.root, &candidate).unwrap();
    installed(&f, &candidate);

    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed recoverable candidate").unwrap();
    killed_installation(&f, &candidate, "Ledger");
    fs::write(
        f.ledger.root.join(CHECKPOINT),
        "caller edit after process death",
    )
    .unwrap();
    let before = f.state();
    assert!(session::adopt(&f.ledger.root, &candidate).is_err());
    assert_eq!(f.state(), before);
    assert!(!f.ledger.root.join(".git/index.lock").exists());
}

#[test]
fn adoption_recovers_incomplete_utf8_in_marker_and_identity() {
    for interrupted in ["marker", "identity"] {
        let mut f = RebaseFixture::new();
        f.session = f.ledger.root.with_extension("sessión");
        let candidate = f.prepare("reviewed Unicode session path").unwrap();
        let before = git_state(&f);
        killed_installation(&f, &candidate, "Staged");
        let path = match interrupted {
            "marker" => {
                fs::remove_file(f.ledger.root.join(".git/index.lock")).unwrap();
                marker(&f, &candidate)
            }
            "identity" => {
                let record = journal(&f, &candidate);
                for name in ["claims.json", "history.pin"] {
                    fs::remove_file(scratch(&f, &candidate, name)).unwrap();
                }
                let pending = record.join(".identity");
                fs::rename(record.join("candidate.json"), &pending).unwrap();
                pending
            }
            _ => unreachable!(),
        };
        let bytes = fs::read(&path).unwrap();
        let end = bytes.iter().position(|byte| !byte.is_ascii()).unwrap() + 1;
        let prefix = &bytes[..end];
        assert!(std::str::from_utf8(prefix).is_err());
        fs::write(path, prefix).unwrap();
        session::adopt(&f.ledger.root, &candidate).unwrap();
        installed(&f, &candidate);
        assert_eq!(git_state(&f), before, "{interrupted}");
    }
}

#[test]
fn another_candidate_cannot_reclaim_an_interrupted_installations_lock() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("first reviewed candidate").unwrap();
    let alternate = f.prepare("second reviewed candidate").unwrap();
    killed_installation(&f, &candidate, "Ledger");
    let lock = f.ledger.root.join(".git/index.lock");
    let lock_before = fs::read(&lock).unwrap();
    let before = f.state();
    assert!(
        session::adopt(&f.ledger.root, &alternate)
            .unwrap_err()
            .contains("another operation")
    );
    assert_eq!(fs::read(lock).unwrap(), lock_before);
    assert_eq!(f.state(), before);
    session::adopt(&f.ledger.root, &candidate).unwrap();
    installed(&f, &candidate);
}

#[test]
fn adoption_recovers_an_interrupted_marker_write_before_lock_publication() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed candidate").unwrap();
    fs::write(marker(&f, &candidate), "{").unwrap();
    session::adopt(&f.ledger.root, &candidate).unwrap();
    installed(&f, &candidate);
}

#[test]
fn a_marker_without_its_index_lock_does_not_block_the_same_bundle_in_another_session() {
    let f = RebaseFixture::new();
    let other = Fixture::new();
    let rationale = "reviewed candidate in independent sessions";
    let candidate = f.prepare(rationale).unwrap();
    let alternate =
        session::prepare(&f.ledger.root, &other.root.join("session"), rationale).unwrap();
    assert_eq!(candidate.file_name(), alternate.file_name());
    let before = git_state(&f);
    killed_installation(&f, &candidate, "Staged");
    fs::remove_file(f.ledger.root.join(".git/index.lock")).unwrap();
    let leftover = fs::read_dir(f.ledger.root.join(".git"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| {
            path.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("minerva-install-")
        })
        .unwrap();
    let original_marker = fs::read(&leftover).unwrap();
    session::adopt(&f.ledger.root, &alternate).unwrap();
    for (name, path) in [("claims.json", LEDGER), ("history.pin", CHECKPOINT)] {
        assert_eq!(
            fs::read(f.ledger.root.join(path)).unwrap(),
            fs::read(alternate.join(name)).unwrap()
        );
    }
    assert_eq!(git_state(&f), before);
    assert_eq!(fs::read(leftover).unwrap(), original_marker);
    assert!(!f.ledger.root.join(".git/index.lock").exists());
    assert!(!marker(&f, &alternate).exists());
}

#[test]
fn adoption_refuses_linked_scratch_without_adding_an_alias_to_the_ledger() {
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed candidate").unwrap();
    let external = f.ledger.root.join("caller-data.json");
    fs::copy(candidate.join("claims.json"), &external).unwrap();
    let before = fs::read(&external).unwrap();
    let before_ledger = fs::read(f.ledger.root.join(LEDGER)).unwrap();
    assert!(
        adopt_with(&f.ledger.root, &candidate, |point| {
            if point == Point::Locked {
                Err("interrupt before staging".to_owned())
            } else {
                Ok(())
            }
        })
        .is_err()
    );
    fs::hard_link(&external, scratch(&f, &candidate, "claims.json")).unwrap();
    assert!(
        session::adopt(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("shared installation scratch")
    );
    assert_eq!(fs::read(external).unwrap(), before);
    assert_eq!(fs::read(f.ledger.root.join(LEDGER)).unwrap(), before_ledger);
    assert!(!f.ledger.root.join(".git/index.lock").exists());
}

#[test]
fn adoption_refuses_linked_destinations_and_legacy_session_format() {
    for target in [LEDGER, CHECKPOINT] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed candidate").unwrap();
        let external = f.ledger.root.join("anchor-0.txt");
        let before = fs::read(&external).unwrap();
        fs::remove_file(f.ledger.root.join(target)).unwrap();
        std::os::unix::fs::symlink(&external, f.ledger.root.join(target)).unwrap();
        assert!(session::adopt(&f.ledger.root, &candidate).is_err());
        assert_eq!(fs::read(external).unwrap(), before);
    }
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed candidate").unwrap();
    let manifest = f.session.join("session.json");
    let mut saved: Value = serde_json::from_str(&fs::read_to_string(&manifest).unwrap()).unwrap();
    saved["schema"] = Value::from(1);
    fs::write(manifest, encoded(&saved)).unwrap();
    assert!(
        session::adopt(&f.ledger.root, &candidate)
            .unwrap_err()
            .contains("unsupported session format")
    );
}

#[test]
fn editor_saves_racing_capture_or_publication_are_preserved_and_refused() {
    for (point, name, path, captured_save) in [
        (Point::BeforeLedgerCapture, "claims.json", LEDGER, true),
        (Point::BeforeLedgerPublish, "claims.json", LEDGER, false),
        (
            Point::BeforeCheckpointCapture,
            "history.pin",
            CHECKPOINT,
            true,
        ),
        (
            Point::BeforeCheckpointPublish,
            "history.pin",
            CHECKPOINT,
            false,
        ),
    ] {
        let f = RebaseFixture::new();
        let candidate = f.prepare("reviewed before concurrent save").unwrap();
        let before = git_state(&f);
        let result = adopt_with(&f.ledger.root, &candidate, |observed| {
            if observed == point {
                fs::write(f.ledger.root.join(path), "concurrent editor save").unwrap();
            }
            Ok(())
        });
        assert!(result.is_err(), "{point:?}");
        assert_eq!(
            fs::read_to_string(f.ledger.root.join(path)).unwrap(),
            "concurrent editor save"
        );
        let retained = fs::read(journal(&f, &candidate).join(format!("previous-{name}"))).unwrap();
        let expected = if captured_save {
            b"concurrent editor save".to_vec()
        } else {
            fs::read(candidate.join(format!("worktree-{name}"))).unwrap()
        };
        assert_eq!(retained, expected);
        assert_eq!(git_state(&f), before);
        assert!(!f.ledger.root.join(".git/index.lock").exists());
    }
}

#[test]
fn an_editor_write_through_an_open_descriptor_is_retained_after_capture() {
    use std::io::Write as _;
    let f = RebaseFixture::new();
    let candidate = f.prepare("reviewed before descriptor write").unwrap();
    let mut editor = fs::OpenOptions::new()
        .write(true)
        .open(f.ledger.root.join(LEDGER))
        .unwrap();
    let result = adopt_with(&f.ledger.root, &candidate, |point| {
        if point == Point::BeforeLedgerPublish {
            editor.set_len(0).unwrap();
            editor
                .write_all(b"editor writes the captured inode")
                .unwrap();
            editor.sync_all().unwrap();
        }
        Ok(())
    });
    assert!(result.unwrap_err().contains("concurrent save preserved"));
    let retained = journal(&f, &candidate).join("previous-claims.json");
    assert_eq!(
        fs::read_to_string(&retained).unwrap(),
        "editor writes the captured inode"
    );
    editor.write_all(b" after refusal").unwrap();
    editor.sync_all().unwrap();
    assert_eq!(
        fs::read_to_string(retained).unwrap(),
        "editor writes the captured inode after refusal"
    );
    assert!(!f.ledger.root.join(".git/index.lock").exists());
}
