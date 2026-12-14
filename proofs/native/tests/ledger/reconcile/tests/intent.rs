use super::*;
use crate::ledger::reconcile::{git, revision as resolved_revision, tests::Fixture};
use std::ffi::OsStr;
use std::path::PathBuf;

struct Repository {
    fixture: Fixture,
    base: String,
    source: String,
    target: String,
}

impl Repository {
    fn new() -> Self {
        let fixture = Fixture::new();
        let root = &fixture.root;
        git(root, &["init", "--quiet", "--initial-branch=target"]).unwrap();
        for (key, value) in [
            ("user.name", "Fixture"),
            ("user.email", "fixture@example.invalid"),
            ("commit.gpgsign", "false"),
            ("core.hooksPath", "/dev/null"),
        ] {
            git(root, &["config", key, value]).unwrap();
        }
        let commit = |message| {
            git(root, &["commit", "--quiet", "--allow-empty", "-m", message]).unwrap();
            resolved_revision(root, "HEAD").unwrap()
        };
        let base = commit("base");
        git(root, &["branch", "source"]).unwrap();
        let target = commit("target");
        git(root, &["switch", "--quiet", "source"]).unwrap();
        let source = commit("source");
        git(root, &["switch", "--quiet", "target"]).unwrap();
        Self {
            fixture,
            base,
            source,
            target,
        }
    }

    fn capture(&self, base: Option<&str>) -> Result<Selection, Refusal> {
        Selection::capture(&self.fixture.root, base, "source", "HEAD")
    }

    fn object(&self, parents: &[&str], message: &str) -> String {
        let root = &self.fixture.root;
        let tree = git(root, &["rev-parse", "HEAD^{tree}"]).unwrap();
        let mut args = vec!["commit-tree", tree.trim()];
        for parent in parents {
            args.extend(["-p", parent]);
        }
        args.extend(["-m", message]);
        git(root, &args).unwrap().trim().to_owned()
    }

    fn state(&self) -> Vec<String> {
        let root = &self.fixture.root;
        vec![
            git(root, &["show-ref"]).unwrap(),
            git(root, &["ls-files", "--stage"]).unwrap(),
            git(root, &["status", "--porcelain=v1"]).unwrap(),
        ]
    }
}

#[test]
fn derives_unique_base_and_records_exact_declared_and_resolved_refs() {
    let f = Repository::new();
    let before = f.state();
    let selection = f.capture(None).unwrap();
    assert_eq!(selection.base(), f.base);
    assert_eq!(selection.source(), f.source);
    assert_eq!(selection.target(), f.target);
    assert_eq!(
        selection.provenance()["declared_refs"],
        serde_json::json!({"base": null, "source": "source", "target": "HEAD"})
    );
    assert_eq!(
        selection.provenance()["resolved_commits"],
        serde_json::json!({"base": f.base, "source": f.source, "target": f.target})
    );
    assert_eq!(
        selection.provenance()["base_selection"],
        "unique_git_merge_base"
    );
    assert_eq!(f.state(), before);
}

#[test]
fn refuses_no_common_ancestor_and_preserves_explicit_replay_selection() {
    let f = Repository::new();
    let unrelated = f.object(&[], "unrelated root");
    git(
        &f.fixture.root,
        &["update-ref", "refs/heads/source", &unrelated],
    )
    .unwrap();
    let before = f.state();
    assert_eq!(f.capture(None).unwrap_err(), Refusal::NoCommonAncestor);
    let explicit = f.capture(Some(&f.base)).unwrap();
    assert_eq!(explicit.base(), f.base);
    assert_eq!(explicit.provenance()["base_selection"], "explicit");
    assert_eq!(explicit.provenance()["declared_refs"]["base"], f.base);
    assert_eq!(f.state(), before);
}

#[test]
fn refuses_criss_cross_bases_without_guessing_and_accepts_declared_override() {
    let f = Repository::new();
    let a = f.object(&[&f.base], "a");
    let b = f.object(&[&f.base], "b");
    let source = f.object(&[&a, &b], "source merge");
    let target = f.object(&[&b, &a], "target merge");
    for (branch, tip) in [("source", source), ("target", target)] {
        git(
            &f.fixture.root,
            &["update-ref", &format!("refs/heads/{branch}"), &tip],
        )
        .unwrap();
    }
    let before = f.state();
    assert_eq!(f.capture(None).unwrap_err(), Refusal::AmbiguousBase(2));
    assert_eq!(f.capture(Some(&a)).unwrap().base(), a);
    assert_eq!(f.state(), before);
}

#[test]
fn refuses_incomplete_replacement_and_graft_history_without_touching_it() {
    for (path, bytes, expected) in [
        ("shallow", "base", Refusal::IncompleteHistory),
        ("replacement", "target", Refusal::ReplacementHistory),
        ("info/grafts", "base", Refusal::GraftedHistory),
    ] {
        let f = Repository::new();
        let path = if path == "replacement" {
            f.fixture.root.join(".git/refs/replace").join(&f.base)
        } else {
            f.fixture.root.join(".git").join(path)
        };
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let bytes = format!("{}\n", if bytes == "base" { &f.base } else { &f.target });
        fs::write(&path, &bytes).unwrap();
        assert_eq!(f.capture(None).unwrap_err(), expected);
        assert_eq!(fs::read_to_string(path).unwrap(), bytes);
    }
}

#[test]
#[ignore = "subprocess control for isolated Git history environment overrides"]
fn history_override_worker() {
    let root = PathBuf::from(std::env::var_os("MINERVA_SELECTION_TEST_ROOT").unwrap());
    let expected = match std::env::var("MINERVA_SELECTION_TEST_REFUSAL")
        .unwrap()
        .as_str()
    {
        "replacement" => Refusal::ReplacementHistory,
        "graft" => Refusal::GraftedHistory,
        other => panic!("unknown history override test case {other}"),
    };
    assert_eq!(
        Selection::capture(&root, None, "source", "HEAD").unwrap_err(),
        expected
    );
}

fn assert_history_override_refused(f: &Repository, key: &str, value: &OsStr, expected: &str) {
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "ledger::reconcile::intent::tests::history_override_worker",
            "--ignored",
            "--exact",
            "--nocapture",
        ])
        // Exercise Git's -C behavior with a process cwd outside the repository.
        .current_dir(f.fixture.root.parent().unwrap())
        .env_remove("GIT_REPLACE_REF_BASE")
        .env_remove("GIT_GRAFT_FILE")
        .env("MINERVA_SELECTION_TEST_ROOT", &f.fixture.root)
        .env("MINERVA_SELECTION_TEST_REFUSAL", expected)
        .env(key, value)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "history override subprocess failed: stdout {}; stderr {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn refuses_custom_replacement_namespace_without_changing_git_or_environment() {
    let f = Repository::new();
    let namespace = "refs/selection-test-replacements/";
    let replacement = f.fixture.root.join(".git").join(namespace).join(&f.base);
    fs::create_dir_all(replacement.parent().unwrap()).unwrap();
    let bytes = format!("{}\n", f.target);
    fs::write(&replacement, &bytes).unwrap();
    // The custom namespace must be inactive in the parent process.
    assert_eq!(f.capture(None).unwrap().base(), f.base);
    let before = f.state();
    assert_history_override_refused(
        &f,
        "GIT_REPLACE_REF_BASE",
        OsStr::new(namespace),
        "replacement",
    );
    assert_eq!(f.state(), before);
    assert_eq!(fs::read_to_string(replacement).unwrap(), bytes);
    assert_eq!(f.capture(None).unwrap().base(), f.base);
}

#[test]
fn refuses_absolute_and_relative_graft_overrides_without_changing_git_or_environment() {
    for absolute in [true, false] {
        let f = Repository::new();
        let relative = Path::new(".git/selection-test-grafts");
        let grafts = f.fixture.root.join(relative);
        let bytes = format!("{}\n", f.base);
        fs::write(&grafts, &bytes).unwrap();
        assert_eq!(f.capture(None).unwrap().base(), f.base);
        let before = f.state();
        assert_history_override_refused(
            &f,
            "GIT_GRAFT_FILE",
            if absolute {
                grafts.as_os_str()
            } else {
                relative.as_os_str()
            },
            "graft",
        );
        assert_eq!(f.state(), before);
        assert_eq!(fs::read_to_string(grafts).unwrap(), bytes);
        assert_eq!(f.capture(None).unwrap().base(), f.base);
    }
}

#[test]
#[cfg(unix)]
fn outer_environment_refuses_non_unicode_optional_revisions_before_git_or_publication() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt as _;

    let f = Fixture::new();
    for name in ["MINERVA_RECONCILE_BASE", "MINERVA_RECONCILE_TARGET"] {
        let destination = f.root.join(name);
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "ledger::reconcile::emit_candidate",
                "--ignored",
                "--exact",
                "--nocapture",
            ])
            .env_clear()
            // Git is unavailable: refusal must precede Git input selection.
            .env("PATH", "")
            .env("MINERVA_RECONCILE_SOURCE", "HEAD")
            .env("MINERVA_RECONCILE_OUT", &destination)
            .env(name, OsString::from_vec(b"revision-\xff".to_vec()))
            .output()
            .unwrap();
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(&format!("invalid {name}")), "{stderr}");
        assert!(
            stderr.contains("supplied revision is not Unicode"),
            "{stderr}"
        );
        assert!(
            !destination.exists(),
            "invalid {name} published a candidate"
        );
    }
}

#[test]
fn pins_source_ref_once_and_refuses_changed_head_on_recheck() {
    let f = Repository::new();
    let selection = f.capture(None).unwrap();
    git(
        &f.fixture.root,
        &["update-ref", "refs/heads/source", &f.base],
    )
    .unwrap();
    selection.recheck(&f.fixture.root).unwrap();
    assert_eq!(selection.source(), f.source);
    git(
        &f.fixture.root,
        &["update-ref", "refs/heads/target", &f.source],
    )
    .unwrap();
    assert_eq!(selection.recheck(&f.fixture.root), Err(Refusal::HeadMoved));
}

#[test]
fn refuses_wrong_target_invalid_refs_and_oversized_git_output() {
    let f = Repository::new();
    assert_eq!(
        Selection::capture(&f.fixture.root, None, "source", "source").unwrap_err(),
        Refusal::TargetIsNotHead
    );
    for source in ["--help", "missing-ref"] {
        assert!(matches!(
            Selection::capture(&f.fixture.root, None, source, "HEAD"),
            Err(Refusal::Query { .. })
        ));
    }
    let format = format!(
        "--format=format:{}",
        "x".repeat(MAX_QUERY_BYTES as usize + 1)
    );
    let oversized = query(&f.fixture.root, &["log", "-1", &format]);
    assert!(
        matches!(oversized, Err(Refusal::QueryLimit(_))),
        "{oversized:?}"
    );
}

#[test]
#[cfg(unix)]
#[ignore = "subprocess control for oversized Git query output"]
fn oversized_query_worker() {
    let root = PathBuf::from(std::env::var_os("MINERVA_QUERY_TEST_ROOT").unwrap());
    let output = query(&root, &["test-output"]);
    assert!(matches!(output, Err(Refusal::QueryLimit(_))), "{output:?}");
}

#[test]
#[cfg(unix)]
fn oversized_query_closes_pipes_before_waiting_for_either_output_order() {
    use std::os::unix::fs::PermissionsExt as _;
    use std::os::unix::process::CommandExt as _;
    use std::time::{Duration, Instant};

    let f = Fixture::new();
    let payload = f.root.join("payload");
    // Far above pipe capacity; the 4097-byte case cannot expose blocked writers.
    fs::write(&payload, vec![b'x'; 2 * 1024 * 1024]).unwrap();
    let bin = f.root.join("bin");
    fs::create_dir(&bin).unwrap();
    let producer = bin.join("git");
    fs::write(
        &producer,
        r#"#!/bin/sh
if [ "$MINERVA_QUERY_TEST_ORDER" = stdout-first ]; then
  /bin/cat "$MINERVA_QUERY_TEST_PAYLOAD"
  /bin/cat "$MINERVA_QUERY_TEST_PAYLOAD" >&2
else
  /bin/cat "$MINERVA_QUERY_TEST_PAYLOAD" >&2
  /bin/cat "$MINERVA_QUERY_TEST_PAYLOAD"
fi
"#,
    )
    .unwrap();
    fs::set_permissions(producer, fs::Permissions::from_mode(0o755)).unwrap();
    for order in ["stdout-first", "stderr-first"] {
        let mut worker = Command::new(std::env::current_exe().unwrap())
            .args([
                "ledger::reconcile::intent::tests::oversized_query_worker",
                "--ignored",
                "--exact",
            ])
            .env_clear()
            .env("PATH", &bin)
            .env("MINERVA_QUERY_TEST_ROOT", &f.root)
            .env("MINERVA_QUERY_TEST_PAYLOAD", &payload)
            .env("MINERVA_QUERY_TEST_ORDER", order)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .process_group(0)
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(10);
        let status = loop {
            if let Some(status) = worker.try_wait().unwrap() {
                break status;
            }
            if Instant::now() >= deadline {
                // Kill the isolated group so a blocked producer cannot outlive
                // the watchdog or retain pipes after the worker is reaped.
                let cleanup = Command::new("/bin/kill")
                    .args(["-KILL", "--", &format!("-{}", worker.id())])
                    .status();
                let _ = worker.kill();
                let _ = worker.wait();
                panic!("oversized {order} query exceeded its watchdog; cleanup: {cleanup:?}");
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        assert!(
            status.success(),
            "oversized {order} worker failed: {status}"
        );
    }
}

#[test]
fn unique_selection_requires_exact_commit_ids_and_one_result() {
    for length in [40, 64] {
        let id = "a".repeat(length);
        assert_eq!(unique_base(&format!("{id}\n")).unwrap().as_str(), id);
        assert_eq!(
            unique_base(&format!("{id}\n{id}\n")),
            Err(Refusal::AmbiguousBase(2))
        );
    }
    for raw in ["abc\n", " AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\n", "\n"] {
        assert_eq!(unique_base(raw), Err(Refusal::InvalidCommitId));
    }
    assert_eq!(unique_base(""), Err(Refusal::NoCommonAncestor));
}
