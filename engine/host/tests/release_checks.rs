//! What the real `lupum ci-audit` says about files and folders, and how it exits.

use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

/// A folder of its own for a test, which goes away with it.
struct Folder(PathBuf);

impl Folder {
    fn with(name: &str, files: &[(&str, &str)]) -> Self {
        let now = std::time::SystemTime::UNIX_EPOCH.elapsed().unwrap();
        let name = format!(
            "lupum-checks-{name}-{}-{}",
            std::process::id(),
            now.as_nanos()
        );
        let dir = std::env::temp_dir().join(name);
        fs::create_dir(&dir).unwrap();
        for (path, content) in files {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, content).unwrap();
        }
        Self(dir)
    }

    fn audit(&self, args: &[impl AsRef<OsStr>]) -> Output {
        let mut command = Command::new(env!("CARGO_BIN_EXE_lupum"));
        command.arg("ci-audit").args(args).current_dir(&self.0);
        command.output().unwrap()
    }

    /// The report with `/` in every path, and the exit code of a gate.
    fn report(&self, paths: &[&str]) -> (Value, i32) {
        let out = self.audit(&[paths, &["--fail-on-error"]].concat());
        assert_eq!(String::from_utf8_lossy(&out.stderr), "");
        let report = String::from_utf8(out.stdout).unwrap().replace(r"\\", "/");
        let report = serde_json::from_str(&report).unwrap();
        (report, out.status.code().unwrap())
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Where each finding is, and what rule it breaks.
fn found(report: &Value) -> Vec<(&str, &str, Option<u64>)> {
    let findings = report["findings"].as_array().unwrap().iter();
    findings
        .map(|it| {
            let (path, rule) = (it["path"].as_str(), it["rule_id"].as_str());
            (path.unwrap(), rule.unwrap(), it["line"].as_u64())
        })
        .collect()
}

const HOLE: &str = "theorem a : True := by\n  sorry\n";

#[test]
fn a_folder_is_audited_however_deep_its_files_are() {
    let folder = Folder::with(
        "folder",
        &[
            ("a.rs", "fn a() {}\n"),
            ("b/c/Proof.lean", HOLE),
            ("b/Cargo.toml", "[package]\nlicense = \"GPL-3.0-only\"\n"),
            ("b/web/package.json", "{\"license\": \"AGPL-3.0-only\"}"),
            ("b/web/old-package.json", "{\"license\": \"AGPL-3.0-only\"}"),
            ("b/d.RS", "fn a() {\n    todo!()\n}\n"),
            ("b/.lean", HOLE),
            ("b/.rs", "unsafe fn a() {}\n"),
            ("empty.rs", ""),
            // Not read, as nothing here is about them.
            ("b/notes.txt", HOLE),
        ],
    );
    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    assert_eq!(report["verdict"], "fail");
    assert_eq!(report["checked_files"], 9);
    let expected = [
        ("./b/Cargo.toml", "license.copyleft_detected", Some(2)),
        ("./b/.lean", "lean.sorry_hole", Some(2)),
        ("./b/.rs", "rust.unsafe_code", Some(1)),
        ("./b/c/Proof.lean", "lean.sorry_hole", Some(2)),
        (
            "./b/web/old-package.json",
            "license.copyleft_detected",
            Some(1),
        ),
        ("./b/web/package.json", "license.copyleft_detected", Some(1)),
        ("./b/d.RS", "rust.unfinished_macro", Some(2)),
    ];
    let mut found = found(&report);
    found.sort_unstable();
    let mut expected = expected.to_vec();
    expected.sort_unstable();
    assert_eq!(found, expected);

    // Without the option it only reports.
    assert_eq!(folder.audit(&["."]).status.code(), Some(0));
    let (report, code) = folder.report(&["a.rs", "empty.rs"]);
    assert_eq!((&report["verdict"], code), (&json!("pass"), 0));
    // What is named is read whatever it is called.
    let (report, code) = folder.report(&["b/notes.txt", "a.rs"]);
    assert_eq!((report["checked_files"].as_u64(), code), (Some(2), 3));
    let hole = ("b/notes.txt", "lean.sorry_hole", Some(2));
    assert_eq!(crate::found(&report), [hole]);
}

#[test]
fn only_what_a_tool_has_made_is_left_out() {
    let folder = Folder::with(
        "left-out",
        &[
            ("a.rs", "fn a() {}\n"),
            (".git/a.rs", "unsafe"),
            ("b/.lake/a.lean", HOLE),
            (
                "b/node_modules/c/package.json",
                "{\"license\": \"GPL-3.0-only\"}",
            ),
            (
                "target/CACHEDIR.TAG",
                "Signature: 8a477f597d28d172789f06886806bc55",
            ),
            ("target/a.rs", "unsafe"),
            ("src/target/a.lean", HOLE),
            // Cargo has not marked these.
            ("c/target/CACHEDIR.TAG", ""),
            ("c/target/a.lean", HOLE),
            (
                "d/target/CACHEDIR.TAG",
                "Signature: 8a477f597d28d172789f06886806bc56\n",
            ),
            ("d/target/a.lean", HOLE),
            ("e/target/CACHEDIR.TAG/a.lean", HOLE),
        ],
    );
    // It can also be on another disk.
    #[cfg(unix)]
    std::os::unix::fs::symlink("b/node_modules", folder.0.join("node_modules")).unwrap();
    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    let expected = [
        "./c/target/a.lean",
        "./d/target/a.lean",
        "./e/target/CACHEDIR.TAG/a.lean",
        "./src/target/a.lean",
    ];
    assert_eq!(
        found(&report),
        expected.map(|path| (path, "lean.sorry_hole", Some(2)))
    );
    let mut left_out = vec!["./.git", "./b/.lake", "./b/node_modules", "./target"];
    if cfg!(unix) {
        left_out.insert(3, "./node_modules");
    }
    assert_eq!(report["left_out"], json!(left_out));
    // It is not, if it is asked for.
    assert_eq!(found(&folder.report(&["b/.lake"]).0).len(), 1);
}

#[cfg(unix)]
#[test]
fn a_linked_cache_tag_or_target_folder_does_not_hide_code() {
    let external = Folder::with(
        "ext-cache",
        &[(
            "CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55",
        )],
    );
    // A real `target` directory with a symlinked `CACHEDIR.TAG` must still be audited.
    let linked_tag = Folder::with(
        "linked-tag",
        &[
            ("a.rs", "fn a() {}\n"),
            ("target/bad.rs", "unsafe fn f() {}\n"),
        ],
    );
    std::os::unix::fs::symlink(
        external.0.join("CACHEDIR.TAG"),
        linked_tag.0.join("target/CACHEDIR.TAG"),
    )
    .unwrap();
    let (report, code) = linked_tag.report(&["."]);
    assert_eq!(code, 3);
    assert_eq!(
        found(&report),
        [("./target/bad.rs", "rust.unsafe_code", Some(1))]
    );
    assert_eq!(report["left_out"], json!([]));

    // A `target` symlink pointing outside the requested paths must be reported unread, not excluded.
    let linked_dir = Folder::with("linked-target-dir", &[("a.rs", "fn a() {}\n")]);
    std::os::unix::fs::symlink(&external.0, linked_dir.0.join("target")).unwrap();
    let (report, code) = linked_dir.report(&["."]);
    assert_eq!(code, 3);
    assert_eq!(found(&report), [("./target", "check.unread", None)]);
    assert_eq!(report["left_out"], json!([]));
}

#[test]
fn what_cannot_be_read_does_not_pass() {
    let long = "// a line\n".repeat(60_000);
    let folder = Folder::with(
        "unread",
        &[
            ("a.rs", "fn a() {}\n"),
            ("long.rs", &long),
            ("c/package.json", ""),
            ("d/package.json", " \n"),
        ],
    );
    fs::write(folder.0.join("odd.rs"), b"fn a() {} // \xff\n").unwrap();
    let mut unread = vec![
        "./c/package.json",
        "./d/package.json",
        "./long.rs",
        "./odd.rs",
    ];
    if cfg!(unix) {
        unread.extend(["./b/c", "./b/gone.rs", "./b/loop", "./b/pipe.rs"]);
    }
    unread.sort_unstable();
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        fs::create_dir(folder.0.join("b")).unwrap();
        symlink("../c", folder.0.join("b/c")).unwrap();
        symlink("..", folder.0.join("b/up")).unwrap();
        symlink("nowhere", folder.0.join("b/gone.rs")).unwrap();
        symlink("nowhere", folder.0.join("b/gone")).unwrap();
        symlink("loop", folder.0.join("b/loop")).unwrap();
        symlink("../a.rs", folder.0.join("b/a.rs")).unwrap();
        let made = Command::new("mkfifo")
            .arg(folder.0.join("b/pipe.rs"))
            .status();
        assert!(made.unwrap().success());
    }
    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    let mut found = found(&report);
    found.sort_unstable();
    let expected: Vec<_> = unread
        .iter()
        .map(|&path| (path, "check.unread", None))
        .collect();
    assert_eq!(found, expected);
    assert_eq!(report["checked_files"], if cfg!(unix) { 2 } else { 1 });
    let (report, code) = folder.report(&["a.rs", "c/package.json"]);
    assert_eq!((crate::found(&report).len(), code), (1, 3));
    // What a link leads to is audited if it is named, whether by that link or not.
    #[cfg(unix)]
    for paths in [&[".", "b/c"], &[".", "c"]] {
        let (report, _) = folder.report(paths);
        let found = crate::found(&report);
        assert!(found.iter().all(|it| it.0 != "./b/c"), "{found:?}");
        let c = format!("{}/package.json", paths[1]);
        assert!(found.contains(&(&*c, "check.unread", None)), "{found:?}");
    }
    #[cfg(unix)]
    for paths in [["a.rs", "a.rs/"], ["a.rs/", "a.rs"]] {
        let (report, code) = folder.report(&paths);
        let unread = ("a.rs/", "check.unread", None);
        assert_eq!((crate::found(&report), code), (vec![unread], 3));
    }
    let (report, _) = folder.report(&["a.rs", "a.rs", "./a.rs"]);
    assert_eq!(report["checked_files"], 2);
    let (report, code) = folder.report(&["a.rs", "nowhere.rs"]);
    let nowhere = ("nowhere.rs", "check.unread", None);
    assert_eq!((crate::found(&report), code), (vec![nowhere], 3));
    assert_eq!(report["checked_files"], 1);
}

#[cfg(unix)]
#[test]
fn a_dangling_link_with_its_parent_folder_is_reported_once() {
    let folder = Folder::with("dangling-dup", &[("src/ok.rs", "fn ok() {}\n")]);
    std::os::unix::fs::symlink("nowhere", folder.0.join("src/gone.rs")).unwrap();
    for paths in [["src", "src/gone.rs"], ["src/gone.rs", "src"]] {
        let (report, code) = folder.report(&paths);
        assert_eq!(code, 3, "{paths:?}");
        assert_eq!(report["checked_files"], 1, "{paths:?}");
        assert_eq!(
            found(&report),
            [("src/gone.rs", "check.unread", None)],
            "{paths:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_link_does_not_lead_out_of_the_paths() {
    let other = Folder::with("other", &[("a.rs", "unsafe fn a() {}\n")]);
    let folder = Folder::with("linked", &[("a.rs", ""), ("b/c.txt", "unsafe fn c() {}\n")]);
    let there = other.0.join("a.rs");
    std::os::unix::fs::symlink(&there, folder.0.join("a_link.rs")).unwrap();
    std::os::unix::fs::symlink("b/c.txt", folder.0.join("c_link.rs")).unwrap();
    let inside = ("./c_link.rs", "rust.unsafe_code", Some(1));
    let (report, code) = folder.report(&["."]);
    let outside = ("./a_link.rs", "check.unread", None);
    assert_eq!((found(&report), code), (vec![outside, inside], 3));
    assert_eq!(report["checked_files"], 2);
    // It does not if the file, or the folder that it is in, is one of them.
    let (there, other) = (there.to_str().unwrap(), other.0.to_str().unwrap());
    let outside = ("./a_link.rs", "rust.unsafe_code", Some(1));
    for path in [there, other, "a_link.rs"] {
        let (report, _) = folder.report(&[".", path]);
        let found = found(&report);
        assert!(
            found.contains(&outside) && found.contains(&inside),
            "{path}: {found:?}"
        );
        assert!(
            found.iter().all(|it| it.1 != "check.unread"),
            "{path}: {found:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_name_that_is_not_in_utf8_stops_nothing() {
    let folder = Folder::with("name", &[("a.rs", "unsafe fn a() {}\n")]);
    let name: &OsStr = std::os::unix::ffi::OsStrExt::from_bytes(b"\xff.rs");
    // Not every system lets a file have it.
    let is_there = fs::write(folder.0.join(name), "unsafe fn b() {}\n").is_ok();
    let rule = if is_there {
        "rust.unsafe_code"
    } else {
        "check.unread"
    };
    let line = is_there.then_some(1);
    let out = folder.audit(&["--fail-on-error".as_ref(), "a.rs".as_ref(), name]);
    assert_eq!(out.status.code(), Some(3));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let expected = [
        ("a.rs", "rust.unsafe_code", Some(1)),
        ("\u{fffd}.rs", rule, line),
    ];
    assert_eq!(found(&report), expected);
    // Others take only text, but say so.
    let out = folder.audit(&[name]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("UTF-8"));
}

#[test]
fn a_gate_that_checked_nothing_does_not_pass() {
    let folder = Folder::with("nothing", &[("a/notes.txt", "a")]);
    for args in [&["a"][..], &["b"], &["a", "--help"], &["--fail-on-error"]] {
        let out = folder.audit(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(!out.stderr.is_empty(), "{args:?}");
    }
    // It says what it could not read.
    let out = folder.audit(&["a", "b", "--fail-on-error"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!out.stderr.is_empty());
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(found(&report), [("b", "check.unread", None)]);
    let help = folder.audit(&["--help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("--fail-on-error"));
}

#[test]
fn a_summary_has_a_line_for_each_finding_and_no_secret() {
    let key = "AKIAIOSFODNN7EXAMPLE";
    let name = format!("{key}/a.lean");
    let folder = Folder::with(
        "summary",
        &[
            (&name, HOLE),
            ("package.json", "{\"dependencies\": {\"a\": \"*\"}}"),
        ],
    );
    let out = folder.audit(&[".", "--format", "summary"]);
    let text = String::from_utf8(out.stdout).unwrap().replace('\\', "/");
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines.len(), 3, "{text}");
    assert!(
        lines[0].starts_with("blocker: ./") && lines[0].contains("a.lean:2: lean.sorry_hole: ")
    );
    assert!(
        lines[1].starts_with("warning: ./package.json:1: "),
        "{text}"
    );
    assert_eq!(
        lines[2],
        "2 files checked, 1 blockers, 1 warnings, 0 folders left out"
    );
    assert!(!text.contains(key), "{text}");
}

#[test]
fn a_warning_does_not_fail_and_all_of_them_count() {
    let folder = Folder::with("warnings", &[("a.rs", &"todo!()\n".repeat(10_001))]);
    let (report, code) = folder.report(&["."]);
    assert_eq!(
        (&report["verdict"], code),
        (&json!("pass_with_warnings"), 0)
    );
    assert_eq!(report["warning_count"], 10_001);
    assert_eq!(
        (found(&report).len(), &report["omitted_findings"]),
        (10_000, &json!(1))
    );
    let out = folder.audit(&[".", "--format", "summary"]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.lines().count(), 10_002);
    assert_eq!(text.lines().nth(10_000), Some("and 1 more"));
}

#[test]
fn one_file_has_the_report_that_it_always_had() {
    let folder = Folder::with("one", &[("a.lean", HOLE)]);
    let out = folder.audit(&["a.lean"]);
    assert_eq!(out.status.code(), Some(0));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["filename"], "a.lean");
    assert_eq!(report["blocker_count"], 1);
    assert!(report["certificate_sha256"].is_string());
}

#[cfg(unix)]
#[test]
fn many_links_to_one_large_file_are_audited_without_amplification() {
    let mut big = String::with_capacity(450_000);
    big.push_str("unsafe fn f() {}\n");
    while big.len() < 400_000 {
        big.push_str("// padding line to make this file large enough to detect re-scanning\n");
    }
    let folder = Folder::with("many-aliases", &[("a.rs", &big)]);
    let aliases = 2_000_usize;
    for i in 0..aliases {
        std::os::unix::fs::symlink("a.rs", folder.0.join(format!("link_{i:04}.rs"))).unwrap();
    }
    let start = std::time::Instant::now();
    let (report, code) = folder.report(&["."]);
    let elapsed = start.elapsed();
    assert_eq!(code, 3);
    assert_eq!(report["checked_files"], aliases + 1);
    assert_eq!(report["blocker_count"], aliases + 1);
    assert_eq!(found(&report).len(), aliases + 1);
    assert!(
        elapsed < std::time::Duration::from_secs(15),
        "auditing {aliases} aliases to a 400 KiB file took {elapsed:?}"
    );
}

#[cfg(unix)]
#[test]
fn an_aliased_package_json_keeps_strict_json_auditing_regardless_of_order() {
    // Key and value on separate lines: every PackageJson artifact (including `*package.json`
    // aliases) uses strict JSON parsing and catches GPL-3.0-only regardless of traversal order.
    let manifest = "{\n  \"name\": \"a\",\n  \"license\":\n  \"GPL-3.0-only\"\n}\n";
    let folder = Folder::with("pkg-alias", &[("package.json", manifest)]);
    // Sorts lexicographically before `package.json`.
    std::os::unix::fs::symlink("package.json", folder.0.join("a-package.json")).unwrap();
    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    assert_eq!(report["checked_files"], 2);
    assert_eq!(
        found(&report),
        [
            ("./a-package.json", "license.copyleft_detected", Some(4)),
            ("./package.json", "license.copyleft_detected", Some(4)),
        ]
    );
}

#[cfg(unix)]
#[test]
fn many_aliases_of_finding_heavy_files_and_post_saturation_aliases_stay_fast() {
    let heavy = "todo!()\n".repeat(10_001);
    let mut big_bad = String::with_capacity(450_000);
    big_bad.push_str("unsafe fn f() {}\n");
    while big_bad.len() < 400_000 {
        big_bad.push_str("// padding line to detect repeated scanning after cap saturation\n");
    }
    let folder = Folder::with(
        "heavy-aliases",
        &[("a1.rs", &heavy), ("a2.rs", &heavy), ("z.rs", &big_bad)],
    );
    let heavy_aliases = 500_usize;
    for i in 0..heavy_aliases {
        std::os::unix::fs::symlink("a1.rs", folder.0.join(format!("h_{i:04}.rs"))).unwrap();
    }
    let z_aliases = 1_000_usize;
    for i in 0..z_aliases {
        std::os::unix::fs::symlink("z.rs", folder.0.join(format!("z_{i:04}.rs"))).unwrap();
    }
    let start = std::time::Instant::now();
    let (report, code) = folder.report(&["."]);
    let elapsed = start.elapsed();
    let expected_warnings = 10_001_u64 * (heavy_aliases as u64 + 2);
    let expected_blockers = z_aliases as u64 + 1;
    assert_eq!(code, 3);
    assert_eq!(report["checked_files"], heavy_aliases + z_aliases + 3);
    assert_eq!(report["warning_count"], expected_warnings);
    assert_eq!(report["blocker_count"], expected_blockers);
    assert_eq!(report["omitted_findings"], expected_warnings - 10_000_u64);
    assert!(
        elapsed < std::time::Duration::from_secs(15),
        "auditing finding-heavy and post-saturation aliases took {elapsed:?}"
    );
}

#[test]
fn findings_carry_stable_evidence_without_leaking_secrets() {
    let key = "AKIAIOSFODNN7EXAMPLE";
    let secret_lean = format!("{HOLE}\n-- {key}\n");
    let cargo_toml = "[package]\nname = \"demo\"\nlicense = \"\"\"\n\nGPL-2.0-only\"\"\"\n";
    let malformed_pkg = "{\n  \"name\": \"demo\",\n  \"license\": \"MIT\",\n\n  \"broken\": [";
    let folder = Folder::with(
        "evidence-emission",
        &[
            ("a.lean", HOLE),
            ("secret.lean", &secret_lean),
            (&format!("{key}.lean"), HOLE),
            ("Cargo.toml", cargo_toml),
            ("package.json", malformed_pkg),
        ],
    );
    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    let evidence_for = |rep: &Value, path: &str| -> Vec<Option<String>> {
        rep["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|it| it["path"].as_str() == Some(path))
            .map(|it| it["evidence"].as_str().map(str::to_owned))
            .collect()
    };

    // Moving a declaration keeps its evidence digest identical.
    let orig_a = evidence_for(&report, "./a.lean");
    assert_eq!(orig_a.len(), 1);
    assert!(orig_a[0].as_ref().is_some_and(|s| s.len() == 64));

    // Secret-bearing files bind every finding to the same whole-file digest; secret paths omit it.
    let secret_evs = evidence_for(&report, "./secret.lean");
    assert_eq!(secret_evs.len(), 2);
    assert!(secret_evs[0].is_some() && secret_evs[0] == secret_evs[1]);
    let redacted_path_evs: Vec<_> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|it| it["path"].as_str().unwrap().contains("[REDACTED"))
        .map(|it| it["evidence"].is_null())
        .collect();
    assert_eq!(redacted_path_evs, vec![true]);

    let orig_cargo = evidence_for(&report, "./Cargo.toml");
    let orig_pkg = evidence_for(&report, "./package.json");
    assert!(orig_cargo[0].is_some() && orig_pkg[0].is_some());

    // Moving `a.lean`'s declaration preserves evidence; changing multiline Cargo license or
    // malformed package.json earlier license changes whole-file evidence.
    fs::write(
        folder.0.join("a.lean"),
        format!("def before := 1\n\n{HOLE}"),
    )
    .unwrap();
    fs::write(
        folder.0.join("Cargo.toml"),
        cargo_toml.replace("GPL-2.0-only", "AGPL-3.0-only"),
    )
    .unwrap();
    fs::write(
        folder.0.join("package.json"),
        malformed_pkg.replace("\"MIT\"", "\"GPL-3.0-only\""),
    )
    .unwrap();
    let (after, _) = folder.report(&["."]);
    assert_eq!(evidence_for(&after, "./a.lean"), orig_a);
    assert_ne!(evidence_for(&after, "./Cargo.toml"), orig_cargo);
    assert_ne!(evidence_for(&after, "./package.json"), orig_pkg);
}

#[cfg(unix)]
#[test]
fn deferred_oversized_evidence_populates_for_later_eligible_alias() {
    use std::os::unix::fs::symlink;

    let key = "AKIAIOSFODNN7EXAMPLE";
    let big = "// filler line exceeding 512 KiB\n".repeat(20_000);
    // The redacted path sorts before `z_clean.rs`, so it defers hashing while `z_clean.rs` must
    // still compute and emit the valid 64-hex SHA-256 digest.
    let secret_name = format!("{key}.rs");
    let folder = Folder::with(
        "deferred-oversized",
        &[(&secret_name, &big), ("ok.rs", "fn ok() {}\n")],
    );
    symlink(folder.0.join(&secret_name), folder.0.join("z_clean.rs")).unwrap();

    let (report, code) = folder.report(&["."]);
    assert_eq!(code, 3);
    let findings = report["findings"].as_array().unwrap();
    let secret_finding = findings
        .iter()
        .find(|it| it["path"].as_str().unwrap().contains("[REDACTED"))
        .expect("secret path finding");
    assert!(secret_finding["evidence"].is_null());

    let clean_finding = findings
        .iter()
        .find(|it| it["path"].as_str() == Some("./z_clean.rs"))
        .expect("clean alias finding");
    let ev = clean_finding["evidence"].as_str().expect("eligible digest");
    assert_eq!(ev.len(), 64);
}

#[test]
fn only_what_is_new_since_the_baseline_counts() {
    let folder = Folder::with(
        "baseline",
        &[
            ("a.lean", &format!("{HOLE}\n{}", HOLE.replace("a :", "b :"))),
            ("gone.lean", HOLE),
            ("package.json", "{\"dependencies\": {\"a\": \"*\"}}"),
            ("long.rs", &"// a line\n".repeat(60_000)),
        ],
    );
    let write = |path: &str, content: &[u8]| fs::write(folder.0.join(path), content).unwrap();
    write("odd.rs", b"\xff");
    let baseline = |name: &str| {
        let out = folder.audit(&["."]);
        write(name, &out.stdout);
    };
    let since = |name: &str| folder.report(&[".", "--baseline", name]);
    baseline("known.json");
    let (report, code) = since("known.json");
    assert_eq!((found(&report), code), (vec![], 0));
    assert_eq!(report["verdict"], "pass");
    assert_eq!(report["known_findings"], 6);
    assert_eq!(report["checked_files"], 3);

    // Other lines before a hole change nothing, and nor does one less of them.
    let hole = |name: &str| HOLE.replace("a :", name);
    write(
        "a.lean",
        format!("def c := 1\n\n\n{}", hole("b :")).as_bytes(),
    );
    fs::remove_file(folder.0.join("gone.lean")).unwrap();
    assert_eq!(since("known.json").1, 0);
    // The same hole in another theorem, or once more, is new.
    write(
        "a.lean",
        format!("{}\n{HOLE}\n{HOLE}", hole("c :")).as_bytes(),
    );
    let (report, code) = since("known.json");
    let holes = [
        ("./a.lean", "lean.sorry_hole", Some(2)),
        ("./a.lean", "lean.sorry_hole", Some(8)),
    ];
    assert_eq!((found(&report), code), (holes.to_vec(), 3));
    write("a.lean", hole("b :").as_bytes());
    write("b.lean", hole("b :").as_bytes());
    let (report, _) = since("known.json");
    assert_eq!(found(&report), [("./b.lean", "lean.sorry_hole", Some(2))]);
    write("b.lean", b"");

    // What is not read is known only as long as it stays the same.
    write(
        "long.rs",
        ("// a line\n".repeat(60_000) + "unsafe").as_bytes(),
    );
    write("odd.rs", b"\xfe");
    let unread = [
        ("./long.rs", "check.unread", None),
        ("./odd.rs", "check.unread", None),
    ];
    assert_eq!(found(&since("known.json").0), unread);
    baseline("known.json");
    assert_eq!(since("known.json").1, 0);

    let out = folder.audit(&[".", "--baseline", "known.json", "--format", "summary"]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.starts_with("4 more are in the baseline\n3 files checked, 0 blockers, "),
        "{text}"
    );
}

#[test]
fn a_baseline_tells_no_secret_and_knows_none_by_its_name() {
    let key = "AKIAIOSFODNN7EXAMPLE";
    let text = format!("{HOLE}\n-- {key}\n");
    let folder = Folder::with(
        "secret",
        &[("a.lean", &text), (&format!("{key}.lean"), HOLE)],
    );
    let raw_out = folder.audit(&["."]);
    fs::write(folder.0.join("known.json"), &raw_out.stdout).unwrap();
    let (report, code) = folder.report(&[".", "--baseline", "known.json"]);
    assert_eq!(
        (found(&report).len(), &report["known_findings"], code),
        (1, &json!(2), 3)
    );
    assert!(report["findings"][0]["evidence"].is_null());
    // Any other change of the file may be one of the secret.
    fs::write(folder.0.join("a.lean"), format!("{text}\n")).unwrap();
    let (changed, code) = folder.report(&[".", "--baseline", "known.json"]);
    assert_eq!((&changed["known_findings"], code), (&json!(0), 3));
}

#[cfg(unix)]
#[test]
fn many_baselined_aliases_and_mixed_severity_stress_stay_fast() {
    use std::os::unix::fs::symlink;
    use std::time::{Duration, Instant};

    // 3,000 distinct unsafe blockers plus 1 warning so blocker slots fill quickly while each
    // alias consumes a warning slot before reaching `z_mixed.rs`, exercising both severity
    // partitioning and O(1) post-saturation handling on unbaselined aliases.
    let mut content = String::from("pub fn w() { todo!(); }\n\n");
    for i in 0..3_000 {
        content.push_str(&format!("pub fn f{i}() {{ unsafe {{}} }}\n\n"));
    }
    let folder = Folder::with("mixed-baseline-stress", &[("z_mixed.rs", &content)]);
    let out = folder.audit(&["."]);
    fs::write(folder.0.join("known.json"), &out.stdout).unwrap();

    for i in 0..20 {
        fs::write(folder.0.join(format!("copy_{i:02}.rs")), &content).unwrap();
    }
    let base = folder.0.join("z_mixed.rs");
    for i in 0..1_000 {
        symlink(&base, folder.0.join(format!("alias_{i:04}.rs"))).unwrap();
    }

    let started = Instant::now();
    let (report, code) = folder.report(&[".", "--baseline", "known.json"]);
    let elapsed = started.elapsed();
    assert_eq!(code, 3);
    assert_eq!(report["checked_files"], 1_021);
    assert_eq!(report["known_findings"], 3_001);
    assert_eq!(report["blocker_count"], 1_020 * 3_000);
    assert_eq!(report["warning_count"], 1_020);
    assert!(
        elapsed < Duration::from_secs(10),
        "mixed-severity baseline stress run took {elapsed:?}"
    );

    // Multiple baselined aliases of the same target with different baseline multiplicities must
    // each suppress only their own count while sharing the cached group entry.
    let shared = Folder::with("shared-alias-multiplicity", &[("real.rs", "unsafe {}\n")]);
    symlink(shared.0.join("real.rs"), shared.0.join("link.rs")).unwrap();
    // Baseline `real.rs` with 2 occurrences and `link.rs` with 1 occurrence of the same finding.
    fs::write(shared.0.join("real.rs"), "unsafe {}\n\nunsafe {}\n").unwrap();
    let out_two = shared.audit(&["."]).stdout;
    let mut rep: Value = serde_json::from_slice(&out_two).unwrap();
    let findings = rep["findings"].as_array_mut().unwrap();
    let drop_idx = findings
        .iter()
        .position(|f| f["path"].as_str() == Some("./link.rs"))
        .unwrap();
    findings.remove(drop_idx);
    rep["blocker_count"] = json!(3);
    fs::write(shared.0.join("known.json"), rep.to_string()).unwrap();

    // Grow shared file to 3 identical declarations: `./link.rs` has 2 new (1 known), `./real.rs` has 1 new (2 known).
    fs::write(
        shared.0.join("real.rs"),
        "unsafe {}\n\nunsafe {}\n\nunsafe {}\n",
    )
    .unwrap();
    let (after, code) = shared.report(&[".", "--baseline", "known.json"]);
    assert_eq!(code, 3);
    assert_eq!(after["known_findings"], 3);
    assert_eq!(after["blocker_count"], 3);
    assert_eq!(
        found(&after),
        vec![
            ("./link.rs", "rust.unsafe_code", Some(3)),
            ("./link.rs", "rust.unsafe_code", Some(5)),
            ("./real.rs", "rust.unsafe_code", Some(5)),
        ]
    );
}

#[test]
fn malformed_and_mismatched_baselines_fail_closed() {
    let folder = Folder::with(
        "malformed-baseline-evidence",
        &[("a.lean", HOLE), ("b.lean", HOLE)],
    );
    let raw = folder.audit(&["."]).stdout;
    let mutate = |name: &str, f: fn(&mut Value)| {
        let mut rep: Value = serde_json::from_slice(&raw).unwrap();
        f(&mut rep);
        fs::write(folder.0.join(name), rep.to_string()).unwrap();
    };
    mutate("bad-verdict.json", |r| {
        r["verdict"] = json!("not_a_verdict")
    });
    mutate("obj-verdict.json", |r| r["verdict"] = json!({"fail": null}));
    mutate("bad-severity.json", |r| {
        r["findings"][0]["severity"] = json!("critical");
    });
    mutate("obj-severity.json", |r| {
        r["findings"][0]["severity"] = json!({"blocker": null});
    });
    mutate("zero-line.json", |r| {
        r["findings"][0]["line"] = json!(0);
    });
    mutate("missing-line.json", |r| {
        r["findings"][0].as_object_mut().unwrap().remove("line");
    });
    mutate("contradictory.json", |r| {
        r["verdict"] = json!("pass");
        r["blocker_count"] = json!(0);
    });
    mutate("zero-checked.json", |r| r["checked_files"] = json!(0));
    // Two distinct audited files cannot match `checked_files: 1`.
    mutate("under-checked.json", |r| r["checked_files"] = json!(1));
    // Impossible empty passing report (`checked_files: 0`, `blocker_count: 0`) fails closed.
    fs::write(
        folder.0.join("empty-pass.json"),
        "{\"verdict\":\"pass\",\"checked_files\":0,\"blocker_count\":0,\"warning_count\":0,\"findings\":[],\"omitted_findings\":0,\"left_out\":[],\"omitted_left_out\":0}",
    )
    .unwrap();
    // Contradictory evidence-bearing `check.unread` + audited finding on the same path fails closed.
    mutate("unread-and-audited.json", |r| {
        let mut unread = r["findings"][0].clone();
        unread["rule_id"] = json!("check.unread");
        unread["line"] = json!(null);
        r["findings"].as_array_mut().unwrap().push(unread);
        r["blocker_count"] = json!(3);
    });
    // Duplicate evidence-bearing occurrence on the same `(path, rule_id, line)` fails closed.
    mutate("dup-same-line.json", |r| {
        let dup = r["findings"][0].clone();
        r["findings"].as_array_mut().unwrap().push(dup);
        r["blocker_count"] = json!(3);
    });
    // Line-based rule duplicated with `line: null` fails closed even with valid evidence.
    mutate("dup-null-line.json", |r| {
        let mut dup = r["findings"][0].clone();
        dup["line"] = json!(null);
        r["findings"].as_array_mut().unwrap().push(dup);
        r["blocker_count"] = json!(3);
    });
    // Conflicting digests on a secret-bearing path fail closed regardless of finding order.
    mutate("conflicting-ev.json", |r| {
        let mut secret = r["findings"][0].clone();
        secret["rule_id"] = json!("security.secret_in_artifact");
        secret["line"] = json!(null);
        secret["evidence"] = json!("b".repeat(64));
        r["findings"].as_array_mut().unwrap().push(secret);
        r["blocker_count"] = json!(3);
    });
    // `known_findings` exceeding `20,000` (max listed baseline entries) fails closed.
    mutate("over-known.json", |r| r["known_findings"] = json!(20_001));
    mutate("max-known.json", |r| r["known_findings"] = json!(u64::MAX));
    // Raw invalid UTF-8 inside an unknown string field must fail closed even with valid evidence.
    let mut bad_utf8: Value = serde_json::from_slice(&raw).unwrap();
    bad_utf8["extra"] = json!("MARKER");
    let mut bad_bytes = bad_utf8.to_string().into_bytes();
    let pos = bad_bytes
        .windows(6)
        .position(|w| w == b"MARKER")
        .expect("marker");
    bad_bytes[pos] = 0xff;
    fs::write(folder.0.join("bad-utf8.json"), &bad_bytes).unwrap();

    let one = folder.audit(&["a.lean"]).stdout;
    fs::write(folder.0.join("one.json"), one).unwrap();
    fs::write(folder.0.join("other.json"), "{\"findings\": [\"secret\"]}").unwrap();
    fs::write(folder.0.join("empty"), "").unwrap();

    for name in [
        "bad-verdict.json",
        "obj-verdict.json",
        "bad-severity.json",
        "obj-severity.json",
        "zero-line.json",
        "missing-line.json",
        "contradictory.json",
        "zero-checked.json",
        "under-checked.json",
        "empty-pass.json",
        "unread-and-audited.json",
        "dup-same-line.json",
        "dup-null-line.json",
        "conflicting-ev.json",
        "over-known.json",
        "max-known.json",
        "bad-utf8.json",
        "one.json",
        "other.json",
        "empty",
        "gone.json",
        ".",
    ] {
        let out = folder.audit(&[".", "--fail-on-error", "--baseline", name]);
        assert_eq!(out.status.code(), Some(1), "{name}");
        assert!(out.stdout.is_empty(), "{name}");
        assert!(
            !String::from_utf8_lossy(&out.stderr).contains("secret"),
            "{name}"
        );
    }

    // A syntactically valid baseline recording matching evidence as `warn` must NOT suppress
    // current `blocker` findings of the same rule + evidence.
    mutate("warn.json", |r| {
        r["verdict"] = json!("pass_with_warnings");
        r["blocker_count"] = json!(0);
        r["warning_count"] = json!(2);
        for f in r["findings"].as_array_mut().unwrap() {
            f["severity"] = json!("warn");
        }
    });
    let (report, code) = folder.report(&[".", "--baseline", "warn.json"]);
    assert_eq!(
        (&report["known_findings"], &report["blocker_count"], code),
        (&json!(0), &json!(2), 3)
    );

    // When the only input is an unchanged unreadable file already in the baseline, the command
    // must fail closed with exit 1 and never emit a passing JSON verdict for 0 checked files.
    let unread_only = Folder::with("baselined-unread-only", &[]);
    fs::write(unread_only.0.join("odd.rs"), b"\xff").unwrap();
    let first = unread_only.audit(&["odd.rs", "--format", "json"]);
    assert_eq!(first.status.code(), Some(1));
    fs::write(unread_only.0.join("known.json"), &first.stdout).unwrap();
    let second = unread_only.audit(&["odd.rs", "--baseline", "known.json"]);
    assert_eq!(second.status.code(), Some(1));
    assert!(
        second.stdout.is_empty(),
        "must not emit verdict=pass when 0 files checked"
    );

    // Empty positional arguments after `--` are rejected before emitting a report.
    let empty_after_dash = folder.audit(&["--", "a.lean", ""]);
    assert_eq!(empty_after_dash.status.code(), Some(1));
    assert!(empty_after_dash.stdout.is_empty());

    // Two declaration findings on the same `(path, line)` (`unsafe { todo!() }`) must agree on
    // their declaration digest; mutating only the warning digest fails closed.
    let same_line = Folder::with(
        "same-line-decl-ev",
        &[("a.rs", "fn f() { unsafe { todo!() } }\n")],
    );
    let same_raw = same_line.audit(&["."]).stdout;
    let mut bad_same: Value = serde_json::from_slice(&same_raw).unwrap();
    let warn_finding = bad_same["findings"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| f["severity"].as_str() == Some("warn"))
        .expect("warning finding");
    warn_finding["evidence"] = json!("b".repeat(64));
    fs::write(same_line.0.join("bad-same-line.json"), bad_same.to_string()).unwrap();
    let out = same_line.audit(&[".", "--fail-on-error", "--baseline", "bad-same-line.json"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());

    // A baseline knows only the 10,000 listed blockers; a 10,001st identical blocker stays new.
    let over_cap = Folder::with(
        "baseline-10001",
        &[("many.rs", &"unsafe {}\n".repeat(10_001))],
    );
    let cap_raw = over_cap.audit(&["."]).stdout;
    fs::write(over_cap.0.join("known.json"), &cap_raw).unwrap();
    let (after_cap, cap_code) = over_cap.report(&[".", "--baseline", "known.json"]);
    assert_eq!(cap_code, 3);
    assert_eq!(after_cap["known_findings"], 10_000);
    assert_eq!(after_cap["blocker_count"], 1);
}

#[test]
fn em_dashes_are_forbidden_in_code_and_docs_only_when_asked_for() {
    let key = "AKIAIOSFODNN7EXAMPLE";
    let folder = Folder::with(
        "em-dash",
        &[
            ("a.rs", "fn a() {} // b \u{2014} c\n"),
            // Only code is audited for anything else when discovered in a folder.
            (
                "b/notes.md",
                "theorem a : True := by sorry\n\nA \u{2014} b\n",
            ),
            ("b/notes.txt", "ignored \u{2014} text\n"),
            ("c.adoc", &format!("{key} \u{2014} secret\n")),
            (".md", "dot-only \u{2014} doc\n"),
        ],
    );
    let (report, code) = folder.report(&["."]);
    assert_eq!((found(&report), code), (vec![], 0));
    assert_eq!(report["checked_files"], 1);

    let (report, code) = folder.report(&[".", "--forbid-em-dashes"]);
    assert_eq!(code, 3);
    assert_eq!(report["checked_files"], 4);
    assert_eq!(
        found(&report),
        vec![
            ("./a.rs", "text.em_dash", Some(1)),
            ("./.md", "text.em_dash", Some(1)),
            ("./b/notes.md", "text.em_dash", Some(3)),
            ("./c.adoc", "text.em_dash", Some(1)),
        ]
    );

    // Explicitly named docs are audited fully once (not duplicated by folder traversal).
    let notes = Path::new("b").join("notes.md");
    let (report, _) = folder.report(&[notes.to_str().unwrap(), "b", "--forbid-em-dashes"]);
    let rules: Vec<_> = found(&report).iter().map(|it| it.1).collect();
    assert_eq!(rules, ["text.em_dash", "lean.sorry_hole"]);
    assert_eq!(report["checked_files"], 1);

    // Baseline comparison works on `text.em_dash`, and secret-bearing docs bind to the whole file.
    let out = folder.audit(&[".", "--forbid-em-dashes"]);
    fs::write(folder.0.join("known.json"), &out.stdout).unwrap();
    let since = [".", "--forbid-em-dashes", "--baseline", "known.json"];
    assert_eq!(folder.report(&since).1, 0);
    fs::write(
        folder.0.join("c.adoc"),
        format!("{key} \u{2014} secret\n\nb\n"),
    )
    .unwrap();
    assert_eq!(
        found(&folder.report(&since).0),
        [("./c.adoc", "text.em_dash", Some(1))]
    );
}

#[cfg(unix)]
#[test]
fn doc_symlink_aliases_and_escape_rules_are_enforced() {
    use std::os::unix::fs::symlink;

    let outside = Folder::with("emdash-outside", &[("escape.md", "A \u{2014} b\n")]);
    let folder = Folder::with(
        "emdash-symlinks",
        &[("notes.md", "theorem a : True := by sorry\n\nA \u{2014} b\n")],
    );
    symlink(folder.0.join("notes.md"), folder.0.join("alias.md")).unwrap();
    symlink(outside.0.join("escape.md"), folder.0.join("out.md")).unwrap();

    // Explicitly naming `notes.md` audits it fully (`Generic`), while folder-discovered `alias.md`
    // pointing to the same inode stays `TextOnly` (no cache-mode collision).
    let (report, code) = folder.report(&["notes.md", ".", "--forbid-em-dashes"]);
    assert_eq!(code, 3);
    assert_eq!(
        found(&report),
        vec![
            ("./out.md", "check.unread", None),
            ("notes.md", "text.em_dash", Some(3)),
            ("notes.md", "lean.sorry_hole", Some(1)),
            ("./alias.md", "text.em_dash", Some(3)),
            ("./notes.md", "text.em_dash", Some(3)),
        ]
    );
}
