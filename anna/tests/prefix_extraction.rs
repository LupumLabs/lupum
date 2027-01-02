//! Bind production decisions, capture pins and the extraction root to both generated modules.

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const MODEL: &str = "proofs/MinervaExtract/Anna";

// Cargo runs integration tests in the package directory. Resolve the active
// checkout even when Cargo reuses a test binary from a shared target directory.
fn workspace() -> PathBuf {
    let mut root = env::current_dir().unwrap();
    assert!(root.pop());
    root
}

fn capture() -> Value {
    let path = workspace().join(MODEL).join("capture.json");
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
fn prefix_model_tracks_the_shipped_kernel() {
    let root = workspace();
    let mut current = String::new();
    for path in [
        "anna/src/prefix.rs",
        "anna/src/first.rs",
        "anna/src/paths.rs",
        "anna/src/utf8.rs",
        "anna/src/json.rs",
        "anna/src/binlog/geometry.rs",
        "anna/src/position.rs",
        "anna/src/binlog/control.rs",
        "anna/src/buffer.rs",
        "anna/src/lines/scan.rs",
        "anna/src/log/end.rs",
        "anna/src/shape/overlap/common.rs",
        "anna/src/horizon/budget.rs",
        "anna/src/horizon/classes.rs",
        "anna/src/wire.rs",
        "anna/src/shape/kind.rs",
        "anna/src/shape/overlap/pair.rs",
        "anna/src/shape/integer.rs",
        "anna/src/shape/choice.rs",
        "anna/src/shape/spelling.rs",
        "anna/src/binshape/limits.rs",
        "anna/src/binshape/summary.rs",
        "anna/src/shape/summary.rs",
        "anna/src/shape/read.rs",
        "anna/src/shape/overlap/table.rs",
        "anna/src/binshape/emit/boxes.rs",
        "anna/src/shape/emit/skip.rs",
        "anna/src/binshape/scan/framing.rs",
        "anna/src/binlog/bridge.rs",
        "proofs/MinervaExtract/Anna/root.rs",
        "proofs/MinervaExtract/Anna/capture.json",
        "proofs/MinervaExtract/Anna/Types.lean",
        "proofs/MinervaExtract/Anna/Funs.lean",
    ] {
        let bytes = fs::read(root.join(path)).expect("bound file is tracked");
        writeln!(current, "{:x}  {path}", Sha256::digest(bytes)).unwrap();
    }
    assert_eq!(
        current,
        fs::read_to_string(root.join(MODEL).join("extraction.sha256")).unwrap(),
        "regenerate and verify the prefix model per proofs/MinervaExtract/Anna/mod.adoc"
    );

    let pin = capture();
    assert_eq!(
        pin["lean"],
        fs::read_to_string(root.join("proofs/lean-toolchain"))
            .unwrap()
            .trim()
    );
    let lake: Value =
        serde_json::from_slice(&fs::read(root.join("proofs/lake-manifest.json")).unwrap()).unwrap();
    let aeneas = lake["packages"]
        .as_array()
        .unwrap()
        .iter()
        .find(|package| package["name"] == "aeneas")
        .unwrap();
    assert_eq!(pin["aeneas"], aeneas["rev"]);
}

fn check_revision(repo: &Path, expected: &Value) {
    let output = Command::new("git")
        .current_dir(repo)
        .args(["--no-optional-locks", "rev-parse", "HEAD"])
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(expected, String::from_utf8(output.stdout).unwrap().trim());
}

/// Leave the candidate files in a fresh directory for inspection, even on mismatch.
#[test]
#[ignore = "requires the pinned AENEAS_ROOT and a fresh ANNA_REPLAY_DIR"]
fn regenerate_prefix_model() {
    let pin = capture();
    let tools = PathBuf::from(env::var_os("AENEAS_ROOT").expect("AENEAS_ROOT"))
        .canonicalize()
        .unwrap();
    let charon = tools.join("charon");
    check_revision(&tools, &pin["aeneas"]);
    check_revision(&charon, &pin["charon"]);
    let toolchain = fs::read_to_string(charon.join("charon/rust-toolchain")).unwrap();
    assert!(
        toolchain
            .lines()
            .any(|line| line == format!("channel = {}", pin["rustc"]))
    );

    let out = PathBuf::from(env::var_os("ANNA_REPLAY_DIR").expect("ANNA_REPLAY_DIR"));
    assert!(out.is_absolute());
    fs::create_dir(&out).expect("provide a new directory on scratch storage");
    let llbc = out.join("anna.llbc");
    let mut rustc = Command::new(charon.join("bin/charon"));
    rustc
        .current_dir(workspace())
        .args(["rustc", "--preset=aeneas"]);
    for item in pin["roots"].as_array().unwrap() {
        rustc.arg("--start-from").arg(item.as_str().unwrap());
    }
    let status = rustc
        .arg("--dest-file")
        .arg(&llbc)
        .args([
            "--",
            "--crate-name",
            "anna",
            "--crate-type",
            "lib",
            "--edition",
            "2024",
            "-A",
            "dead_code",
        ])
        .arg(Path::new(MODEL).join("root.rs"))
        .status()
        .unwrap();
    assert!(status.success());
    let ir: Value = serde_json::from_slice(&fs::read(&llbc).unwrap()).unwrap();
    assert_eq!(ir["charon_version"], pin["charon_version"]);
    assert_eq!(ir["has_errors"], false);

    let status = Command::new(tools.join("bin/aeneas"))
        .current_dir(workspace())
        .args([
            "-backend",
            "lean",
            "-split-files",
            "-subdir",
            "Anna",
            "-warnings-as-errors",
            "-abort-on-error",
            "-no-progress-bar",
            "-dest",
        ])
        .arg(&out)
        .arg(llbc)
        .status()
        .unwrap();
    assert!(status.success());
    let generated = out.join("Anna");
    assert_eq!(
        fs::read_dir(&generated).unwrap().count(),
        2,
        "unexpected external definitions"
    );
    for name in ["Types.lean", "Funs.lean"] {
        let candidate = fs::read(generated.join(name)).unwrap();
        let committed = fs::read(workspace().join(MODEL).join(name)).unwrap();
        assert!(
            candidate == committed,
            "{name} differs from pinned extraction"
        );
    }
}
