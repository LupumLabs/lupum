//! Bounded proof-input preparation through the file boundary.

#![cfg(unix)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn bundles_are_deterministic_and_refusals_publish_no_inputs() {
    let directory =
        std::env::temp_dir().join(format!("cubical-bundle-test-{}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let scratch = Scratch(directory);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = root.join("tests/fixtures/meet.rs");
    let spec = root.join("tests/agda/VavBoolSpec.agda");
    let artifact = scratch.0.join("VavGenerated.agda");
    let emitted = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "emit"])
        .arg(&source)
        .output()
        .unwrap();
    assert!(emitted.status.success());
    fs::write(&artifact, &emitted.stdout).unwrap();
    let prepare = |name: &str, path: &Path| {
        Command::new(env!("CARGO_BIN_EXE_issy"))
            .args(["settle", "bundle"])
            .arg(&source)
            .arg(&artifact)
            .arg("--module")
            .arg(name)
            .arg(path)
            .output()
            .unwrap()
    };
    let bundled = prepare("VavBoolSpec", &spec);
    assert!(bundled.status.success(), "{:?}", bundled.stderr);
    assert!(bundled.stderr.is_empty());
    assert_eq!(bundled.stdout, prepare("VavBoolSpec", &spec).stdout);
    let relocated = scratch.0.join("relocated.agda");
    fs::copy(&spec, &relocated).unwrap();
    assert_eq!(bundled.stdout, prepare("VavBoolSpec", &relocated).stdout);
    let value: serde_json::Value = serde_json::from_slice(&bundled.stdout).unwrap();
    assert_eq!(value["source"], fs::read_to_string(&source).unwrap());
    assert_eq!(
        value["files"].as_array().unwrap().last().unwrap()["source"],
        String::from_utf8(emitted.stdout).unwrap()
    );

    let (writer, reader) = std::os::unix::net::UnixStream::pair().unwrap();
    drop(reader);
    let closed_output = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "bundle"])
        .arg(&source)
        .arg(&artifact)
        .arg("--module")
        .arg("VavBoolSpec")
        .arg(&spec)
        .stdout(std::process::Stdio::from(std::os::fd::OwnedFd::from(
            writer,
        )))
        .output()
        .unwrap();
    assert_eq!(closed_output.status.code(), Some(1));
    assert!(
        String::from_utf8(closed_output.stderr)
            .unwrap()
            .starts_with("issy: ")
    );

    let invalid = scratch.0.join("invalid.agda");
    let link = scratch.0.join("link.agda");
    std::os::unix::fs::symlink(&spec, &link).unwrap();
    for (bytes, name, path, expected) in [
        (vec![], "../Spec", &spec, "ASCII dotted module"),
        (vec![], "Vav.Target", &spec, "reserved module namespace"),
        (vec![], "Other", &spec, "contract module is missing"),
        (
            vec![b'x'; 256 * 1024 + 1],
            "VavBoolSpec",
            &invalid,
            "contract module exceeds 256 KiB",
        ),
        (vec![0xff], "VavBoolSpec", &invalid, ""),
        (vec![], "VavBoolSpec", &link, ""),
    ] {
        fs::write(&invalid, bytes).unwrap();
        let refused = prepare(name, path);
        assert_eq!(refused.status.code(), Some(1));
        assert!(refused.stdout.is_empty());
        let diagnostic = String::from_utf8(refused.stderr).unwrap();
        assert!(
            diagnostic.starts_with("issy: ") && diagnostic.contains(expected),
            "{diagnostic}"
        );
    }
    let duplicate = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "bundle"])
        .arg(&source)
        .arg(&artifact)
        .arg("--module")
        .arg("VavBoolSpec")
        .arg(&spec)
        .arg("--module")
        .arg("vavboolspec")
        .arg(&spec)
        .output()
        .unwrap();
    assert_eq!(duplicate.status.code(), Some(1));
    assert!(duplicate.stdout.is_empty());
    assert!(
        String::from_utf8(duplicate.stderr)
            .unwrap()
            .contains("case-colliding")
    );
}
