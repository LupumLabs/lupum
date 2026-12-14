//! The native-contact CLI bounds inputs before preparing a private bundle.
#![cfg(any(target_vendor = "apple", target_os = "android", target_os = "linux"))]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Directory(PathBuf);

impl Directory {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "horatio-vav-contact-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn sources(&self) -> PathBuf {
        let root = self.0.join("sources");
        for path in horatio::vav_native_contact::SOURCE_PATHS {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "unadmitted source").unwrap();
        }
        root
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn refused(arguments: &[&str], expected: &str) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_horatio"))
        .args(arguments)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // A hang guard for load-bound work, never an asserted bound.
    let deadline = Instant::now() + Duration::from_secs(120);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("contact input open blocked");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains(expected), "{stderr}");
    assert!(!stderr.contains("unadmitted source"));
}

#[test]
fn unknown_control_flag_is_refused_before_input_access() {
    refused(
        &[
            "emit-vav-native-contact",
            "/missing",
            "/missing",
            "/missing",
            "--unknown",
        ],
        "usage:",
    );
}

#[test]
fn oversized_contact_input_is_refused_without_publication() {
    let directory = Directory::new();
    let input = directory.0.join("large.llbc");
    let output = directory.0.join("output");
    fs::File::create(&input)
        .unwrap()
        .set_len(horatio::vav_native_contact::MAX_LLBC_BYTES as u64 + 1)
        .unwrap();
    refused(
        &[
            "emit-vav-native-contact",
            input.to_str().unwrap(),
            "/missing",
            output.to_str().unwrap(),
        ],
        "input exceeds 16777216-byte bound",
    );
    assert!(!output.exists());
}

#[test]
fn source_root_must_be_a_directory_without_following_a_leaf_link() {
    let directory = Directory::new();
    let input = directory.0.join("input.llbc");
    fs::write(&input, "{}").unwrap();
    let root = directory.sources();
    let link = directory.0.join("linked-root");
    std::os::unix::fs::symlink(root, &link).unwrap();
    for source_root in [&input, &link] {
        refused(
            &[
                "inspect-vav-native-contact",
                input.to_str().unwrap(),
                source_root.to_str().unwrap(),
            ],
            "source root is not a regular directory",
        );
    }
}

#[test]
fn symlinked_source_is_refused_without_publication() {
    let directory = Directory::new();
    let input = directory.0.join("input.llbc");
    let output = directory.0.join("output");
    fs::write(&input, "{}").unwrap();
    let root = directory.sources();
    let source = root.join("vav/src/quiver.rs");
    let outside = directory.0.join("outside-source.rs");
    fs::write(&outside, "unadmitted source").unwrap();
    fs::remove_file(&source).unwrap();
    std::os::unix::fs::symlink(&outside, &source).unwrap();
    refused(
        &[
            "emit-vav-native-contact",
            input.to_str().unwrap(),
            root.to_str().unwrap(),
            output.to_str().unwrap(),
        ],
        "cannot read",
    );
    assert!(!output.exists());
    assert_eq!(fs::read_to_string(outside).unwrap(), "unadmitted source");
    assert_eq!(fs::read_dir(&directory.0).unwrap().count(), 3);
}

#[test]
fn source_files_share_one_input_budget() {
    let directory = Directory::new();
    let input = directory.0.join("input.llbc");
    let output = directory.0.join("output");
    fs::write(&input, "{}").unwrap();
    let root = directory.sources();
    let half = horatio::vav_native_contact::MAX_LLBC_BYTES / 2;
    for (path, size) in [("vav/src/quiver.rs", half), ("vav/src/lib.rs", half + 1)] {
        fs::File::create(root.join(path))
            .unwrap()
            .set_len(size as u64)
            .unwrap();
    }
    refused(
        &[
            "emit-vav-native-contact",
            input.to_str().unwrap(),
            root.to_str().unwrap(),
            output.to_str().unwrap(),
        ],
        "input exceeds 8388608-byte bound",
    );
    assert!(!output.exists());
    assert_eq!(fs::read_dir(&directory.0).unwrap().count(), 2);
}

#[test]
fn special_source_is_refused_without_waiting_or_creating_output() {
    let directory = Directory::new();
    let input = directory.0.join("input.llbc");
    let output = directory.0.join("output");
    fs::write(&input, "{}").unwrap();
    let root = directory.sources();
    let source = root.join("vav/src/quiver.rs");
    fs::remove_file(&source).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&source)
            .status()
            .unwrap()
            .success()
    );
    refused(
        &[
            "emit-vav-native-contact",
            input.to_str().unwrap(),
            root.to_str().unwrap(),
            output.to_str().unwrap(),
        ],
        "not a regular file",
    );
    assert!(!output.exists());
}

#[test]
fn failed_admission_does_not_publish_or_leave_private_staging() {
    let directory = Directory::new();
    let input = directory.0.join("input.llbc");
    let output = directory.0.join("output");
    let root = directory.sources();
    fs::write(&input, "{}").unwrap();
    refused(
        &[
            "emit-vav-native-contact",
            input.to_str().unwrap(),
            root.to_str().unwrap(),
            output.to_str().unwrap(),
        ],
        "Vav native contact refused",
    );
    assert!(!output.exists());
    assert_eq!(fs::read_dir(&directory.0).unwrap().count(), 2);
}

#[test]
#[ignore = "requires fresh pinned native LLBC and its exact source root"]
fn fresh_production_and_control_bundles_are_complete_and_never_replace() {
    let input = std::env::var("VAV_NATIVE_LLBC").expect("VAV_NATIVE_LLBC");
    let root = std::env::var("VAV_NATIVE_SOURCE_ROOT").expect("VAV_NATIVE_SOURCE_ROOT");
    let directory = Directory::new();
    let inspected = Command::new(env!("CARGO_BIN_EXE_horatio"))
        .args(["inspect-vav-native-contact", &input, &root])
        .output()
        .unwrap();
    assert!(
        inspected.status.success(),
        "{}",
        String::from_utf8_lossy(&inspected.stderr)
    );
    serde_json::from_slice::<serde_json::Value>(&inspected.stdout).unwrap();
    for (mode, count) in [(None, 3), (Some("--controls"), 53)] {
        let destination = directory.0.join(if mode.is_some() {
            "controls"
        } else {
            "production"
        });
        let mut command = Command::new(env!("CARGO_BIN_EXE_horatio"));
        command.args([
            "emit-vav-native-contact",
            &input,
            &root,
            destination.to_str().unwrap(),
        ]);
        if let Some(flag) = mode {
            command.arg(flag);
        }
        let emitted = command.output().unwrap();
        assert!(
            emitted.status.success(),
            "{}",
            String::from_utf8_lossy(&emitted.stderr)
        );
        assert_eq!(fs::read_dir(&destination).unwrap().count(), count);
        for name in [
            "Artifact.lean",
            "production-source.json",
            "projection-record.json",
        ] {
            assert!(destination.join(name).is_file());
        }
        let artifact = fs::read(destination.join("Artifact.lean")).unwrap();
        let repeated = command.output().unwrap();
        assert!(!repeated.status.success());
        assert!(String::from_utf8_lossy(&repeated.stderr).contains("destination already exists"));
        assert_eq!(
            fs::read(destination.join("Artifact.lean")).unwrap(),
            artifact
        );
        assert_eq!(fs::read_dir(&destination).unwrap().count(), count);
    }
    assert_eq!(fs::read_dir(Path::new(&directory.0)).unwrap().count(), 2);
}
