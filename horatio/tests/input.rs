//! Artifact input must not wait for a writer or consume a special device.
#![cfg(any(target_vendor = "apple", target_os = "android", target_os = "linux"))]

use std::{
    fs,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Directory(PathBuf);

impl Directory {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "horatio-input-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn refused(path: &std::path::Path, expected: &str) {
    refused_arguments(
        &[
            "inspect-ullbc-control",
            path.to_str().unwrap(),
            "fixture::caller",
        ],
        expected,
    );
}

fn refused_arguments(arguments: &[&str], expected: &str) -> String {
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
            panic!("input open blocked");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains(expected));
    stderr
}

#[test]
fn refuses_fifo_without_waiting_for_a_writer() {
    let directory = Directory::new();
    let fifo = directory.0.join("pipe");
    assert!(
        Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .unwrap()
            .success()
    );
    refused(&fifo, "not a regular file");
}

#[test]
fn refuses_symlinks_directories_and_oversized_regular_files() {
    let directory = Directory::new();
    let input = directory.0.join("input");
    fs::write(&input, "{}").unwrap();
    let link = directory.0.join("link");
    std::os::unix::fs::symlink(&input, &link).unwrap();
    refused(&link, "cannot read");
    refused(&directory.0, "not a regular file");
    fs::File::create(&input)
        .unwrap()
        .set_len(horatio::MAX_ARTIFACT_BYTES as u64 + 1)
        .unwrap();
    refused(&input, "exceeds");
}

#[test]
fn regular_input_reaches_the_control_parser() {
    let directory = Directory::new();
    let input = directory.0.join("input");
    fs::write(&input, "{}").unwrap();
    refused(
        &input,
        "ULLBC control: expected error-free pinned precise-drop ULLBC",
    );
}

#[test]
fn petri_commands_bound_both_inputs_before_admission() {
    let directory = Directory::new();
    let small = directory.0.join("small");
    let large = directory.0.join("large");
    fs::write(&small, "{}").unwrap();
    fs::File::create(&large)
        .unwrap()
        .set_len(horatio::petri_call_frame::MAX_LLBC_BYTES as u64 + 1)
        .unwrap();
    for command in ["inspect-petri-call-frame", "emit-petri-call-profile"] {
        for (input, source) in [(&large, &small), (&small, &large)] {
            refused_arguments(
                &[command, input.to_str().unwrap(), source.to_str().unwrap()],
                "input exceeds 16777216-byte bound",
            );
        }
    }
}

#[test]
fn petri_commands_refuse_nonregular_source_without_waiting() {
    let directory = Directory::new();
    let input = directory.0.join("input");
    let fifo = directory.0.join("pipe");
    let link = directory.0.join("link");
    fs::write(&input, "{}").unwrap();
    std::os::unix::fs::symlink(&input, &link).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .unwrap()
            .success()
    );
    for command in ["inspect-petri-call-frame", "emit-petri-call-profile"] {
        for (source, expected) in [
            (&fifo, "not a regular file"),
            (&directory.0, "not a regular file"),
            (&link, "cannot read"),
        ] {
            refused_arguments(
                &[command, input.to_str().unwrap(), source.to_str().unwrap()],
                expected,
            );
        }
    }
}

#[test]
fn petri_commands_do_not_echo_duplicate_key_contents() {
    let directory = Directory::new();
    let input = directory.0.join("input");
    let source = directory.0.join("source");
    fs::write(&source, "").unwrap();
    let long_key = "SENSITIVE\nforged diagnostic\n".repeat(128 * 1024);
    for key in ["SENSITIVE", long_key.as_str()] {
        let key = serde_json::to_string(key).unwrap();
        let document = format!("{{{key}:0,{key}:1}}");
        assert!(document.len() <= horatio::petri_call_frame::MAX_LLBC_BYTES);
        fs::write(&input, document).unwrap();
        for command in ["inspect-petri-call-frame", "emit-petri-call-profile"] {
            let stderr = refused_arguments(
                &[command, input.to_str().unwrap(), source.to_str().unwrap()],
                "duplicate JSON key",
            );
            assert!(!stderr.contains("SENSITIVE"));
            assert!(!stderr.contains("forged diagnostic"));
            assert_eq!(stderr.lines().count(), 1);
            assert!(stderr.len() < 256);
        }
    }
}
