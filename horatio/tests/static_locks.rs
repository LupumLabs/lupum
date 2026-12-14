//! The pinned Charon capture of `fixtures/static_locks.rs` reads as the golden
//! skeleton, and each refused entry refuses with its reason.
//!
//! Regenerate the capture with the pinned Charon, from the workspace root on an
//! `aarch64-apple-darwin` host:
//! `AENEAS_ROOT=/path/to/aeneas cargo test -p horatio --test static_locks -- --ignored`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use horatio::{
    LlbcDocument,
    control::locks::{self, Origin, Reason},
};
use serde_json::Value;

const CAPTURE: &str = include_str!("fixtures/static_locks.ullbc");
const GOLDEN: &str = include_str!("fixtures/static_locks.skeleton.json");
const CHARON_COMMIT: &str = "340b1af4df92608d0911fc2ba26eef3fd3a30ab4";
const CHARON_VERSION: &str = "0.1.232";
const TOOLCHAIN: &str = "nightly-2026-06-01";
/// The capture records the host target, so only this host reproduces it.
const TARGET: &str = "aarch64-apple-darwin";
const SOURCE: &str = "horatio/tests/fixtures/static_locks.rs";
const DESTINATION: &str = "horatio/tests/fixtures/static_locks.ullbc";

const ADMITTED: [&str; 8] = [
    "ab",
    "ba",
    "c_only",
    "reenter",
    "forget_a",
    "early",
    "through_local",
    "moved",
];

const REFUSED: [(&str, Reason); 10] = [
    ("behind_arc", Reason::Callee),
    ("field", Reason::Unidentified(Origin::Projection)),
    ("indexed", Reason::Unidentified(Origin::Projection)),
    ("parameter", Reason::Entry),
    ("constant", Reason::Unidentified(Origin::Temporary)),
    ("loaded", Reason::Unidentified(Origin::Load)),
    ("thread_local_lock", Reason::Callee),
    ("branch", Reason::Branch),
    ("looping", Reason::Loop),
    ("held_across_call", Reason::Callee),
];

fn paths(entries: &[&'static str]) -> Vec<[&'static str; 2]> {
    entries
        .iter()
        .map(|entry| ["static_locks", *entry])
        .collect()
}

#[test]
fn the_capture_reads_as_the_golden_skeleton() {
    let input = LlbcDocument::try_from(CAPTURE).unwrap();
    let paths = paths(&ADMITTED);
    let entries: Vec<&[&str]> = paths.iter().map(|path| &path[..]).collect();
    let skeleton = locks::skeleton(input, &entries).unwrap();
    let text = serde_json::to_string_pretty(&skeleton).unwrap() + "\n";
    assert_eq!(text, GOLDEN);
}

#[test]
fn each_refused_entry_refuses_with_its_reason() {
    let input = LlbcDocument::try_from(CAPTURE).unwrap();
    for (entry, reason) in REFUSED {
        let error = locks::skeleton(input, &[&["static_locks", entry]]).unwrap_err();
        assert_eq!(error.reason(), reason, "{entry}");
    }
    // One refused entry refuses the whole read.
    let error = locks::skeleton(
        input,
        &[&["static_locks", "ab"], &["static_locks", "field"]],
    )
    .unwrap_err();
    assert_eq!(
        (error.reason(), error.entry()),
        (Reason::Unidentified(Origin::Projection), Some(1))
    );
}

/// The document with `short_names` in a fixed order. Charon writes that table
/// from a hash map, so its order changes between identical runs.
fn canonical(text: &str) -> Value {
    let mut value: Value = serde_json::from_str(text).expect("the capture is JSON");
    if let Some(names) = value
        .pointer_mut("/translated/short_names")
        .and_then(Value::as_array_mut)
    {
        names.sort_by_key(Value::to_string);
    }
    value
}

fn output(command: &mut Command) -> String {
    let result = command.output().expect("the command starts");
    assert!(result.status.success(), "{command:?} failed");
    String::from_utf8(result.stdout)
        .expect("UTF-8 output")
        .trim()
        .to_owned()
}

#[test]
#[ignore = "runs the pinned Charon named by AENEAS_ROOT"]
fn regenerate_the_capture() {
    let root = std::env::var_os("AENEAS_ROOT")
        .map(PathBuf::from)
        .expect("set AENEAS_ROOT to the pinned Aeneas checkout that holds charon/");
    let checkout = root.join("charon");
    let charon = checkout.join("bin/charon");
    let git =
        |arguments: &[&str]| output(Command::new("git").arg("-C").arg(&checkout).args(arguments));
    assert_eq!(
        git(&["rev-parse", "HEAD"]),
        CHARON_COMMIT,
        "Charon is not at the pinned commit"
    );
    assert_eq!(
        git(&["status", "--porcelain", "--untracked-files=no"]),
        "",
        "the Charon checkout has tracked changes"
    );
    assert_eq!(output(Command::new(&charon).arg("version")), CHARON_VERSION);
    assert_eq!(
        output(Command::new(&charon).arg("toolchain-version")),
        TOOLCHAIN
    );
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("horatio is a workspace member");
    let destination = workspace.join(DESTINATION);
    let committed = fs::read_to_string(&destination).expect("the committed capture");
    assert_eq!(
        canonical(&committed)
            .pointer("/translated/target_information/0/key")
            .and_then(Value::as_str),
        Some(TARGET),
        "the committed capture records another target"
    );
    assert!(
        (std::env::consts::ARCH, std::env::consts::OS) == ("aarch64", "macos"),
        "the capture records {TARGET}; regenerate it on that host"
    );
    let mut command = Command::new(&charon);
    command
        .current_dir(workspace)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("RUSTC")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env("RUSTFLAGS", "")
        .env("RUSTC_WRAPPER", "")
        .args([
            "rustc",
            "--ullbc",
            "--precise-drops",
            "--error-on-warnings",
            "--abort-on-error",
        ]);
    let refused = REFUSED.iter().map(|(entry, _)| *entry);
    for entry in ADMITTED.into_iter().chain(refused) {
        command.arg("--start-from").arg(format!("crate::{entry}"));
    }
    // Relative paths keep the recorded source name and destination stable.
    command.args(["--dest-file", DESTINATION, "--", "--edition", "2024"]);
    command.args([
        "--crate-name",
        "static_locks",
        "--crate-type",
        "lib",
        SOURCE,
    ]);
    output(&mut command);
    let fresh = fs::read_to_string(&destination).expect("the regenerated capture");
    if canonical(&fresh) == canonical(&committed) {
        // Keep the committed bytes when only the unordered table moved.
        fs::write(&destination, committed).expect("restore the committed capture");
    } else {
        panic!("the regenerated capture differs; review {DESTINATION} and the golden skeleton");
    }
}
