//! Command emission and source-refusal regressions.

use std::{path::Path, process::Command};

/// The `cli` feature adds the binary and no library items: were `issy::belle`
/// or `issy::vav` exported, these paths would be ambiguous between the globs.
#[cfg(not(any(feature = "belle", feature = "vav")))]
mod library_surface {
    #[allow(unused_imports)]
    use issy::*;
    use probe::*;
    mod probe {
        pub mod belle {
            pub const ABSENT: () = ();
        }
        pub mod vav {
            pub const ABSENT: () = ();
        }
    }
    const _: () = belle::ABSENT;
    const _: () = vav::ABSENT;
}

#[test]
#[cfg(unix)]
fn saved_artifacts_are_checked_without_claiming_a_proof() {
    use std::{fs, path::PathBuf};

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let directory =
        std::env::temp_dir().join(format!("cubical-encoding-test-{}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let scratch = Scratch(directory);
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/meet.rs");
    let emitted = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "emit"])
        .arg(&source)
        .output()
        .unwrap();
    assert!(emitted.status.success());
    let artifact = scratch.0.join("generated.agda");
    fs::write(&artifact, &emitted.stdout).unwrap();
    let checked = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "check-encoding"])
        .arg(&source)
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(checked.status.success());
    assert!(checked.stderr.is_empty());
    assert_eq!(
        checked.stdout,
        b"encoding matches admitted source; Agda proof unchecked\n"
    );

    let generated = String::from_utf8(emitted.stdout).unwrap();
    let altered = generated.replace("a0 ∷ a1 ∷ []", "a1 ∷ a0 ∷ []");
    fs::write(&artifact, altered).unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "check-encoding"])
        .arg(&source)
        .arg(&artifact)
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(1));
    assert!(refused.stdout.is_empty());
    assert!(
        String::from_utf8(refused.stderr)
            .unwrap()
            .contains("declaration differs")
    );

    let input = scratch.0.join("input.rs");
    let valid_source = fs::read(&source).unwrap();
    for (source_bytes, artifact_bytes, expected) in [
        (
            vec![b'x'; 64 * 1024 + 1],
            vec![b'x'; 256 * 1024 + 1],
            "source exceeds 64 KiB",
        ),
        (
            b"fn missing_contract() {}".to_vec(),
            vec![b'x'; 256 * 1024 + 1],
            "generated Agda exceeds 256 KiB",
        ),
        (
            b"fn missing_contract() {}".to_vec(),
            b"wrong source identity and layout".to_vec(),
            "expected exactly one #[issy::settle(...)]",
        ),
        (
            valid_source,
            b"wrong source identity and layout".to_vec(),
            "generated Agda source identity differs from the exact input bytes",
        ),
    ] {
        fs::write(&input, source_bytes).unwrap();
        fs::write(&artifact, artifact_bytes).unwrap();
        let refused = Command::new(env!("CARGO_BIN_EXE_issy"))
            .args(["settle", "check-encoding"])
            .arg(&input)
            .arg(&artifact)
            .output()
            .unwrap();
        assert_eq!(refused.status.code(), Some(1));
        assert!(refused.stdout.is_empty());
        assert_eq!(
            String::from_utf8(refused.stderr).unwrap(),
            format!("issy: {expected}\n")
        );
    }
}

#[test]
#[cfg(unix)]
fn emits_the_compiled_fixture() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/meet.rs");
    let output = Command::new(env!("CARGO_BIN_EXE_issy"))
        .args(["settle", "emit"])
        .arg(source)
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("-- vav boolean-v2; source-sha256: "));
    assert!(
        text.contains("obligation : Spec.Meet implementation\nobligation = Spec.meet-contract")
    );
}

#[test]
fn usage_and_source_refusals_publish_no_obligation() {
    let invalid = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/bin/issy/main.rs");
    let invalid = invalid.to_str().unwrap();
    // Usage errors exit 2 and source refusals exit 1.
    for (arguments, code) in [
        (vec![], 2),
        (vec!["verify"], 2),
        (vec!["settle"], 2),
        (vec!["settle", "emit"], 2),
        (vec!["emit", invalid], 2),
        (vec!["rzk", "check-encoding", invalid], 2),
        (vec!["help", "settle"], 2),
        (vec!["--version", "settle"], 2),
        (vec!["settle", "emit", invalid], 1),
        (vec!["settle", "check-encoding"], 2),
        (vec!["settle", "check-encoding", invalid], 2),
        (vec!["settle", "check-encoding", invalid, invalid], 1),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_issy"))
            .args(&arguments)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(code), "{arguments:?}");
        assert!(output.stdout.is_empty());
        let diagnostic = String::from_utf8(output.stderr).unwrap();
        assert!(diagnostic.starts_with("issy: "));
        assert_eq!(diagnostic.starts_with("issy: usage: "), code == 2);
    }
}

#[test]
fn help_and_version_print_to_stdout() {
    for arguments in [["help"], ["-h"], ["--help"], ["--version"]] {
        let output = Command::new(env!("CARGO_BIN_EXE_issy"))
            .args(arguments)
            .output()
            .unwrap();
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let text = String::from_utf8(output.stdout).unwrap();
        if arguments == ["--version"] {
            assert_eq!(text, concat!("issy ", env!("CARGO_PKG_VERSION"), "\n"));
        } else {
            assert!(text.starts_with("usage: issy settle emit <function.rs>\n"));
            assert!(text.contains("issy agda prepare-builtins"));
        }
    }
}
