//! The CLI parses source on its main thread, in recursion bounded by Vav's
//! fragment depth. Run with at most 1 MiB of main-thread stack, it emits one of
//! the deepest sources Vav admits and refuses one of the deepest sources syn
//! would parse with a diagnostic instead of dying by signal. This test has no
//! harness, so its main thread lowers the stack limit the CLI inherits; rustix
//! exposes that limit on Linux and macOS.

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn main() {
    use rustix::process::{Resource, Rlimit, getrlimit, setrlimit};
    use std::{os::unix::process::ExitStatusExt, process::Command};

    const CONTRACT: &str =
        "#[issy::settle(module = \"VavBoolSpec\", predicate = \"Meet\", proof = \"meet\")]";
    // Thirty `if`s nested in conditions; the innermost `else` tail is at
    // Vav's admitted depth 31.
    let condition = format!("{}x{}", "if ".repeat(30), " { x } else { x }".repeat(30));
    let admitted = format!(
        "{CONTRACT} fn f(x: ::core::primitive::bool) -> ::core::primitive::bool {{ {condition} }}"
    );
    // 61 references in 32 nested groups, which syn needs about 2.8 MiB to parse.
    let mut referent = String::new();
    for slot in 0..=32 {
        referent += &"& ".repeat(61 / 33 + usize::from(slot < 61 % 33));
        if slot < 32 {
            referent.push('(');
        }
    }
    let refused = format!("{CONTRACT} fn f() -> {referent}T{} {{}}", ")".repeat(32));
    // Removed on return and when an assertion unwinds.
    let directory = tempfile::tempdir().unwrap();
    let write = |name: &str, text: &str| {
        let path = directory.path().join(name);
        std::fs::write(&path, text).unwrap();
        path
    };
    let (admitted, refused) = (
        write("admitted.rs", &admitted),
        write("refused.rs", &refused),
    );

    // `None` is unlimited. The hard limit is kept, and the soft limit only falls.
    let inherited = getrlimit(Resource::Stack);
    let current = [inherited.current, inherited.maximum, Some(1 << 20)]
        .into_iter()
        .flatten()
        .min();
    setrlimit(
        Resource::Stack,
        Rlimit {
            current,
            maximum: inherited.maximum,
        },
    )
    .expect("lower the soft stack limit");
    assert_eq!(getrlimit(Resource::Stack).current, current);

    let emit = |source: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_issy"))
            .args(["settle", "emit"])
            .arg(source)
            .output()
            .expect("run the issy command line")
    };
    let output = emit(&admitted);
    assert_eq!(output.status.signal(), None, "the CLI died by signal");
    assert!(output.status.success(), "{output:?}");
    assert!(
        String::from_utf8(output.stdout)
            .unwrap()
            .contains("module ")
    );

    let output = emit(&refused);
    assert_eq!(output.status.signal(), None, "the CLI died by signal");
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert_eq!(
        String::from_utf8(output.stderr).unwrap().lines().next(),
        Some("issy: Belle Vav admission: expected ::core::primitive::bool")
    );
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn main() {}
