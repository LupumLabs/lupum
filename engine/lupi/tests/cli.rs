//! The `lupi` program as a user runs it.

use std::net::TcpListener;
use std::process::{Command, Output};

fn lupi(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lupi"))
        .args(args)
        .env_remove("LUPUM_URL")
        .env_remove("LUPOS_URL")
        .env_remove("LUPUM_API_TOKEN")
        .output()
        .unwrap()
}

#[test]
fn version_flags_print_the_package_version() {
    let expected = format!("lupi {} (https://lupum.io/)\n", env!("CARGO_PKG_VERSION"));
    for flag in ["--version", "-V"] {
        let out = lupi(&[flag]);
        assert!(out.status.success());
        assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
        assert!(out.stderr.is_empty());
    }
}

#[test]
fn help_names_the_environment_and_the_default_url() {
    let out = lupi(&["--help"]);
    assert!(out.status.success());
    let help = String::from_utf8(out.stdout).unwrap();
    for expected in ["LUPUM_URL", "LUPUM_API_TOKEN", "http://127.0.0.1:8080"] {
        assert!(help.contains(expected), "{help}");
    }
}

#[test]
fn errors_read_as_text_and_exit_with_one() {
    let out = lupi(&["--bogus"]);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.starts_with("lupi: unknown argument \"--bogus\"\n\nlupi: live terminal monitor"),
        "{stderr}"
    );

    let out = lupi(&["--mcp-call", "tool\n\u{1b}[2J", "{"]);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.starts_with(r#"lupi: invalid JSON arguments for --mcp-call "tool\n\u{1b}[2J": "#),
        "{stderr:?}"
    );

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let hangs_up = listener.local_addr().unwrap();
    std::thread::spawn(move || drop(listener.accept()));
    let out = lupi(&["--url", &format!("http://{hangs_up}"), "--policy"]);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.starts_with("lupi: gateway transport error: "),
        "{stderr}"
    );
}
