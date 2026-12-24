//! Replays `fuzz/regressions/<target>/` through the oracles the libFuzzer targets run.
//!
//! The crate's sources are compiled in, not linked, because only `cfg(test)` or `cfg(fuzzing)`
//! opens the private steps some targets drive. libtest would also run every unit test in them
//! again, hence `harness = false`. Arguments select targets as they select tests in libtest.

// Two targets each mount `fuzz/support/accounts.rs`, as they must to build alone.
#![allow(clippy::duplicate_mod)]

use std::{
    collections::BTreeSet,
    env, fs,
    panic::catch_unwind,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

// The targets name the crate from outside.
extern crate self as wolfgang_mcp;

#[allow(dead_code, unused_imports)]
#[path = "../src/lib.rs"]
mod sources;
pub use sources::*;

macro_rules! targets {
    ($($name:ident)*) => {
        #[path = "../fuzz/fuzz_targets"]
        mod targets {
            $(pub mod $name;)*
        }

        const TARGETS: &[(&str, fn(&[u8]))] = &[$((stringify!($name), targets::$name::oracle)),*];
    };
}

targets! {
    bounded_line_chunking
    canon_numbers
    den_seal_tape
    firewall_raw_lines
    frame_lexemes
    frame_round_trip
    frame_salvage_agreement
    frame_salvage_model
    inspect_content
    ledger_catch_up
    policy_from_bytes
    policy_metamorphic
    policy_model
    receipt_log_tape
    receipt_tail_grammar
    roster_review_tape
    seal_ref_from_bytes
    sealed_indistinguishable
    strict_bytes
    strict_spellings
}

fn main() -> ExitCode {
    selection_follows_libtest();
    let selection = match Selection::parse(env::args().skip(1)) {
        Ok(selection) => selection,
        Err(error) => {
            eprintln!("error: {error}");
            return ExitCode::FAILURE;
        }
    };
    let selected = TARGETS.iter().filter(|(name, _)| selection.takes(name));
    if selection.list {
        for (target, _) in selected {
            println!("{target}: test");
        }
        return ExitCode::SUCCESS;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("fuzz");
    every_target_is_listed(&root);

    let mut failures = 0;
    for (target, oracle) in selected {
        let inputs = entries(&root.join("regressions").join(target));
        assert!(!inputs.is_empty(), "{target} has inputs to replay");
        let started = Instant::now();
        for input in &inputs {
            let data = fs::read(input).expect("an input reads");
            if catch_unwind(|| oracle(&data)).is_err() {
                eprintln!("FAILED {}", input.display());
                failures += 1;
            }
        }
        println!(
            "{target}: {} inputs in {:.2?}",
            inputs.len(),
            started.elapsed()
        );
    }
    if failures > 0 {
        eprintln!("{failures} inputs failed");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

/// What the arguments ask for.
#[derive(Default)]
struct Selection {
    filters: Vec<String>,
    skips: Vec<String>,
    exact: bool,
    /// Only what is ignored, which no target is.
    ignored: bool,
    list: bool,
}

impl Selection {
    /// Refuses what it does not know: running more or less than asked for would pass unnoticed.
    fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut selection = Self::default();
        let mut include_ignored = false;
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--exact" => selection.exact = true,
                "--ignored" => selection.ignored = true,
                "--include-ignored" => include_ignored = true,
                "--list" => selection.list = true,
                // Only how the rest is shown.
                "--nocapture" | "--no-capture" | "--show-output" | "--quiet" | "-q" | "--test" => {}
                option if option.starts_with('-') => {
                    let (name, value) = match option.split_once('=') {
                        Some((name, value)) => (name, Some(value.to_owned())),
                        None => (option, args.next()),
                    };
                    let is_skip = name == "--skip";
                    // The others say how the rest is run or shown.
                    let others = ["--test-threads", "--color", "--format", "--logfile", "-Z"];
                    if !is_skip && !others.contains(&name) {
                        return Err(format!("unknown argument {option}"));
                    }
                    let value = value.ok_or_else(|| format!("{name} needs a value"))?;
                    if is_skip {
                        selection.skips.push(value);
                    }
                }
                _ => selection.filters.push(arg),
            }
        }
        if selection.ignored && include_ignored {
            return Err("--ignored and --include-ignored exclude each other".to_owned());
        }
        Ok(selection)
    }

    fn takes(&self, name: &str) -> bool {
        let is_meant = |filter: &String| {
            if self.exact {
                name == filter
            } else {
                name.contains(filter.as_str())
            }
        };
        !self.ignored
            && (self.filters.is_empty() || self.filters.iter().any(is_meant))
            && !self.skips.iter().any(is_meant)
    }
}

/// Checked at every start, as nothing else here is a test of its own.
fn selection_follows_libtest() {
    let taken = |args: &[&str]| -> Vec<&str> {
        let selection = Selection::parse(args.iter().map(|&arg| arg.to_owned())).unwrap();
        let names = ["strict_bytes", "strict_spellings", "canon_numbers"];
        names
            .into_iter()
            .filter(|name| selection.takes(name))
            .collect()
    };
    let strict = ["strict_bytes", "strict_spellings"];
    assert_eq!(taken(&[]).len(), 3);
    assert_eq!(taken(&["strict"]), strict);
    assert_eq!(taken(&["bytes", "spell"]), strict);
    assert_eq!(
        taken(&["--exact", "strict_bytes", "strict"]),
        ["strict_bytes"]
    );
    for skip in [&["--skip", "canon"][..], &["--skip=canon"]] {
        assert_eq!(taken(skip), strict);
    }
    assert_eq!(taken(&["strict", "--skip", "bytes"]), ["strict_spellings"]);
    assert_eq!(
        taken(&["--test-threads", "4", "--nocapture", "strict"]),
        strict
    );
    assert!(taken(&["--ignored"]).is_empty() && taken(&["nothing"]).is_empty());
    assert_eq!(taken(&["--include-ignored"]).len(), 3);
    for bad in [
        &["--shuffled"][..],
        &["--skip"],
        &["--ignored=false"],
        &["--list=false"],
        &["--exact=true"],
        &["--ignored", "--include-ignored"],
    ] {
        assert!(Selection::parse(bad.iter().map(|&arg| arg.to_owned())).is_err());
    }
}

/// A target left out of the list, or inputs under a name no target has, would never be replayed.
fn every_target_is_listed(root: &Path) {
    let names = |dir: &str| -> BTreeSet<String> {
        let entries = entries(&root.join(dir));
        let names = entries.iter().map(|path| path.file_name().unwrap());
        names
            .map(|name| name.to_str().unwrap().to_owned())
            .collect()
    };
    let listed: BTreeSet<String> = TARGETS.iter().map(|(name, _)| (*name).to_owned()).collect();
    let sources: BTreeSet<String> = listed.iter().map(|name| format!("{name}.rs")).collect();
    assert_eq!(
        names("fuzz_targets"),
        sources,
        "every fuzz target is listed"
    );
    assert_eq!(
        names("regressions"),
        listed,
        "every target has a folder of inputs"
    );
}

/// The entries of `dir`, sorted, dotfiles left out.
fn entries(dir: &Path) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.expect("an entry reads").path())
        .filter(|path| !path.file_name().unwrap().to_str().unwrap().starts_with('.'))
        .collect();
    paths.sort();
    paths
}
