use std::io::{self, Read};
use std::process::ExitCode;

#[derive(Debug)]
enum Refusal {
    Utf8,
    Toml { line: usize, column: usize },
    Include,
    BuildShape,
    BuildCompiler,
    EnvShape,
    EnvNameShape,
    EnvCompiler,
    TargetShape,
    TargetCompiler,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Utf8 => write!(output, "Cargo configuration is not UTF-8"),
            Self::Toml { line, column } => write!(
                output,
                "malformed TOML Cargo configuration at line {line}, column {column}"
            ),
            Self::Include => write!(output, "Cargo configuration includes another file"),
            Self::BuildShape => write!(output, "Cargo configuration build is not iterable"),
            Self::BuildCompiler => write!(output, "compiler override in Cargo configuration build"),
            Self::EnvShape => write!(output, "Cargo configuration env is not iterable"),
            Self::EnvNameShape => write!(output, "Cargo configuration env name is not a string"),
            Self::EnvCompiler => write!(output, "compiler environment in Cargo configuration"),
            Self::TargetShape => write!(output, "Cargo configuration target must be a table"),
            Self::TargetCompiler => write!(output, "target compiler flags in Cargo configuration"),
        }
    }
}

fn compiler_override(name: &str) -> bool {
    matches!(
        name,
        "RUSTC"
            | "RUSTC_WRAPPER"
            | "RUSTC_WORKSPACE_WRAPPER"
            | "RUSTC_BOOTSTRAP"
            | "CARGO_BUILD_RUSTC"
            | "CARGO_BUILD_RUSTC_WRAPPER"
            | "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER"
            | "RUSTFLAGS"
            | "CARGO_ENCODED_RUSTFLAGS"
            | "CARGO_BUILD_RUSTFLAGS"
            | "CHARON_TOOLCHAIN_IS_IN_PATH"
    ) || (name.starts_with("CARGO_TARGET_") && name.ends_with("_RUSTFLAGS"))
}

fn parse_location(source: &str, offset: usize) -> (usize, usize) {
    let mut end = offset.min(source.len());
    while !source.is_char_boundary(end) {
        end -= 1;
    }
    let prefix = &source[..end];
    let line = prefix.bytes().filter(|byte| *byte == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
    (line, column)
}

fn check(raw: &[u8]) -> Result<(), Refusal> {
    let source = std::str::from_utf8(raw).map_err(|_| Refusal::Utf8)?;
    // The legacy byte decoder preserves this prefix and tomllib rejects it.
    // toml_edit would strip it, so retain the existing encoding boundary here.
    if source.starts_with('\u{feff}') {
        return Err(Refusal::Toml { line: 1, column: 1 });
    }
    let config: toml::Table = source.parse().map_err(|error: toml::de::Error| {
        let (line, column) = parse_location(source, error.span().map_or(0, |span| span.start));
        // Displaying the parser error would echo a possibly secret source line.
        Refusal::Toml { line, column }
    })?;

    if config.contains_key("include") {
        return Err(Refusal::Include);
    }
    if let Some(value) = config.get("build") {
        let keys = [
            "rustc",
            "rustc-wrapper",
            "rustc-workspace-wrapper",
            "rustflags",
        ];
        // Preserve Python membership for tables, strings and arrays. This is
        // a compiler-override policy, not a Cargo configuration validator.
        let controlled = match value {
            toml::Value::Table(build) => keys.iter().any(|key| build.contains_key(*key)),
            toml::Value::String(build) => keys.iter().any(|key| build.contains(*key)),
            toml::Value::Array(build) => keys
                .iter()
                .any(|key| build.iter().any(|value| value.as_str() == Some(*key))),
            _ => return Err(Refusal::BuildShape),
        };
        if controlled {
            return Err(Refusal::BuildCompiler);
        }
    }
    if let Some(value) = config.get("env") {
        let controlled = match value {
            toml::Value::Table(environment) => {
                environment.keys().any(|name| compiler_override(name))
            }
            // Python iterates individual characters, none of which is a
            // controlled multi-character compiler variable name.
            toml::Value::String(_) => false,
            toml::Value::Array(environment) => {
                let mut controlled = false;
                for name in environment {
                    let name = name.as_str().ok_or(Refusal::EnvNameShape)?;
                    if compiler_override(name) {
                        controlled = true;
                        break;
                    }
                }
                controlled
            }
            _ => return Err(Refusal::EnvShape),
        };
        if controlled {
            return Err(Refusal::EnvCompiler);
        }
    }
    if let Some(value) = config.get("target") {
        let targets = value.as_table().ok_or(Refusal::TargetShape)?;
        for value in targets.values() {
            if value
                .as_table()
                .is_some_and(|target| target.contains_key("rustflags"))
            {
                return Err(Refusal::TargetCompiler);
            }
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    if std::env::args_os().len() != 1 {
        eprintln!("error: Cargo policy helper accepts only TOML on stdin");
        return ExitCode::from(2);
    }
    let mut raw = Vec::new();
    if io::stdin().read_to_end(&mut raw).is_err() {
        eprintln!("error: could not read Cargo configuration from stdin");
        return ExitCode::FAILURE;
    }
    match check(&raw) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}
