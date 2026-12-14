mod inputs;
mod process;

use std::{
    collections::BTreeSet,
    ffi::OsStr,
    fmt, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicBool, Ordering},
    time::Duration,
};

use inputs::{Sources, hash};
use process::{Cancellation, RunError};
use serde_json::{Value, json};
use tempfile::TempDir;

const VERSION: &str = "Agda version 2.8.0.2";
const TIMEOUT: Duration = Duration::from_secs(60);
const BOOTSTRAP: &str = "{-# OPTIONS --safe --cubical --two-level #-}\nmodule Bootstrap where\nopen import Agda.Builtin.Bool\nopen import Agda.Builtin.Nat\nopen import Agda.Builtin.Unit\nopen import Agda.Builtin.Sigma\nopen import Agda.Builtin.Cubical.Path\n";
const ARGUMENTS: &[&str] = &[
    "--no-libraries",
    "--trace-imports=3",
    "-i",
    ".",
    "Bootstrap.agda",
];
const INTERFACES: &[&str] = &[
    "lib/prim/Agda/Builtin/Bool.agdai",
    "lib/prim/Agda/Builtin/Cubical/Path.agdai",
    "lib/prim/Agda/Builtin/Nat.agdai",
    "lib/prim/Agda/Builtin/Sigma.agdai",
    "lib/prim/Agda/Builtin/Unit.agdai",
    "lib/prim/Agda/Primitive.agdai",
    "lib/prim/Agda/Primitive/Cubical.agdai",
];

#[derive(Debug)]
pub(crate) enum PreparationError {
    Io {
        operation: &'static str,
        source: io::Error,
    },
    InvalidInput(&'static str),
    ChangedInput(&'static str),
    UnexpectedOutput(&'static str),
    Process {
        stage: &'static str,
        source: RunError,
    },
    Json(serde_json::Error),
}

impl fmt::Display for PreparationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { operation, source } => write!(f, "{operation}: {source}"),
            Self::InvalidInput(reason) => f.write_str(reason),
            Self::ChangedInput(input) => write!(f, "input changed during preparation: {input}"),
            Self::UnexpectedOutput(stage) => write!(f, "unexpected Agda output: {stage}"),
            Self::Process { stage, source } => write!(f, "Agda {stage}: {source}"),
            Self::Json(source) => source.fmt(f),
        }
    }
}

impl std::error::Error for PreparationError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Process { source, .. } => Some(source),
            Self::Json(source) => Some(source),
            _ => None,
        }
    }
}

fn io_error(operation: &'static str) -> impl FnOnce(io::Error) -> PreparationError {
    move |source| PreparationError::Io { operation, source }
}

fn check_cancelled(cancelled: &AtomicBool) -> Result<(), PreparationError> {
    if cancelled.load(Ordering::Relaxed) {
        Err(PreparationError::Process {
            stage: "preparation",
            source: RunError::Cancelled,
        })
    } else {
        Ok(())
    }
}

// Construction requires a successful bootstrap and a complete, unchanged private tree.
struct PreparedBuiltins {
    storage: TempDir,
    record: Value,
}

impl PreparedBuiltins {
    fn prepare(
        executable: &Path,
        data: &Path,
        cancelled: &AtomicBool,
    ) -> Result<Self, PreparationError> {
        check_cancelled(cancelled)?;
        let executable = std::path::absolute(executable).map_err(io_error("resolve executable"))?;
        let executable = executable
            .into_os_string()
            .into_string()
            .map_err(|_| PreparationError::InvalidInput("native Agda path must be UTF-8"))?;
        let native = inputs::native_bytes(Path::new(&executable))?;
        let sources = Sources::snapshot(data)?;
        check_cancelled(cancelled)?;
        let storage = tempfile::Builder::new()
            .prefix("cubical-builtins-")
            .tempdir()
            .map_err(io_error("create private preparation directory"))?;
        let result = fs::canonicalize(storage.path())
            .map_err(io_error("resolve private preparation directory"))
            .and_then(|root| prepare_in(&root, &executable, &native, &sources, cancelled));
        match result {
            Ok(record) => Ok(Self { storage, record }),
            Err(error) => {
                storage
                    .close()
                    .map_err(io_error("remove failed preparation"))?;
                Err(error)
            }
        }
    }

    fn into_record(self) -> Result<String, PreparationError> {
        let record = serde_json::to_string_pretty(&self.record).map_err(PreparationError::Json);
        self.storage
            .close()
            .map_err(io_error("remove prepared builtin storage"))?;
        record.map(|mut record| {
            record.push('\n');
            record
        })
    }
}

fn command(executable: &str, root: &Path) -> Command {
    let mut command = Command::new(executable);
    command
        .env_clear()
        .env("Agda_datadir", root.join("data"))
        .env("HOME", root.join("home"))
        .env("TMPDIR", root.join("tmp"))
        .env("LANG", "C.UTF-8")
        .env("GHCRTS", "-M512m -K64m")
        .current_dir(root.join("project"));
    command
}

fn invoke(
    executable: &str,
    root: &Path,
    arguments: &[&str],
    stage: &'static str,
    cancelled: &AtomicBool,
) -> Result<Vec<u8>, PreparationError> {
    process::run(
        command(executable, root).args(arguments),
        cancelled,
        TIMEOUT,
    )
    .map_err(|source| PreparationError::Process { stage, source })
}

fn prepare_in(
    root: &Path,
    executable: &str,
    native: &[u8],
    sources: &Sources,
    cancelled: &AtomicBool,
) -> Result<Value, PreparationError> {
    for directory in ["data", "project", "home", "tmp"] {
        fs::create_dir(root.join(directory)).map_err(io_error("create preparation directory"))?;
    }
    let data = root.join("data");
    sources.materialize(&data)?;
    inputs::write_private(&root.join("project/Bootstrap.agda"), BOOTSTRAP.as_bytes())?;
    let expected_sources: BTreeSet<_> = include_str!("preparation/sources.txt")
        .lines()
        .map(str::to_owned)
        .collect();
    if inputs::paths(&data)? != expected_sources {
        return Err(PreparationError::UnexpectedOutput(
            "initial builtin tree is not source-only",
        ));
    }
    let version = invoke(executable, root, &["--version"], "version query", cancelled)?;
    let version = std::str::from_utf8(&version)
        .map_err(|_| PreparationError::UnexpectedOutput("version is not UTF-8"))?;
    if version.lines().next() != Some(VERSION) {
        return Err(PreparationError::UnexpectedOutput("expected Agda 2.8.0.2"));
    }
    let selected_data = invoke(
        executable,
        root,
        &["--print-agda-dir"],
        "data root query",
        cancelled,
    )?;
    let selected_data = std::str::from_utf8(&selected_data)
        .map_err(|_| PreparationError::UnexpectedOutput("data root is not UTF-8"))?;
    if Path::new(selected_data.trim_end_matches('\n')) != data {
        return Err(PreparationError::UnexpectedOutput(
            "checker did not select the private data root",
        ));
    }
    sources.verify(&data)?;
    if inputs::paths(&data)? != expected_sources {
        return Err(PreparationError::UnexpectedOutput(
            "builtin cache was populated during preflight",
        ));
    }
    invoke(executable, root, ARGUMENTS, "builtin bootstrap", cancelled)?;
    check_cancelled(cancelled)?;
    sources.verify(&data)?;
    let mut expected = expected_sources;
    expected.extend(INTERFACES.iter().map(|path| (*path).to_owned()));
    if inputs::paths(&data)? != expected {
        return Err(PreparationError::UnexpectedOutput(
            "derived builtin interface manifest",
        ));
    }
    let data_fd = inputs::root(&data)?;
    let mut total = 0;
    let mut interfaces = Vec::new();
    for path in INTERFACES {
        let bytes = inputs::read(inputs::beneath(&data_fd, path)?, inputs::INTERFACE_BYTES)?;
        total += bytes.len();
        if bytes.is_empty() || total > 16 * 1024 * 1024 {
            return Err(PreparationError::UnexpectedOutput(
                "empty or oversized derived interfaces",
            ));
        }
        interfaces.push(json!({"path": path, "bytes": bytes.len(), "sha256": hash(&bytes)}));
    }
    let project_fd = inputs::root(&root.join("project"))?;
    if inputs::read(
        inputs::beneath(&project_fd, "Bootstrap.agda")?,
        BOOTSTRAP.len(),
    )? != BOOTSTRAP.as_bytes()
    {
        return Err(PreparationError::ChangedInput("bootstrap source"));
    }
    if inputs::native_bytes(Path::new(executable))? != native {
        return Err(PreparationError::ChangedInput("observed native executable"));
    }
    check_cancelled(cancelled)?;
    Ok(json!({
        "format": "cubical-builtin-preparation-v1",
        "status": "prepared",
        "authority": "local preparation observation; not a proof receipt or complete toolchain identity",
        "checker": {"version": VERSION, "version_output": version, "observed_executable": executable, "observed_executable_sha256": hash(native)},
        "sources": sources.record(),
        "bootstrap": {"source": BOOTSTRAP, "sha256": hash(BOOTSTRAP.as_bytes()), "arguments": ARGUMENTS},
        "environment": {"inherit": false, "Agda_datadir": "<private>/data", "HOME": "<private>/home", "TMPDIR": "<private>/tmp", "LANG": "C.UTF-8", "GHCRTS": "-M512m -K64m"},
        "initial_interfaces": [],
        "derived_interfaces": interfaces,
        "limits": {"seconds_per_process": TIMEOUT.as_secs(), "bytes_per_output_stream": 65536}
    }))
}

pub(crate) struct PreparedObservation {
    record: String,
    cancellation: Cancellation,
}

impl PreparedObservation {
    pub(crate) fn publish(self, output: &mut impl Write) -> Result<(), PreparationError> {
        self.cancellation.begin_publication();
        // This load commits completed preparation; subsequent signals retain
        // their default disposition through output publication.
        check_cancelled(self.cancellation.flag())?;
        output
            .write_all(self.record.as_bytes())
            .map_err(io_error("publish preparation observation"))?;
        output
            .flush()
            .map_err(io_error("flush preparation observation"))
    }
}

pub(crate) fn prepare_record(
    executable: &OsStr,
    data: &OsStr,
) -> Result<PreparedObservation, PreparationError> {
    let cancellation =
        Cancellation::register().map_err(io_error("register preparation cancellation"))?;
    let prepared = PreparedBuiltins::prepare(
        &PathBuf::from(executable),
        &PathBuf::from(data),
        cancellation.flag(),
    )?;
    let record = prepared.into_record()?;
    Ok(PreparedObservation {
        record,
        cancellation,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::ffi::OsStrExt;

    #[test]
    fn non_utf8_executable_paths_are_refused_before_io_or_export() {
        let storage = tempfile::tempdir().unwrap();
        let executable = storage.path().join(OsStr::from_bytes(b"agda-\xff"));
        #[cfg(target_os = "linux")]
        fs::write(&executable, b"not executed").unwrap();
        assert!(matches!(
            PreparedBuiltins::prepare(
                &executable,
                &storage.path().join("missing"),
                &AtomicBool::new(false)
            ),
            Err(PreparationError::InvalidInput(
                "native Agda path must be UTF-8"
            ))
        ));
    }
}
