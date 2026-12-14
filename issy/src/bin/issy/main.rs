//! The `issy` command line: source-bound Agda/Rzk emission, Agda proof inputs,
//! and local builtin preparation.

mod artifact;
mod bundle;
#[cfg(any(target_os = "linux", target_os = "macos"))]
mod preparation;
mod rzk;
mod source;

use std::{
    env,
    error::Error as StdError,
    ffi::{OsStr, OsString},
    fmt,
    io::{self, Read, Write},
    process::ExitCode,
};

use artifact::{ArtifactError, MAX_SOURCE_BYTES, Source, SourceError};
use belle::frontend::contract::{MAX_AGDA_BYTES, ModuleName};
use bundle::{Bundle, BundleError, MAX_MODULE_BYTES, MAX_MODULES, Modules};

const USAGE: &str = "usage: issy settle emit <function.rs>
       issy settle check-encoding <function.rs> <generated.agda>
       issy settle bundle <function.rs> <generated.agda> --module <Name> <file.agda> ...
       issy rzk emit <function.rs>
       issy rzk check-encoding <function.rs> <generated.rzk>
       issy agda prepare-builtins <native-agda> <agda-data-root>
       issy help | -h | --help | --version";

#[derive(Debug)]
enum Error {
    /// Arguments that name no command; it exits with status 2.
    Usage,
    Source(SourceError),
    Artifact(ArtifactError),
    Bundle(BundleError),
    Rzk(rzk::ArtifactError),
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Preparation(preparation::PreparationError),
    Json(serde_json::Error),
    Io(io::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage => output.write_str(USAGE),
            Self::Source(error) => error.fmt(output),
            Self::Artifact(error) => error.fmt(output),
            Self::Bundle(error) => error.fmt(output),
            Self::Rzk(error) => error.fmt(output),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            Self::Preparation(error) => error.fmt(output),
            Self::Json(error) => error.fmt(output),
            Self::Io(error) => error.fmt(output),
        }
    }
}

impl StdError for Error {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        match self {
            Self::Usage => None,
            Self::Source(error) => Some(error),
            Self::Artifact(error) => Some(error),
            Self::Bundle(error) => Some(error),
            Self::Rzk(error) => Some(error),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            Self::Preparation(error) => Some(error),
            Self::Json(error) => Some(error),
            Self::Io(error) => Some(error),
        }
    }
}

enum Input {
    Rust,
    Agda,
    Rzk,
    Module,
}

impl Input {
    fn read(self, path: &OsStr) -> Result<String, Error> {
        let (limit, refusal) = match self {
            Self::Rust => (
                MAX_SOURCE_BYTES as u64,
                Error::Source(SourceError::ByteLimit),
            ),
            Self::Agda => (
                MAX_AGDA_BYTES as u64,
                Error::Artifact(ArtifactError::ByteLimit),
            ),
            Self::Rzk => (
                rzk::MAX_RZK_BYTES as u64,
                Error::Rzk(rzk::ArtifactError::ByteLimit),
            ),
            Self::Module => (
                MAX_MODULE_BYTES as u64,
                Error::Bundle(BundleError::ModuleByteLimit),
            ),
        };
        let file = source::open(path).map_err(Error::Io)?;
        let mut input = String::new();
        file.take(limit + 1)
            .read_to_string(&mut input)
            .map_err(Error::Io)?;
        if input.len() as u64 > limit {
            return Err(refusal);
        }
        Ok(input)
    }
}

fn write_output(text: &str) -> Result<(), Error> {
    let mut output = io::stdout().lock();
    output.write_all(text.as_bytes()).map_err(Error::Io)?;
    output.flush().map_err(Error::Io)
}

/// A parsed command line.
enum Command {
    Help,
    Version,
    /// `issy agda prepare-builtins`
    PrepareBuiltins {
        executable: OsString,
        data: OsString,
    },
    /// `issy settle emit`
    Emit(OsString),
    /// `issy rzk emit`
    EmitRzk(OsString),
    /// `issy rzk check-encoding`
    CheckRzk {
        source: OsString,
        artifact: OsString,
    },
    /// `issy settle check-encoding`
    CheckEncoding {
        source: OsString,
        artifact: OsString,
    },
    /// `issy settle bundle`
    Bundle {
        source: OsString,
        artifact: OsString,
        modules: Vec<(ModuleName, OsString)>,
    },
}

impl Command {
    fn parse(mut arguments: impl Iterator<Item = OsString>) -> Result<Self, Error> {
        let group = arguments.next().ok_or(Error::Usage)?;
        if matches!(group.to_str(), Some("help" | "-h" | "--help" | "--version")) {
            if arguments.next().is_some() {
                return Err(Error::Usage);
            }
            return Ok(if group == "--version" {
                Self::Version
            } else {
                Self::Help
            });
        }
        let command = arguments.next().ok_or(Error::Usage)?;
        let (settle, rzk) = (group == "settle", group == "rzk");
        let source = arguments.next().ok_or(Error::Usage)?;
        if settle && command == "emit" && arguments.next().is_none() {
            return Ok(Self::Emit(source));
        }
        if rzk && command == "emit" && arguments.next().is_none() {
            return Ok(Self::EmitRzk(source));
        }
        let artifact = arguments.next().ok_or(Error::Usage)?;
        if rzk && command == "check-encoding" && arguments.next().is_none() {
            return Ok(Self::CheckRzk { source, artifact });
        }
        if group == "agda" && command == "prepare-builtins" && arguments.next().is_none() {
            return Ok(Self::PrepareBuiltins {
                executable: source,
                data: artifact,
            });
        }
        if settle && command == "check-encoding" && arguments.next().is_none() {
            return Ok(Self::CheckEncoding { source, artifact });
        }
        if !(settle && command == "bundle") {
            return Err(Error::Usage);
        }
        let mut modules = Vec::new();
        while let Some(option) = arguments.next() {
            if option != "--module" {
                return Err(Error::Usage);
            }
            if modules.len() == MAX_MODULES {
                return Err(Error::Bundle(BundleError::ModuleLimit));
            }
            let name = arguments.next().ok_or(Error::Usage)?;
            let name = name
                .to_str()
                .and_then(ModuleName::parse)
                .ok_or(Error::Bundle(BundleError::InvalidModule))?;
            let path = arguments.next().ok_or(Error::Usage)?;
            modules.push((name, path));
        }
        if modules.is_empty() {
            return Err(Error::Usage);
        }
        Ok(Self::Bundle {
            source,
            artifact,
            modules,
        })
    }
}

fn run(command: Command) -> Result<(), Error> {
    match command {
        Command::Help => write_output(&format!("{USAGE}\n")),
        Command::Version => write_output(concat!("issy ", env!("CARGO_PKG_VERSION"), "\n")),
        Command::PrepareBuiltins { executable, data } => prepare_builtins(&executable, &data),
        Command::Emit(path) => {
            let source = Source::parse(Input::Rust.read(&path)?).map_err(Error::Source)?;
            let artifact = source.emit().map_err(Error::Artifact)?;
            write_output(artifact.as_str())
        }
        Command::EmitRzk(path) => {
            let source = rzk::Source::parse(Input::Rust.read(&path)?).map_err(Error::Source)?;
            let artifact = source.emit().map_err(Error::Rzk)?;
            write_output(artifact.as_str())
        }
        Command::CheckRzk { source, artifact } => {
            let source = rzk::Source::parse(Input::Rust.read(&source)?).map_err(Error::Source)?;
            let text = Input::Rzk.read(&artifact)?;
            let _checked = source.check(&text).map_err(Error::Rzk)?;
            write_output("Rzk module matches admitted source; Rzk proof unchecked\n")
        }
        Command::CheckEncoding { source, artifact } => {
            let source = Input::Rust.read(&source)?;
            let artifact = Input::Agda.read(&artifact)?;
            let source = Source::parse(source).map_err(Error::Source)?;
            let _checked = source.check(&artifact).map_err(Error::Artifact)?;
            write_output("encoding matches admitted source; Agda proof unchecked\n")
        }
        Command::Bundle {
            source,
            artifact,
            modules,
        } => {
            let source = Input::Rust.read(&source)?;
            let artifact = Input::Agda.read(&artifact)?;
            let source = Source::parse(source).map_err(Error::Source)?;
            let checked = source.check(&artifact).map_err(Error::Artifact)?;
            let mut inputs = Modules::default();
            for (name, path) in modules {
                inputs
                    .insert(name, Input::Module.read(&path)?)
                    .map_err(Error::Bundle)?;
            }
            let bundle = Bundle::new(checked, inputs).map_err(Error::Bundle)?;
            write_output(&bundle.json().map_err(Error::Json)?)
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn prepare_builtins(executable: &OsStr, data: &OsStr) -> Result<(), Error> {
    let record = preparation::prepare_record(executable, data).map_err(Error::Preparation)?;
    record
        .publish(&mut io::stdout().lock())
        .map_err(Error::Preparation)
}

// Elsewhere the command is a refusal with status 1, not a usage error. No test
// host reaches this branch.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn prepare_builtins(_: &OsStr, _: &OsStr) -> Result<(), Error> {
    Err(Error::Io(io::Error::new(
        io::ErrorKind::Unsupported,
        "builtin preparation currently requires Linux or macOS",
    )))
}

// Source parsing runs Vav's fragment parser, whose recursion is depth-bounded,
// and no syn grammar, so the main thread's stack suffices.
fn main() -> ExitCode {
    match Command::parse(env::args_os().skip(1)).and_then(run) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("issy: {error}");
            ExitCode::from(if matches!(error, Error::Usage) { 2 } else { 1 })
        }
    }
}
