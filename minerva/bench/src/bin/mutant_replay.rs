//! Replays catalogued semantic mutants inside their named test scopes.

use std::collections::BTreeSet;
use std::env;
use std::ffi::OsString;
use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Output, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::Deserialize;

const CATALOG_PATH: &str = "minerva/assurance/mutant-catalog.toml";
const MINERVA_SOURCE_DIR: &str = "minerva/src";
const MUTATION_SEED: &str = "221";

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("mutant replay: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), Error> {
    let request = Request::parse(env::args_os().skip(1))?;
    let root = repository_root()?;
    let catalog = Catalog::load(&root.join(CATALOG_PATH))?;
    catalog.validate(&root)?;

    if request.list {
        for mutant in &catalog.mutant {
            println!("{}\t{}", mutant.id, mutant.killer_scope);
        }
        return Ok(());
    }

    let selected = catalog.select(&request.ids)?;
    if request.check {
        println!("checked {} catalogued mutants", selected.len());
        return Ok(());
    }

    let mut worktree = ScratchWorktree::create(&root)?;
    let scopes: BTreeSet<_> = selected
        .iter()
        .map(|mutant| mutant.killer_scope.as_str())
        .collect();
    for scope in scopes {
        worktree.preflight(scope)?;
        worktree.restore()?;
    }
    println!("mutant\tresult\tduration");
    for mutant in selected {
        let started = Instant::now();
        let result = worktree.replay(mutant);
        worktree.restore()?;
        match result {
            Ok(()) => println!("{}\tkilled\t{}", mutant.id, Elapsed(started.elapsed())),
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

#[derive(Debug, Default)]
struct Request {
    check: bool,
    list: bool,
    ids: BTreeSet<String>,
}

impl Request {
    fn parse(args: impl Iterator<Item = OsString>) -> Result<Self, Error> {
        let mut request = Self::default();
        for argument in args {
            let argument = argument
                .into_string()
                .map_err(|_| Error::Usage("arguments must be UTF-8"))?;
            match argument.as_str() {
                "--check" => request.check = true,
                "--list" => request.list = true,
                "--help" | "-h" => {
                    println!("usage: mutant_replay [--check | --list] [MUTANT_ID ...]");
                    std::process::exit(0);
                }
                option if option.starts_with('-') => {
                    return Err(Error::Owned(format!("unknown option `{option}`")));
                }
                id => {
                    let _ = request.ids.insert(id.to_owned());
                }
            }
        }
        if request.check && request.list {
            return Err(Error::Usage("--check and --list are mutually exclusive"));
        }
        Ok(request)
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    mutant: Vec<Mutant>,
}

impl Catalog {
    fn load(path: &Path) -> Result<Self, Error> {
        let bytes = fs::read(path).map_err(|source| Error::Io {
            action: "read catalog",
            path: path.to_owned(),
            source,
        })?;
        let text = std::str::from_utf8(&bytes)
            .map_err(|source| Error::Owned(format!("{} is not UTF-8: {source}", path.display())))?;
        toml::from_str(text).map_err(Error::Catalog)
    }

    fn validate(&self, root: &Path) -> Result<(), Error> {
        if self.mutant.is_empty() {
            return Err(Error::Usage("catalog must contain at least one mutant"));
        }
        let mut ids = BTreeSet::new();
        for mutant in &self.mutant {
            mutant.validate(root)?;
            if !ids.insert(&mutant.id) {
                return Err(Error::Owned(format!("duplicate mutant id `{}`", mutant.id)));
            }
        }
        Ok(())
    }

    fn select<'a>(&'a self, ids: &BTreeSet<String>) -> Result<Vec<&'a Mutant>, Error> {
        if ids.is_empty() {
            return Ok(self.mutant.iter().collect());
        }
        let selected: Vec<_> = self
            .mutant
            .iter()
            .filter(|mutant| ids.contains(&mutant.id))
            .collect();
        if selected.len() != ids.len() {
            let known: BTreeSet<_> = selected.iter().map(|mutant| mutant.id.as_str()).collect();
            let missing = ids
                .iter()
                .filter(|id| !known.contains(id.as_str()))
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            return Err(Error::Owned(format!("unknown mutant ids: {missing}")));
        }
        Ok(selected)
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Mutant {
    id: String,
    subsystem: String,
    file: PathBuf,
    find: String,
    replace: String,
    killer_scope: String,
    rationale: String,
    provenance: String,
}

impl Mutant {
    fn validate(&self, root: &Path) -> Result<(), Error> {
        if self.id.is_empty()
            || !self
                .id
                .bytes()
                .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
        {
            return Err(Error::Owned(format!(
                "mutant id `{}` must be nonempty kebab-case ASCII",
                self.id
            )));
        }
        for (field, value) in [
            ("subsystem", self.subsystem.as_str()),
            ("killer_scope", self.killer_scope.as_str()),
            ("rationale", self.rationale.as_str()),
            ("provenance", self.provenance.as_str()),
        ] {
            if value.trim().is_empty() {
                return Err(Error::Owned(format!("{} has empty {field}", self.id)));
            }
        }
        if self
            .file
            .components()
            .any(|component| !matches!(component, Component::Normal(_)))
            || !self.file.starts_with(MINERVA_SOURCE_DIR)
        {
            return Err(Error::Owned(format!(
                "{} target must be a normalized path below {MINERVA_SOURCE_DIR}/",
                self.id
            )));
        }
        if self.find.is_empty() || self.find == self.replace {
            return Err(Error::Owned(format!(
                "{} rewrite must be nonempty and behavior-changing",
                self.id
            )));
        }
        let path = root.join(&self.file);
        let source = fs::read_to_string(&path).map_err(|source| Error::Io {
            action: "read mutation target",
            path: path.clone(),
            source,
        })?;
        let matches = source.matches(&self.find).count();
        if matches != 1 {
            return Err(Error::Owned(format!(
                "{} catalog drift: expected one match in {}, found {matches}",
                self.id,
                self.file.display()
            )));
        }
        Ok(())
    }
}

fn repository_root() -> Result<PathBuf, Error> {
    let output = command_output(Command::new("git").args(["rev-parse", "--show-toplevel"]))?;
    if !output.status.success() {
        return Err(Error::Command {
            command: "git rev-parse --show-toplevel".to_owned(),
            output,
        });
    }
    let root = String::from_utf8(output.stdout)
        .map_err(|source| Error::Owned(format!("git emitted a non-UTF-8 root: {source}")))?;
    Ok(PathBuf::from(root.trim()))
}

struct ScratchWorktree {
    root: PathBuf,
    path: PathBuf,
    tracked_patch: Vec<u8>,
}

impl ScratchWorktree {
    fn create(root: &Path) -> Result<Self, Error> {
        let status = command_output(Command::new("git").current_dir(root).args([
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
            "--",
            MINERVA_SOURCE_DIR,
        ]))?;
        if !status.status.success() {
            return Err(Error::Command {
                command: format!(
                    "git status --porcelain=v1 -z --untracked-files=all -- {MINERVA_SOURCE_DIR}"
                ),
                output: status,
            });
        }
        if status
            .stdout
            .split(|&byte| byte == 0)
            .any(|entry| entry.starts_with(b"?? "))
        {
            return Err(Error::Owned(format!(
                "untracked files below {MINERVA_SOURCE_DIR}/ cannot enter an exact replay snapshot"
            )));
        }
        let patch = command_output(
            Command::new("git")
                .current_dir(root)
                .args(["diff", "--binary", "HEAD", "--"]),
        )?;
        if !patch.status.success() {
            return Err(Error::Command {
                command: "git diff --binary HEAD --".to_owned(),
                output: patch,
            });
        }
        let tracked_patch = patch.stdout;
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|source| Error::Owned(format!("system clock precedes Unix epoch: {source}")))?
            .as_nanos();
        let scratch_root = env::var_os("MINERVA_MUTANT_TMP")
            .map(PathBuf::from)
            .unwrap_or_else(env::temp_dir);
        fs::create_dir_all(&scratch_root).map_err(|source| Error::Io {
            action: "create scratch root",
            path: scratch_root.clone(),
            source,
        })?;
        let path = scratch_root.join(format!(
            "minerva-mutant-replay-{}-{nonce}",
            std::process::id()
        ));
        let output = command_output(
            Command::new("git")
                .current_dir(root)
                .args(["worktree", "add", "--detach"])
                .arg(&path)
                .arg("HEAD"),
        )?;
        if !output.status.success() {
            return Err(Error::Command {
                command: "git worktree add --detach <scratch> HEAD".to_owned(),
                output,
            });
        }
        let worktree = Self {
            root: root.to_owned(),
            path,
            tracked_patch,
        };
        worktree.apply_tracked_snapshot()?;
        Ok(worktree)
    }

    fn replay(&mut self, mutant: &Mutant) -> Result<(), Error> {
        let target = self.path.join(&mutant.file);
        let pristine = fs::read_to_string(&target).map_err(|source| Error::Io {
            action: "read scratch target",
            path: target.clone(),
            source,
        })?;
        let matches = pristine.matches(&mutant.find).count();
        if matches != 1 {
            return Err(Error::Owned(format!(
                "{} scratch drift: expected one match, found {matches}",
                mutant.id
            )));
        }
        let mutated = pristine.replacen(&mutant.find, &mutant.replace, 1);
        fs::write(&target, mutated).map_err(|source| Error::Io {
            action: "write scratch mutation",
            path: target,
            source,
        })?;

        let output = self.test_scope(&mutant.killer_scope)?;
        if output.status.success() {
            return Err(Error::Owned(format!(
                "{} survived scope `{}`",
                mutant.id, mutant.killer_scope
            )));
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        let failure = format!("test {} ... FAILED", mutant.killer_scope);
        if !stdout.contains(&failure) {
            return Err(Error::Command {
                command: format!("cargo test --lib {} -- --exact", mutant.killer_scope),
                output,
            });
        }
        Ok(())
    }

    fn preflight(&self, scope: &str) -> Result<(), Error> {
        let output = self.test_scope(scope)?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let success = format!("test {scope} ... ok");
        if !output.status.success() || !stdout.contains(&success) {
            return Err(Error::Command {
                command: format!("pristine cargo test --lib {scope} -- --exact"),
                output,
            });
        }
        Ok(())
    }

    fn test_scope(&self, scope: &str) -> Result<Output, Error> {
        command_output(
            Command::new("cargo")
                .current_dir(&self.path)
                .env("PROPTEST_RNG_ALGORITHM", "cc")
                .env("PROPTEST_RNG_SEED", MUTATION_SEED)
                .env("PROPTEST_DISABLE_FAILURE_PERSISTENCE", "1")
                .args(["test", "--lib", scope, "--", "--exact", "--nocapture"]),
        )
    }

    fn restore(&mut self) -> Result<(), Error> {
        let output = command_output(
            Command::new("git")
                .current_dir(&self.path)
                .args(["reset", "--hard", "HEAD"]),
        )?;
        if !output.status.success() {
            return Err(Error::Command {
                command: "git reset --hard HEAD".to_owned(),
                output,
            });
        }
        let output = command_output(
            Command::new("git")
                .current_dir(&self.path)
                .args(["clean", "-fd"]),
        )?;
        if !output.status.success() {
            return Err(Error::Command {
                command: "git clean -fd".to_owned(),
                output,
            });
        }
        self.apply_tracked_snapshot()?;
        let output = command_output(
            Command::new("git")
                .current_dir(&self.path)
                .args(["diff", "--binary", "HEAD", "--"]),
        )?;
        if !output.status.success() || output.stdout != self.tracked_patch {
            return Err(Error::Command {
                command: "verify exact tracked scratch snapshot".to_owned(),
                output,
            });
        }
        let output = command_output(Command::new("git").current_dir(&self.path).args([
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
        ]))?;
        if !output.status.success()
            || output
                .stdout
                .split(|&byte| byte == 0)
                .any(|entry| entry.starts_with(b"?? "))
        {
            return Err(Error::Command {
                command: "verify scratch worktree has no residue".to_owned(),
                output,
            });
        }
        Ok(())
    }

    fn apply_tracked_snapshot(&self) -> Result<(), Error> {
        if self.tracked_patch.is_empty() {
            return Ok(());
        }
        let mut command = Command::new("git");
        command
            .current_dir(&self.path)
            .args(["apply", "--binary", "--whitespace=nowarn", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let rendered = render_command(&command);
        let mut child = command.spawn().map_err(|source| Error::Spawn {
            command: rendered.clone(),
            source,
        })?;
        child
            .stdin
            .take()
            .expect("piped stdin is present")
            .write_all(&self.tracked_patch)
            .map_err(|source| Error::Spawn {
                command: rendered.clone(),
                source,
            })?;
        let output = child.wait_with_output().map_err(|source| Error::Spawn {
            command: rendered.clone(),
            source,
        })?;
        if !output.status.success() {
            return Err(Error::Command {
                command: rendered,
                output,
            });
        }
        Ok(())
    }

    fn remove(&self) {
        let _ = Command::new("git")
            .current_dir(&self.root)
            .args(["worktree", "remove", "--force"])
            .arg(&self.path)
            .output();
    }
}

impl Drop for ScratchWorktree {
    fn drop(&mut self) {
        self.remove();
    }
}

fn command_output(command: &mut Command) -> Result<Output, Error> {
    command.output().map_err(|source| Error::Spawn {
        command: render_command(command),
        source,
    })
}

fn render_command(command: &Command) -> String {
    let mut rendered = command.get_program().to_string_lossy().into_owned();
    for argument in command.get_args() {
        rendered.push(' ');
        rendered.push_str(&argument.to_string_lossy());
    }
    rendered
}

struct Elapsed(Duration);

impl fmt::Display for Elapsed {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{:.2}s", self.0.as_secs_f64())
    }
}

#[derive(Debug)]
enum Error {
    Usage(&'static str),
    Owned(String),
    Catalog(toml::de::Error),
    Io {
        action: &'static str,
        path: PathBuf,
        source: io::Error,
    },
    Spawn {
        command: String,
        source: io::Error,
    },
    Command {
        command: String,
        output: Output,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(message) => formatter.write_str(message),
            Self::Owned(message) => formatter.write_str(message),
            Self::Catalog(source) => write!(formatter, "invalid catalog: {source}"),
            Self::Io {
                action,
                path,
                source,
            } => write!(formatter, "failed to {action} {}: {source}", path.display()),
            Self::Spawn { command, source } => {
                write!(formatter, "failed to run `{command}`: {source}")
            }
            Self::Command { command, output } => {
                write!(formatter, "`{command}` failed with {}", output.status)?;
                write_bounded(formatter, "stdout", &output.stdout)?;
                write_bounded(formatter, "stderr", &output.stderr)
            }
        }
    }
}

fn write_bounded(formatter: &mut fmt::Formatter<'_>, stream: &str, bytes: &[u8]) -> fmt::Result {
    const LIMIT: usize = 16 * 1024;
    if bytes.is_empty() {
        return Ok(());
    }
    let start = bytes.len().saturating_sub(LIMIT);
    write!(
        formatter,
        "\n{stream}{}:\n{}",
        if start == 0 { "" } else { " (tail)" },
        String::from_utf8_lossy(&bytes[start..])
    )
}

impl std::error::Error for Error {}
