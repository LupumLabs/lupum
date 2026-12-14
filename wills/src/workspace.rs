//! The on-disk layout under the Merci root, and reading it.
//!
//! ```text
//! <root>/projects/<id>/project.toml   manifest (authored)
//! <root>/projects/<id>/pin.json       pin (written by `wills pin`)
//! <root>/projects/<id>/records/*.json one record per evidence (written by `wills check`)
//! <root>/lean/...                     Merci's Lean sources, generated and proved
//! ```
//!
//! Reading is bounded and refuses stray records, so what the evaluator sees
//! is exactly what is committed.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::{
    Artifact, EvidenceId, Observed, Pin, Project, ProjectId, Record, Refusal, RelPath, Sha256,
};

/// Largest file this layer reads, in bytes.
pub use crate::MAX_FILE;

/// Why a project could not be loaded.
#[derive(Debug, thiserror::Error)]
pub enum LoadError {
    /// A file could not be read or written.
    #[error("{path}: {source}")]
    Io {
        /// The file.
        path: PathBuf,
        /// The cause.
        source: io::Error,
    },
    /// A file was read and refused.
    #[error("{path}: {refusal}")]
    Refused {
        /// The file.
        path: PathBuf,
        /// The cause.
        refusal: Refusal,
    },
}

impl LoadError {
    fn io(path: &Path, source: io::Error) -> Self {
        Self::Io {
            path: path.to_owned(),
            source,
        }
    }

    fn refused(path: &Path, refusal: Refusal) -> Self {
        Self::Refused {
            path: path.to_owned(),
            refusal,
        }
    }
}

/// A project with its committed records and the current Merci files.
#[derive(Debug)]
pub struct Loaded {
    /// The validated project.
    pub project: Project,
    /// Its records, by evidence.
    pub records: BTreeMap<EvidenceId, Record>,
    /// Digests of the Merci files its checks read or write.
    pub observed: Observed,
}

/// The Merci root.
#[derive(Debug, Clone)]
pub struct Workspace {
    root: PathBuf,
}

/// Reads at most [`MAX_FILE`] bytes, refusing larger files.
///
/// # Errors
///
/// Fails if the file cannot be read or is too large.
pub fn read_bounded(path: &Path) -> Result<Vec<u8>, LoadError> {
    let file = fs::File::open(path).map_err(|error| LoadError::io(path, error))?;
    let mut bytes = Vec::new();
    file.take(MAX_FILE + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| LoadError::io(path, error))?;
    if bytes.len() as u64 > MAX_FILE {
        return Err(LoadError::io(
            path,
            io::Error::new(io::ErrorKind::InvalidData, "file exceeds the read limit"),
        ));
    }
    Ok(bytes)
}

fn read_text(path: &Path) -> Result<String, LoadError> {
    String::from_utf8(read_bounded(path)?).map_err(|_| {
        LoadError::io(
            path,
            io::Error::new(io::ErrorKind::InvalidData, "not UTF-8"),
        )
    })
}

/// Whether a file name has the form [`write_atomic`] uses for its temporary
/// files: `.<name>.<pid>-<serial>.tmp`.
fn is_temporary(name: &str) -> bool {
    name.strip_prefix('.')
        .and_then(|rest| rest.strip_suffix(".tmp"))
        .and_then(|rest| rest.rsplit_once('.'))
        .and_then(|(stem, tag)| Some((stem, tag.split_once('-')?)))
        .is_some_and(|(stem, (pid, serial))| {
            let digits =
                |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
            !stem.is_empty() && digits(pid) && digits(serial)
        })
}

/// Replaces `path` with `bytes` through a sibling temporary file, so a reader
/// sees the old or the new contents, never a mix.
///
/// # Errors
///
/// Fails if the directory cannot be created or the file cannot be written.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), LoadError> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|error| LoadError::io(parent, error))?;
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("file");
    // Unique per call and created exclusively, so concurrent writers never
    // share a temporary file.
    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let serial = SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let temporary = parent.join(format!(".{name}.{}-{serial}.tmp", std::process::id()));
    let result = (|| {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        file.write_all(bytes)?;
        file.sync_all()?;
        fs::rename(&temporary, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result.map_err(|error| LoadError::io(path, error))
}

/// Marks a directory as one [`publish_site`] wrote, so a later publish may
/// replace it. A non-empty directory without it is refused.
pub const SITE_MARKER: &str = ".merci-site";

fn site_refused(at: &Path, message: &str) -> LoadError {
    LoadError::refused(at, Refusal::rule("site output", message))
}

/// Whether `out` may be replaced: absent, empty, or marked by an earlier
/// publish. A link or a file is refused, so nothing is written through it.
fn replaceable(out: &Path) -> Result<bool, LoadError> {
    match fs::symlink_metadata(out) {
        Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => {
            Err(site_refused(out, "is a link or a file, not a directory"))
        }
        Ok(_) => {
            let marked = fs::symlink_metadata(out.join(SITE_MARKER))
                .is_ok_and(|metadata| metadata.is_file());
            let empty = fs::read_dir(out)
                .map_err(|error| LoadError::io(out, error))?
                .next()
                .is_none();
            if marked || empty {
                Ok(true)
            } else {
                Err(site_refused(
                    out,
                    &format!(
                        "holds files merci did not write and no {SITE_MARKER}; choose an empty directory"
                    ),
                ))
            }
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(LoadError::io(out, error)),
    }
}

/// Every file under `root`, as paths relative to it, without following
/// links; names that are not relative paths are left out.
fn site_files(root: &Path) -> Result<BTreeSet<RelPath>, LoadError> {
    let mut files = BTreeSet::new();
    let mut directories = vec![root.to_path_buf()];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(&directory).map_err(|error| LoadError::io(&directory, error))? {
            let entry = entry.map_err(|error| LoadError::io(&directory, error))?;
            let kind = entry
                .file_type()
                .map_err(|error| LoadError::io(&entry.path(), error))?;
            if kind.is_dir() {
                directories.push(entry.path());
            } else if let Some(path) = entry
                .path()
                .strip_prefix(root)
                .ok()
                .and_then(|path| path.to_str())
                .and_then(|path| RelPath::new(&path.replace('\\', "/")).ok())
            {
                files.insert(path);
            }
        }
    }
    files.remove(&RelPath::new(SITE_MARKER).expect("the marker is a relative path"));
    Ok(files)
}

/// Removes a staged site that was not swapped in.
struct Staged(Option<PathBuf>);

impl Drop for Staged {
    fn drop(&mut self) {
        if let Some(directory) = self.0.take() {
            let _ = fs::remove_dir_all(directory);
        }
    }
}

/// Replaces the site in `out` with one that holds exactly `files`, and
/// returns the files of the previous site the new one no longer has, such
/// as those of a project turned private.
///
/// The new site is written into a fresh hidden directory beside `out` and
/// renamed into place; the previous one is renamed aside and removed. So no
/// stale file survives a publish, whatever the filesystem's case rules, and
/// an interrupted publish leaves only hidden, marked directories named
/// after `out` with a `<pid>-<serial>` tag: the next publish restores a site
/// that was moved aside but not replaced, and removes the rest. A failed
/// install puts the previous site back. One publish runs at a time, holding a
/// lock file beside `out`. `out` itself belongs to merci: files put in it by
/// hand are not kept, and a non-empty directory without [`SITE_MARKER`] is
/// refused rather than replaced.
///
/// # Errors
///
/// Fails on an empty or unnamed path, a link or file at `out`, a foreign
/// directory, a held lock, a file named like the marker, or a failed write.
pub fn publish_site(out: &Path, files: &[(RelPath, String)]) -> Result<Vec<RelPath>, LoadError> {
    // Without trailing separators or `.` components, so `link/` and `link/.`
    // are judged as the link they name.
    let out: PathBuf = out.components().collect();
    let Some(name) = out
        .file_name()
        .and_then(|name| name.to_str())
        .map(str::to_owned)
    else {
        return Err(site_refused(&out, "is empty or names no directory"));
    };
    if let Some((path, _)) = files
        .iter()
        .find(|(path, _)| path.as_str().eq_ignore_ascii_case(SITE_MARKER))
    {
        return Err(site_refused(
            &out.join(path.as_str()),
            "names the site marker",
        ));
    }
    // Refused before anything, even the lock, is written; judged again
    // under the lock.
    replaceable(&out)?;
    let parent = match out.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
        _ => PathBuf::from("."),
    };
    fs::create_dir_all(&parent).map_err(|error| LoadError::io(&parent, error))?;
    // Every path is built on the real parent, so moving the site aside can
    // never move a directory a later path runs through.
    let parent = fs::canonicalize(&parent).map_err(|error| LoadError::io(&parent, error))?;
    let out = parent.join(&name);
    let lock_path = parent.join(format!(".{name}.merci-lock"));
    let lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .map_err(|error| LoadError::io(&lock_path, error))?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(fs::TryLockError::WouldBlock) => {
            return Err(site_refused(&out, "another publish holds it"));
        }
        Err(fs::TryLockError::Error(error)) => return Err(LoadError::io(&lock_path, error)),
    }
    let mut exists = replaceable(&out)?;

    // What an interrupted publish left: only directories with merci's exact
    // names that carry the marker. A site retired but never replaced comes
    // back first; everything else of merci's goes.
    let staging_prefix = format!(".{name}.staging-");
    let retired_prefix = format!(".{name}.retired-");
    let mut retired_leftovers = Vec::new();
    let mut staging_leftovers = Vec::new();
    for entry in fs::read_dir(&parent).map_err(|error| LoadError::io(&parent, error))? {
        let entry = entry.map_err(|error| LoadError::io(&parent, error))?;
        let Some(entry_name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        let path = entry.path();
        if !owned_leftover(&path) {
            continue;
        }
        if entry_name
            .strip_prefix(&retired_prefix)
            .is_some_and(publish_tag)
        {
            retired_leftovers.push(path);
        } else if entry_name
            .strip_prefix(&staging_prefix)
            .is_some_and(publish_tag)
        {
            staging_leftovers.push(path);
        }
    }
    if !exists {
        // Newest first: the site an interrupted swap took down.
        retired_leftovers.sort_by_key(|path| {
            fs::symlink_metadata(path)
                .and_then(|metadata| metadata.modified())
                .ok()
        });
        if let Some(latest) = retired_leftovers.pop() {
            fs::rename(&latest, &out).map_err(|error| LoadError::io(&latest, error))?;
            exists = true;
        }
    }
    for leftover in retired_leftovers.iter().chain(&staging_leftovers) {
        fs::remove_dir_all(leftover).map_err(|error| LoadError::io(leftover, error))?;
    }

    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let tag = format!(
        "{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    );
    let staging = parent.join(format!("{staging_prefix}{tag}"));
    fs::create_dir(&staging).map_err(|error| LoadError::io(&staging, error))?;
    let mut staged = Staged(Some(staging.clone()));
    // The marker first: a staging directory is merci's from its first file.
    let marker = staging.join(SITE_MARKER);
    fs::write(
        &marker,
        "written by mercies site; the directory is replaced on each publish\n",
    )
    .map_err(|error| LoadError::io(&marker, error))?;
    for (path, contents) in files {
        let file = path
            .components()
            .fold(staging.clone(), |file, component| file.join(component));
        if let Some(directory) = file.parent() {
            fs::create_dir_all(directory).map_err(|error| LoadError::io(directory, error))?;
        }
        fs::write(&file, contents).map_err(|error| LoadError::io(&file, error))?;
    }

    let previous = if exists {
        site_files(&out)?
    } else {
        BTreeSet::new()
    };
    if exists {
        let retired = parent.join(format!("{retired_prefix}{tag}"));
        fs::rename(&out, &retired).map_err(|error| LoadError::io(&out, error))?;
        if let Err(error) = fs::rename(&staging, &out) {
            // Put the previous site back rather than leave none.
            fs::rename(&retired, &out).map_err(|error| LoadError::io(&retired, error))?;
            return Err(LoadError::io(&out, error));
        }
        staged.0 = None;
        fs::remove_dir_all(&retired).map_err(|error| LoadError::io(&retired, error))?;
    } else {
        fs::rename(&staging, &out).map_err(|error| LoadError::io(&out, error))?;
        staged.0 = None;
    }
    drop(lock);
    let rendered: BTreeSet<&RelPath> = files.iter().map(|(path, _)| path).collect();
    Ok(previous
        .into_iter()
        .filter(|path| !rendered.contains(path))
        .collect())
}

/// `<pid>-<serial>`, the tag a publish gives its hidden directories.
fn publish_tag(tag: &str) -> bool {
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    tag.split_once('-')
        .is_some_and(|(pid, serial)| digits(pid) && digits(serial))
}

/// A real directory, not a link, that carries the site marker as a file.
fn owned_leftover(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|metadata| metadata.is_dir())
        && fs::symlink_metadata(path.join(SITE_MARKER)).is_ok_and(|metadata| metadata.is_file())
}

impl Workspace {
    /// Opens a Merci root: a directory holding `projects/`.
    ///
    /// # Errors
    ///
    /// Fails if the directory does not exist or holds no `projects/`.
    pub fn open(root: impl AsRef<Path>) -> Result<Self, LoadError> {
        let root = root.as_ref();
        let root = root
            .canonicalize()
            .map_err(|error| LoadError::io(root, error))?;
        let projects = root.join("projects");
        if !projects.is_dir() {
            return Err(LoadError::io(
                &projects,
                io::Error::new(io::ErrorKind::NotFound, "not a Merci root"),
            ));
        }
        Ok(Self { root })
    }

    /// The root directory.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Format a copyable `merci check` command anchored to this opened workspace's
    /// resolved UTF-8 root, or `None` if `self.root()` is not valid UTF-8.
    #[must_use]
    pub fn check_command<'a>(
        &self,
        project: &ProjectId,
        evidence: impl IntoIterator<Item = &'a EvidenceId>,
    ) -> Option<String> {
        let root = self.root.to_str()?;
        Some(check_command(project, Some(root), evidence))
    }

    /// A Merci file. The path is relative and normalized, so the result
    /// stays under the root.
    #[must_use]
    pub fn file(&self, path: &RelPath) -> PathBuf {
        path.components()
            .fold(self.root.clone(), |path, component| path.join(component))
    }

    fn project_dir(&self, id: &ProjectId) -> PathBuf {
        self.root.join("projects").join(id.as_str())
    }

    /// Path of a project's pin.
    #[must_use]
    pub fn pin_path(&self, id: &ProjectId) -> PathBuf {
        self.project_dir(id).join("pin.json")
    }

    /// Path of one record.
    #[must_use]
    pub fn record_path(&self, id: &ProjectId, evidence: &EvidenceId) -> PathBuf {
        self.project_dir(id)
            .join("records")
            .join(format!("{evidence}.json"))
    }

    /// Every project, sorted.
    ///
    /// # Errors
    ///
    /// Fails if `projects/` cannot be listed or holds a misnamed directory.
    pub fn projects(&self) -> Result<Vec<ProjectId>, LoadError> {
        let directory = self.root.join("projects");
        let mut ids = Vec::new();
        for entry in fs::read_dir(&directory).map_err(|error| LoadError::io(&directory, error))? {
            let entry = entry.map_err(|error| LoadError::io(&directory, error))?;
            if !entry.path().is_dir() {
                continue;
            }
            let name = entry.file_name();
            let name = name.to_string_lossy();
            ids.push(
                ProjectId::new(&name)
                    .map_err(|refusal| LoadError::refused(&entry.path(), refusal))?,
            );
        }
        ids.sort();
        Ok(ids)
    }

    /// Reads a pin.
    ///
    /// # Errors
    ///
    /// Fails if the pin cannot be read or is refused.
    pub fn pin(&self, id: &ProjectId) -> Result<Pin, LoadError> {
        let path = self.pin_path(id);
        Pin::from_json(&read_text(&path)?).map_err(|refusal| LoadError::refused(&path, refusal))
    }

    /// The identifier and origin the manifest declares.
    ///
    /// # Errors
    ///
    /// Fails if the manifest cannot be read or does not parse.
    pub fn header(&self, id: &ProjectId) -> Result<(ProjectId, String), LoadError> {
        let path = self.project_dir(id).join("project.toml");
        Project::header(&read_text(&path)?).map_err(|refusal| LoadError::refused(&path, refusal))
    }

    /// The project's clone: the `checkout` directory its manifest names,
    /// beside the repository that holds this Merci root.
    ///
    /// # Errors
    ///
    /// Fails if the manifest cannot be read or names no plain directory.
    pub fn checkout(&self, id: &ProjectId) -> Result<PathBuf, LoadError> {
        let path = self.project_dir(id).join("project.toml");
        let name = Project::checkout_name(&read_text(&path)?)
            .map_err(|refusal| LoadError::refused(&path, refusal))?;
        Ok(self.root.join("../..").join(name))
    }

    /// Parses and validates a project against a given pin.
    ///
    /// # Errors
    ///
    /// Fails if the manifest cannot be read or is refused.
    pub fn project_at(&self, id: &ProjectId, pin: Pin) -> Result<Project, LoadError> {
        let path = self.project_dir(id).join("project.toml");
        let project = Project::new(&read_text(&path)?, pin)
            .map_err(|refusal| LoadError::refused(&path, refusal))?;
        if project.id != *id {
            return Err(LoadError::refused(
                &path,
                Refusal::Rule {
                    at: format!("project {}", project.id),
                    rule: format!("lives in projects/{id}"),
                },
            ));
        }
        Ok(project)
    }

    /// Loads a project, its committed records, and the current digests of
    /// the Merci files its checks name.
    ///
    /// # Errors
    ///
    /// Fails on any unreadable or refused file, and on a record whose file
    /// name, evidence, or project does not match a declaration.
    pub fn load(&self, id: &ProjectId) -> Result<Loaded, LoadError> {
        let project = self.project_at(id, self.pin(id)?)?;
        let directory = self.project_dir(id).join("records");
        let mut records = BTreeMap::new();
        if directory.is_dir() {
            for entry in
                fs::read_dir(&directory).map_err(|error| LoadError::io(&directory, error))?
            {
                let path = entry
                    .map_err(|error| LoadError::io(&directory, error))?
                    .path();
                if path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(is_temporary)
                {
                    // Another command is writing, or a write was interrupted.
                    continue;
                }
                let stray = |rule: &str| {
                    LoadError::refused(
                        &path,
                        Refusal::Rule {
                            at: format!("project {id}"),
                            rule: rule.into(),
                        },
                    )
                };
                let Some(stem) = path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .and_then(|name| name.strip_suffix(".json"))
                else {
                    return Err(stray("records/ holds only <evidence>.json"));
                };
                let record = Record::from_json(&read_text(&path)?)
                    .map_err(|refusal| LoadError::refused(&path, refusal))?;
                if record.evidence.as_str() != stem {
                    return Err(stray("a record's file name is its evidence id"));
                }
                if project.evidence_item(&record.evidence).is_none() {
                    return Err(stray("a record answers undeclared evidence"));
                }
                records.insert(record.evidence.clone(), record);
            }
        }
        let observed = Observed::new(
            Observed::needed(&project)
                .into_iter()
                .map(|path| {
                    let file = self.file(&path);
                    let digest = match fs::metadata(&file) {
                        Ok(metadata) if metadata.is_file() => {
                            Some(Sha256::of(&read_bounded(&file)?))
                        }
                        Ok(_) => None,
                        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
                        Err(error) => return Err(LoadError::io(&file, error)),
                    };
                    Ok((path, digest))
                })
                .collect::<Result<_, LoadError>>()?,
        );
        Ok(Loaded {
            project,
            records,
            observed,
        })
    }
}

/// Format a copyable `merci check` command bound to the sibling `merci`
/// manifest when present (or `merci` when installed standalone), with
/// shell-quoted `--root` and deduplicated evidence IDs.
#[must_use]
pub fn check_command<'a>(
    project: &ProjectId,
    root: Option<&str>,
    evidence: impl IntoIterator<Item = &'a EvidenceId>,
) -> String {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../merci/Cargo.toml");
    let mut cmd = if manifest.is_file() {
        format!(
            "cargo run --manifest-path {} --",
            shell_quote(&manifest.display().to_string())
        )
    } else {
        "merci".to_owned()
    };
    if let Some(dir) = root {
        cmd.push_str(" --root ");
        cmd.push_str(&shell_quote(dir));
    }
    cmd.push_str(" check ");
    cmd.push_str(project.as_str());
    let unique: BTreeSet<&str> = evidence.into_iter().map(EvidenceId::as_str).collect();
    for id in unique {
        cmd.push(' ');
        cmd.push_str(id);
    }
    cmd
}

/// Conservative per-command byte budget keeping generated repair invocations
/// well under OS `ARG_MAX` limits (with headroom for environment variables).
const MAX_CHECK_CMD_BYTES: usize = 65_536;

fn split_cmd_batch(
    project: &ProjectId,
    dir: &str,
    set: &BTreeSet<EvidenceId>,
    extra_bytes: usize,
) -> Vec<BTreeSet<EvidenceId>> {
    let base = check_command(project, Some(dir), []).len() + extra_bytes;
    if set.is_empty() {
        return vec![BTreeSet::new()];
    }
    let mut chunks = Vec::new();
    let mut cur = BTreeSet::new();
    let mut bytes = base;
    for id in set {
        let add = 1 + id.as_str().len();
        if !cur.is_empty() && bytes.saturating_add(add) > MAX_CHECK_CMD_BYTES {
            chunks.push(cur);
            cur = BTreeSet::new();
            bytes = base;
        }
        bytes = bytes.saturating_add(add);
        cur.insert(id.clone());
    }
    if !cur.is_empty() {
        chunks.push(cur);
    }
    chunks
}

/// Format a `run \`wills check ...\`` suffix for `root`, splitting large
/// evidence sets under `MAX_CHECK_CMD_BYTES`, or explain why a copyable
/// command cannot be rendered when `root` is `None`.
#[must_use]
pub fn repair_advice<'a>(
    project: &ProjectId,
    root: Option<&str>,
    evidence: impl IntoIterator<Item = &'a EvidenceId>,
) -> String {
    let Some(dir) = root else {
        return "workspace path is not valid UTF-8; cannot render a copyable `wills check` command"
            .into();
    };
    let ids: BTreeSet<EvidenceId> = evidence.into_iter().cloned().collect();
    let cmds: Vec<_> = split_cmd_batch(project, dir, &ids, 0)
        .iter()
        .map(|g| format!("`{}`", check_command(project, Some(dir), g)))
        .collect();
    format!("run {}", cmds.join(", then "))
}

fn batch_compat(project: &Project, set: &BTreeSet<EvidenceId>) -> Vec<BTreeSet<EvidenceId>> {
    fn eq<T: PartialEq>(x: &Option<T>, y: &Option<T>) -> bool {
        x.as_ref().zip(y.as_ref()).is_none_or(|(l, r)| l == r)
    }
    let compat = |a: &crate::Configuration, b: &crate::Configuration| {
        let foreign = |w: Option<crate::PointerWidth>| {
            w.is_some_and(|pw| u32::from(u8::from(pw)) != usize::BITS)
        };
        eq(&a.aeneas, &b.aeneas)
            && eq(&a.charon, &b.charon)
            && eq(&a.lean, &b.lean)
            && eq(&a.lean_library, &b.lean_library)
            && eq(&a.kani, &b.kani)
            && eq(&a.pointer_width, &b.pointer_width)
            && foreign(a.pointer_width) == foreign(b.pointer_width)
    };
    let mut by_cfg: BTreeMap<Option<crate::ConfigurationId>, Vec<EvidenceId>> = BTreeMap::new();
    for id in set {
        let cid = project.evidence_item(id).map(|e| e.configuration.clone());
        by_cfg.entry(cid).or_default().push(id.clone());
    }
    let mut out: Vec<(Vec<&crate::Configuration>, BTreeSet<EvidenceId>)> = Vec::new();
    for (cid, group) in by_cfg {
        let cfg = cid.as_ref().and_then(|c| project.configuration(c));
        let fit = |(cfgs, _): &&mut (Vec<&crate::Configuration>, BTreeSet<EvidenceId>)| {
            cfg.is_none_or(|x| cfgs.iter().all(|y| compat(x, y)))
        };
        if let Some((cfgs, batch)) = out.iter_mut().find(fit) {
            if let Some(c) = cfg {
                cfgs.push(c);
            }
            batch.extend(group);
        } else {
            let cfgs = cfg.into_iter().collect();
            out.push((cfgs, group.into_iter().collect()));
        }
    }
    out.into_iter().map(|(_, b)| b).collect()
}

/// Format repair advice for `loaded`, handling missing authored inputs, modified
/// or missing generated modules, incompatible tool configs, and ambiguous producers.
#[must_use]
pub fn repair_advice_for<'a>(
    loaded: &Loaded,
    root: Option<&str>,
    evidence: impl IntoIterator<Item = &'a EvidenceId>,
) -> String {
    let Some(dir) = root else {
        return repair_advice(&loaded.project.id, None, []);
    };
    let mut ids: BTreeSet<EvidenceId> = evidence.into_iter().cloned().collect();
    let (mut prods, mut fams) = (
        BTreeMap::<RelPath, BTreeSet<EvidenceId>>::new(),
        BTreeMap::new(),
    );
    for ev in loaded.project.evidence() {
        let fam = match &ev.check {
            crate::Check::Translation(t) => Some(t.module.to_string()),
            _ => None,
        };
        for out in ev.outputs() {
            if let Artifact::Merci(p) = out {
                if let Some(f) = &fam {
                    fams.entry(p.clone()).or_insert_with(|| f.clone());
                }
                prods.entry(p).or_default().insert(ev.id.clone());
            }
        }
    }
    let (mut added_prods, mut miss_src, mut ed_gen) =
        (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let mut amb: BTreeMap<String, BTreeSet<EvidenceId>> = BTreeMap::new();
    let mut q: Vec<EvidenceId> = ids.iter().cloned().collect();
    while let Some(id) = q.pop() {
        let Some(ev) = loaded.project.evidence_item(&id) else {
            continue;
        };
        if ev
            .outputs()
            .into_iter()
            .any(|out| matches!(out, Artifact::Merci(op) if loaded.observed.digest(&op).is_none()))
        {
            added_prods.insert(id.clone());
        }
        let mut present_gen: BTreeMap<String, Vec<(RelPath, Sha256, BTreeSet<EvidenceId>)>> =
            BTreeMap::new();
        for inp in ev.inputs() {
            let Artifact::Merci(p) = inp else { continue };
            let cur = loaded.observed.digest(&p);
            let fam = || fams.get(&p).cloned().unwrap_or_else(|| p.to_string());
            match (cur, prods.get(&p)) {
                (None, None) => {
                    miss_src.insert(p.to_string());
                }
                (None, Some(ps)) if ps.len() > 1 => {
                    amb.entry(fam()).or_default().extend(ps.iter().cloned());
                }
                (None, Some(ps)) => {
                    if let Some(pr) = ps.iter().next() {
                        added_prods.insert(pr.clone());
                        if ids.insert(pr.clone()) {
                            q.push(pr.clone());
                        }
                    }
                }
                (Some(obs), Some(ps)) => {
                    present_gen
                        .entry(fam())
                        .or_default()
                        .push((p, obs, ps.clone()));
                }
                (Some(_), None) => {}
            }
        }
        for (fam, items) in present_gen {
            let all_ps: BTreeSet<EvidenceId> = items
                .iter()
                .flat_map(|(_, _, ps)| ps.iter().cloned())
                .collect();
            let rps: Vec<&Record> = all_ps
                .iter()
                .filter_map(|pid| {
                    let r = loaded.records.get(pid)?;
                    items
                        .iter()
                        .all(|(p, _, _)| r.outputs.contains_key(&Artifact::Merci(p.clone())))
                        .then_some(r)
                })
                .collect();
            let changed: Vec<String> = if !rps.is_empty() {
                if rps.iter().any(|r| {
                    items.iter().all(|(p, obs, _)| {
                        r.outputs.get(&Artifact::Merci(p.clone())).copied() == Some(*obs)
                    })
                }) {
                    Vec::new()
                } else {
                    let unmatched: Vec<String> = items
                        .iter()
                        .filter(|(p, obs, _)| {
                            !rps.iter().any(|r| {
                                r.outputs.get(&Artifact::Merci(p.clone())).copied() == Some(*obs)
                            })
                        })
                        .map(|(p, _, _)| p.to_string())
                        .collect();
                    if unmatched.is_empty() {
                        items.iter().map(|(p, _, _)| p.to_string()).collect()
                    } else {
                        unmatched
                    }
                }
            } else {
                items
                    .iter()
                    .filter(|(p, obs, _)| {
                        loaded
                            .records
                            .get(&id)
                            .and_then(|r| r.inputs.get(&Artifact::Merci(p.clone())).copied())
                            .is_some_and(|exp| exp != *obs)
                    })
                    .map(|(p, _, _)| p.to_string())
                    .collect()
            };
            if !changed.is_empty() {
                ed_gen.extend(changed);
                if all_ps.len() > 1 {
                    amb.entry(fam).or_default().extend(all_ps);
                } else if let Some(pr) = all_ps.iter().next() {
                    added_prods.insert(pr.clone());
                    if ids.insert(pr.clone()) {
                        q.push(pr.clone());
                    }
                }
            }
        }
    }
    let mut replaced_gen = BTreeSet::new();
    let regen_prods: BTreeSet<EvidenceId> = added_prods
        .iter()
        .chain(amb.values().flat_map(|ps| ps.iter()))
        .cloned()
        .collect();
    for pid in &regen_prods {
        let Some(pev) = loaded.project.evidence_item(pid) else {
            continue;
        };
        let prec = loaded.records.get(pid);
        for out in pev.outputs() {
            let Artifact::Merci(op) = out else { continue };
            let Some(obs) = loaded.observed.digest(&op) else {
                continue;
            };
            let art = Artifact::Merci(op.clone());
            let edited = match prec.and_then(|r| r.outputs.get(&art).copied()) {
                Some(exp) => exp != obs,
                None => loaded
                    .records
                    .values()
                    .filter_map(|r| r.inputs.get(&art).copied())
                    .any(|exp| exp != obs),
            };
            let name = op.to_string();
            if edited {
                ed_gen.insert(name);
            } else if !ed_gen.contains(&name) {
                replaced_gen.insert(name);
            }
        }
    }
    for name in &ed_gen {
        replaced_gen.remove(name);
    }
    let join = |s: BTreeSet<String>| s.into_iter().collect::<Vec<_>>().join(", ");
    let mut notes = Vec::new();
    if !miss_src.is_empty() {
        notes.push(format!(
            "restore missing source inputs [{}]",
            join(miss_src)
        ));
    }
    if !ed_gen.is_empty() {
        notes.push(format!(
            "restore recorded bytes or review regeneration of modified generated inputs [{}]",
            join(ed_gen)
        ));
    }
    if !replaced_gen.is_empty() {
        notes.push(format!(
            "regeneration will replace existing generated outputs [{}]",
            join(replaced_gen)
        ));
    }
    let proj = &loaded.project;
    let host_width = |g: &BTreeSet<EvidenceId>| -> Option<crate::PointerWidth> {
        g.iter().find_map(|id| {
            let e = proj.evidence_item(id)?;
            matches!(
                e.check,
                crate::Check::Translation(_) | crate::Check::Kani(_)
            )
            .then(|| proj.configuration(&e.configuration)?.pointer_width)
            .flatten()
        })
    };
    let host_note = |w: crate::PointerWidth| {
        if u32::from(u8::from(w)) == usize::BITS {
            format!("on a {w} host")
        } else {
            format!(
                "on a matching {w} host (current host is {}-bit)",
                usize::BITS
            )
        }
    };
    let label = |g: &BTreeSet<EvidenceId>| {
        let (mut cfgs, mut tr, mut ln) = (BTreeSet::new(), false, false);
        for id in g {
            if let Some(e) = proj.evidence_item(id) {
                cfgs.insert(e.configuration.to_string());
                tr |= matches!(e.check, crate::Check::Translation(_));
                ln |= matches!(e.check, crate::Check::Lean(_));
            }
        }
        if cfgs.is_empty() {
            return String::new();
        }
        let env_part = match (tr, ln) {
            (true, false) => "with MERCI_AENEAS_ROOT ",
            (false, true) => "with MERCI_LEAN_HOST ",
            (true, true) => "with MERCI_AENEAS_ROOT/MERCI_LEAN_HOST ",
            _ => "",
        };
        let host = host_width(g)
            .map(|w| format!("{} ", host_note(w)))
            .unwrap_or_default();
        format!("{host}{env_part}for configuration [{}]", join(cfgs))
    };
    let format_step = |g: &BTreeSet<EvidenceId>, write_gen: bool| {
        let suffix = if write_gen { " --write-generated" } else { "" };
        let cmd = check_command(&proj.id, Some(dir), g);
        let lbl = label(g);
        if lbl.is_empty() {
            format!("run `{cmd}{suffix}`")
        } else {
            format!("{lbl} run `{cmd}{suffix}`")
        }
    };
    let rest: BTreeSet<_> = ids.difference(&added_prods).cloned().collect();
    let cons_chunks: Vec<_> = batch_compat(proj, &rest)
        .into_iter()
        .flat_map(|g| split_cmd_batch(&proj.id, dir, &g, 0))
        .collect();
    if added_prods.is_empty() && amb.is_empty() {
        let steps: Vec<_> = cons_chunks.iter().map(|g| format_step(g, false)).collect();
        if notes.is_empty() {
            return steps.join(", then ");
        }
        notes.push(steps.join(", then "));
        return notes.join("; ");
    }
    let mut steps: Vec<String> = batch_compat(proj, &added_prods)
        .into_iter()
        .flat_map(|g| split_cmd_batch(&proj.id, dir, &g, " --write-generated".len()))
        .map(|g| format_step(&g, true))
        .collect();
    for (f, ps) in &amb {
        let alts: Vec<_> = ps.iter().map(ToString::to_string).collect();
        let choices: Vec<_> = ps
            .iter()
            .map(|p| format_step(&BTreeSet::from([p.clone()]), true))
            .collect();
        steps.push(format!(
            "choose one producer for {f} ({}) and run one of: {}",
            alts.join(" | "),
            choices.join(" or ")
        ));
    }
    let mut tail = format!("after review, regenerate: {}", steps.join(", then "));
    let cons: Vec<_> = cons_chunks
        .iter()
        .filter(|g| !g.is_empty())
        .map(|g| format_step(g, false))
        .collect();
    if !cons.is_empty() {
        tail.push_str(", then ");
        tail.push_str(&cons.join(", then "));
    }
    notes.push(tail);
    notes.join("; ")
}

fn shell_quote(arg: &str) -> String {
    format!("'{}'", arg.replace('\'', "'\\''"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn temporary_names_have_one_spelling() {
        assert!(is_temporary(".budget-kani.json.4242-0.tmp"));
        for name in [
            "budget-kani.json",
            ".budget-kani.json.4242.tmp",
            "..1-2.tmp",
            ".a.x-1.tmp",
        ] {
            assert!(!is_temporary(name), "{name}");
        }
    }

    #[test]
    fn concurrent_writers_never_expose_a_partial_file() {
        let dir = std::env::temp_dir().join(format!("merci-atomic-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let target = dir.join("record.json");
        let contents: Vec<Vec<u8>> = (0..8u8).map(|writer| vec![writer; 1 << 16]).collect();
        std::thread::scope(|scope| {
            for bytes in &contents {
                let target = &target;
                scope.spawn(move || {
                    for _ in 0..20 {
                        write_atomic(target, bytes).unwrap();
                    }
                });
            }
        });
        let written = fs::read(&target).unwrap();
        assert!(contents.contains(&written), "a mixed or partial file");
        let leftovers = fs::read_dir(&dir).unwrap().count();
        assert_eq!(leftovers, 1, "no temporary file remains");
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn check_command_quotes_roots_and_deduplicates_evidence() {
        let project = ProjectId::new("marcellus").unwrap();
        let a = EvidenceId::new("lean-b").unwrap();
        let b = EvidenceId::new("lean-a").unwrap();
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../merci/Cargo.toml");
        let prefix = if manifest.is_file() {
            format!(
                "cargo run --manifest-path {} --",
                shell_quote(&manifest.display().to_string())
            )
        } else {
            "merci".to_owned()
        };
        assert_eq!(
            check_command(&project, None, [&a, &b, &a]),
            format!("{prefix} check marcellus lean-a lean-b")
        );
        assert_eq!(
            check_command(&project, Some("/tmp/my 'ws'"), [&b]),
            format!("{prefix} --root '/tmp/my '\\''ws'\\''' check marcellus lean-a")
        );
        assert_eq!(
            check_command(&project, Some("=ls"), [&b]),
            format!("{prefix} --root '=ls' check marcellus lean-a")
        );
    }

    #[test]
    fn workspace_check_command_anchors_relative_root_as_absolute_path() {
        let base = std::env::temp_dir().join(format!("wills-rel-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let ws_dir = base.join("nested/ws");
        fs::create_dir_all(ws_dir.join("projects")).unwrap();
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        let abs = ws_dir.canonicalize().unwrap();
        let (a, b): (Vec<_>, Vec<_>) = (cwd.components().collect(), abs.components().collect());
        let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
        let mut rel: PathBuf = (common..a.len()).map(|_| "..").collect();
        rel.extend(b[common..].iter().map(|c| c.as_os_str()));
        assert!(!rel.is_absolute(), "{rel:?}");
        let ws = Workspace::open(&rel).unwrap();
        let (proj, ev) = (
            ProjectId::new("marcellus").unwrap(),
            EvidenceId::new("lean-a").unwrap(),
        );
        let cmd = ws.check_command(&proj, [&ev]).unwrap();
        let q = shell_quote(ws.root().to_str().unwrap());
        assert!(cmd.ends_with(&format!(" --root {q} check marcellus lean-a")));
        assert!(ws.root().is_absolute());
        let other = base.join("elsewhere");
        fs::create_dir_all(&other).unwrap();
        assert_eq!(
            Workspace::open(other.join(ws.root())).unwrap().root(),
            ws.root()
        );
        let project = crate::fixture::project();
        let mut obs = crate::fixture::observed(&project);
        let lean = EvidenceId::new("add-lean").unwrap();
        let tr = EvidenceId::new("add-translation").unwrap();
        let mk = |project, records, observed| Loaded {
            project,
            records,
            observed,
        };
        let rp = |s| RelPath::new(s).unwrap();
        let present = mk(project.clone(), BTreeMap::new(), obs.clone());
        #[cfg(unix)]
        {
            use std::{ffi::OsStr, os::unix::ffi::OsStrExt, os::unix::fs::symlink};
            let link = base.join("utf8-link");
            symlink(&ws_dir, &link).unwrap();
            assert_eq!(Workspace::open(&link).unwrap().root(), ws.root());
            let non_utf8 = Workspace {
                root: PathBuf::from(OsStr::from_bytes(b"/tmp/raw-\xff")),
            };
            let r = non_utf8.root().to_str();
            assert!(r.is_none() && non_utf8.check_command(&proj, []).is_none());
            assert!(repair_advice_for(&present, r, [&lean]).contains("cannot render a copyable"));
        }
        let clean = repair_advice_for(&present, ws.root().to_str(), [&lean]);
        assert!(
            clean.contains("MERCI_LEAN_HOST for configuration [lean]")
                && clean.contains("check demo add-lean`")
                && !clean.contains("add-translation")
                && !clean.contains("--write-generated"),
            "{clean}"
        );
        for out in project.evidence_item(&tr).unwrap().outputs() {
            if let Artifact::Merci(p) = out {
                obs.insert(p, None);
            }
        }
        let (mut ed_obs, mut src_obs) = (
            crate::fixture::observed(&present.project),
            crate::fixture::observed(&present.project),
        );
        let has = |s: &str, xs: &[&str]| {
            for x in xs {
                assert!(s.contains(x), "missing {x:?} in {s}");
            }
        };
        let bef = |s: &str, a: &str, b: &str| assert!(s.find(a) < s.find(b), "{s}");
        let adv = |p, r, o, e: &[&EvidenceId]| {
            repair_advice_for(&mk(p, r, o), ws.root().to_str(), e.iter().copied())
        };
        let (p0, mut recs) = (
            present.project.clone(),
            crate::fixture::all_pass(&present.project, &ed_obs),
        );
        let (types_p, funs_p) = (
            rp("lean/Demo/Budget/Types.lean"),
            rp("lean/Demo/Budget/Funs.lean"),
        );
        let m_t = "modified generated inputs [lean/Demo/Budget/Types.lean]";
        ed_obs.insert(types_p.clone(), Some(Sha256::of(b"broken lean")));
        let ed = adv(p0.clone(), recs.clone(), ed_obs.clone(), &[&lean]);
        has(
            &ed,
            &[
                m_t,
                "regeneration will replace existing generated outputs [lean/Demo/Budget/Funs.lean]",
                "add-translation",
                "--write-generated",
            ],
        );
        recs.remove(&tr);
        let ed_fb = adv(p0.clone(), recs, ed_obs, &[&lean]);
        has(&ed_fb, &[m_t, "add-translation", "--write-generated"]);
        src_obs.insert(rp("lean/Demo/Budget/Proofs.lean"), None);
        let src = adv(p0, BTreeMap::new(), src_obs, &[&lean]);
        assert!(src.starts_with("restore missing source inputs [lean/Demo/Budget/Proofs.lean]"));
        has(&src, &["check demo add-lean`"]);
        let prod = adv(project.clone(), BTreeMap::new(), obs.clone(), &[&lean]);
        let p_tr = format!("--root {q} check demo add-translation --write-generated`");
        let p_ln = format!("--root {q} check demo add-lean`");
        has(&prod, &[&p_tr, &p_ln]);
        bef(&prod, &p_tr, &p_ln);
        // Requesting the translation producer directly when its output is missing still uses --write-generated.
        let prod_only = adv(project, BTreeMap::new(), obs.clone(), &[&tr]);
        has(&prod_only, &[&p_tr]);
        assert!(!prod_only.contains("add-lean"), "{prod_only}");
        let dup_toml = format!(
            "{}\n[[evidence]]\nid=\"add-translation-alt\"\nsummary=\"Alt\"\nconfiguration=\"translation\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/budget.rs\"]\nstart=[\"crate::budget::add\"]\nmodule=\"Demo.Budget\"\n[[evidence]]\nid=\"other-tr-a\"\nsummary=\"A\"\nconfiguration=\"translation\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/lib.rs\"]\nstart=[\"crate::add\"]\nmodule=\"Demo.Other\"\n[[evidence]]\nid=\"other-tr-b\"\nsummary=\"B\"\nconfiguration=\"translation\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/lib.rs\"]\nstart=[\"crate::add\"]\nmodule=\"Demo.Other\"\n[[evidence]]\nid=\"other-lean\"\nsummary=\"L\"\nconfiguration=\"lean\"\nchecker=\"lean\"\nmodules=[\"Demo.Other.Types\", \"Demo.Other.Funs\"]\ntheorems=[]\n",
            crate::fixture::MANIFEST
        );
        let dup_proj = Project::new(&dup_toml, crate::fixture::pin()).unwrap();
        let other_lean = EvidenceId::new("other-lean").unwrap();
        for p in ["lean/Demo/Other/Types.lean", "lean/Demo/Other/Funs.lean"] {
            obs.insert(rp(p), None);
        }
        let msg = adv(
            dup_proj,
            BTreeMap::new(),
            obs.clone(),
            &[&lean, &other_lean],
        );
        let ch_alt = format!("--root {q} check demo add-translation-alt --write-generated`");
        let s3 = format!("--root {q} check demo add-lean other-lean`");
        let fam_b = "Demo.Budget (add-translation | add-translation-alt)";
        let fam_o = "Demo.Other (other-tr-a | other-tr-b)";
        has(&msg, &[fam_b, fam_o, &p_tr, &ch_alt, &s3]);
        assert!(!msg.contains("<PRODUCER>"), "{msg}");
        let split_toml = format!(
            "{}\n[[configuration]]\nid=\"translation-v2\"\npointer-width=64\n[configuration.aeneas]\ncommit=\"2222222222222222222222222222222222222222\"\nsha256=\"2222222222222222222222222222222222222222222222222222222222222222\"\n[configuration.charon]\ncommit=\"3333333333333333333333333333333333333333\"\nsha256=\"3333333333333333333333333333333333333333333333333333333333333333\"\ndriver-sha256=\"4444444444444444444444444444444444444444444444444444444444444444\"\nrustc=\"1.98.0\"\n[[evidence]]\nid=\"other-tr\"\nsummary=\"Other\"\nconfiguration=\"translation-v2\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/lib.rs\"]\nstart=[\"crate::add\"]\nmodule=\"Demo.Other\"\n[[evidence]]\nid=\"other-lean\"\nsummary=\"L\"\nconfiguration=\"lean\"\nchecker=\"lean\"\nmodules=[\"Demo.Other.Types\", \"Demo.Other.Funs\"]\ntheorems=[]\n",
            crate::fixture::MANIFEST
        );
        let sp = Project::new(&split_toml, crate::fixture::pin()).unwrap();
        let sm = adv(sp, BTreeMap::new(), obs.clone(), &[&lean, &other_lean]);
        let s2 = format!("--root {q} check demo other-tr --write-generated`");
        let e1 = "MERCI_AENEAS_ROOT for configuration [translation]";
        let e2 = "MERCI_AENEAS_ROOT for configuration [translation-v2]";
        has(&sm, &[&p_tr, &s2, &s3, e1, e2]);
        bef(&sm, &p_tr, &s3);
        bef(&sm, &s2, &s3);
        let mix_toml = format!(
            "{split_toml}\n[[evidence]]\nid=\"add-translation-alt\"\nsummary=\"Alt\"\nconfiguration=\"translation\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/budget.rs\"]\nstart=[\"crate::budget::add\"]\nmodule=\"Demo.Budget\"\n"
        );
        let mp = Project::new(&mix_toml, crate::fixture::pin()).unwrap();
        let mm = adv(mp.clone(), BTreeMap::new(), obs, &[&lean, &other_lean]);
        has(&mm, &[&s2, fam_b, &p_tr, &ch_alt, &s3]);
        bef(&mm, &s2, &s3);
        bef(&mm, &ch_alt, &s3);
        let mut mx_obs = crate::fixture::observed(&mp);
        let mut mx_recs = crate::fixture::all_pass(&mp, &mx_obs);
        let alt_tr = EvidenceId::new("add-translation-alt").unwrap();
        let (h_at, h_af) = (Sha256::of(b"alt types"), Sha256::of(b"alt funs"));
        let mut alt_rec = mx_recs[&tr].clone();
        alt_rec.evidence = alt_tr.clone();
        alt_rec.outputs.insert(Artifact::Merci(types_p), h_at);
        alt_rec
            .outputs
            .insert(Artifact::Merci(funs_p.clone()), h_af);
        mx_recs.insert(alt_tr, alt_rec);
        mx_obs.insert(funs_p, Some(h_af));
        let mx = adv(mp, mx_recs, mx_obs, &[&lean]);
        has(&mx, &["modified generated inputs", fam_b]);
        // Types-only Lean check is unaffected when sibling Funs.lean is edited.
        let types_only_toml = format!(
            "{}\n[[evidence]]\nid=\"types-lean\"\nsummary=\"Types only\"\nconfiguration=\"lean\"\nchecker=\"lean\"\nmodules=[\"Demo.Budget.Types\"]\ntheorems=[]\n",
            crate::fixture::MANIFEST
        );
        let top = Project::new(&types_only_toml, crate::fixture::pin()).unwrap();
        let mut to_obs = crate::fixture::observed(&top);
        let to_recs = crate::fixture::all_pass(&top, &to_obs);
        to_obs.insert(
            rp("lean/Demo/Budget/Funs.lean"),
            Some(Sha256::of(b"edited funs")),
        );
        let t_lean = EvidenceId::new("types-lean").unwrap();
        let to_adv = adv(top.clone(), to_recs.clone(), to_obs.clone(), &[&t_lean]);
        assert!(
            to_adv.contains("check demo types-lean`")
                && !to_adv.contains("add-translation")
                && !to_adv.contains("modified generated"),
            "{to_adv}"
        );
        // When Types.lean is missing and sibling Funs.lean is edited, identify Funs.lean before --write-generated.
        to_obs.insert(rp("lean/Demo/Budget/Types.lean"), None);
        let to_miss = adv(top, to_recs, to_obs, &[&t_lean]);
        has(
            &to_miss,
            &[
                "modified generated inputs [lean/Demo/Budget/Funs.lean]",
                "add-translation --write-generated",
                "check demo types-lean`",
            ],
        );
        // Mixed-width translation (64-bit vs 32-bit) + 32-bit Kani: advise matching host width.
        let mw_toml = format!(
            "{}\n[[configuration]]\nid=\"translation-32\"\npointer-width=32\n[configuration.aeneas]\ncommit=\"2222222222222222222222222222222222222222\"\nsha256=\"2222222222222222222222222222222222222222222222222222222222222222\"\n[configuration.charon]\ncommit=\"3333333333333333333333333333333333333333\"\nsha256=\"3333333333333333333333333333333333333333333333333333333333333333\"\ndriver-sha256=\"4444444444444444444444444444444444444444444444444444444444444444\"\nrustc=\"1.98.0\"\n[[configuration]]\nid=\"kani-32\"\nkani=\"0.62.0\"\npointer-width=32\n[[evidence]]\nid=\"other-tr-32\"\nsummary=\"Other 32\"\nconfiguration=\"translation-32\"\nchecker=\"translation\"\ncrate=\"demo\"\nedition=\"2024\"\nfiles=[\"src/lib.rs\"]\nstart=[\"crate::add\"]\nmodule=\"Demo.Other\"\n[[evidence]]\nid=\"other-lean\"\nsummary=\"L\"\nconfiguration=\"lean\"\nchecker=\"lean\"\nmodules=[\"Demo.Other.Types\", \"Demo.Other.Funs\"]\ntheorems=[]\n[[evidence]]\nid=\"add-kani-32\"\nsummary=\"K32\"\nconfiguration=\"kani-32\"\nchecker=\"kani\"\nfile=\"src/budget.rs\"\nharness=\"add_bounds\"\n",
            crate::fixture::MANIFEST
        );
        let mwp = Project::new(&mw_toml, crate::fixture::pin()).unwrap();
        let mut mw_obs = crate::fixture::observed(&mwp);
        for p in [
            "lean/Demo/Budget/Types.lean",
            "lean/Demo/Budget/Funs.lean",
            "lean/Demo/Other/Types.lean",
            "lean/Demo/Other/Funs.lean",
        ] {
            mw_obs.insert(rp(p), None);
        }
        let kani32 = EvidenceId::new("add-kani-32").unwrap();
        let mwa = adv(mwp, BTreeMap::new(), mw_obs, &[&lean, &other_lean, &kani32]);
        has(
            &mwa,
            &[
                "64-bit host",
                "32-bit host",
                "translation-32",
                "kani-32",
                "matching",
                "MERCI_LEAN_HOST for configuration [lean]",
            ],
        );
        // Oversized compatible batch splits under MAX_CHECK_CMD_BYTES, keeping producers before consumers.
        let mut big_toml = crate::fixture::MANIFEST.to_owned();
        let mut big_ids = Vec::new();
        for i in 0..700 {
            let name = format!("lean-{i:04}-{}", "x".repeat(100));
            big_toml.push_str(&format!(
                "\n[[evidence]]\nid=\"{name}\"\nsummary=\"Big\"\nconfiguration=\"lean\"\nchecker=\"lean\"\nmodules=[\"Demo.Budget.Types\"]\ntheorems=[]\n"
            ));
            big_ids.push(EvidenceId::new(&name).unwrap());
        }
        let bp = Project::new(&big_toml, crate::fixture::pin()).unwrap();
        let mut big_obs = crate::fixture::observed(&bp);
        big_obs.insert(rp("lean/Demo/Budget/Types.lean"), None);
        let big_refs: Vec<&EvidenceId> = big_ids.iter().collect();
        let big_adv = adv(bp, BTreeMap::new(), big_obs, &big_refs);
        let cmds: Vec<&str> = big_adv.split('`').skip(1).step_by(2).collect();
        assert!(
            cmds.len() >= 3,
            "expected split batches, got {}",
            cmds.len()
        );
        assert!(
            cmds[0].contains("add-translation --write-generated"),
            "{}",
            cmds[0]
        );
        for c in &cmds {
            assert!(c.len() <= MAX_CHECK_CMD_BYTES, "cmd too long: {}", c.len());
        }
        for c in &cmds[1..] {
            assert!(!c.contains("--write-generated"), "{c}");
        }
        fs::remove_dir_all(&base).unwrap();
    }
}
