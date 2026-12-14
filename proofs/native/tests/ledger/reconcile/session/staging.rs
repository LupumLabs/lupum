//! Exact candidate objects, a checked private index, and atomic index publication.

use super::super::{encoded, fingerprint, validate};
use super::install::Originals;
use super::journal::{GitLock, Journal, mode, stage_bytes, unshared_file};
use super::{
    CHECKPOINT, LEDGER, Path, PathBuf, Replay, Result, SavedBundle, Session, Value, directory, fs,
    regular_bytes, regular_text, sync_directory,
};
use crate::ledger::{audit_selected, sha256_hex};
use std::collections::BTreeMap;
use std::io::Write as _;
use std::process::{Command, Stdio};

const PAIR: [(&str, &str); 2] = [("claims.json", LEDGER), ("history.pin", CHECKPOINT)];
const MEMBERS: [&str; 3] = ["before-index", "after-index", "receipt.json"];

struct Index<'a> {
    root: &'a Path,
    path: PathBuf,
}

impl<'a> Index<'a> {
    fn command(&self) -> Command {
        let mut command = Command::new("git");
        command.arg("-C").arg(self.root).args([
            "-c",
            "diff.autoRefreshIndex=false",
            "-c",
            "core.splitIndex=false",
            "-c",
            "core.fsync=objects",
            "-c",
            "core.fsyncMethod=fsync",
        ]);
        command.env("GIT_INDEX_FILE", &self.path);
        command.env("GIT_OPTIONAL_LOCKS", "0");
        command
    }

    fn bytes(&self, args: &[&str]) -> Result<Vec<u8>> {
        let output = self
            .command()
            .args(args)
            .output()
            .map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "private index {}: {}",
                args[0],
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        if output.stdout.len() as u64 > super::MAX_FILE_BYTES {
            return Err("private index output exceeds 64 MiB".to_owned());
        }
        Ok(output.stdout)
    }

    fn text(&self, args: &[&str]) -> Result<String> {
        String::from_utf8(self.bytes(args)?).map_err(|e| e.to_string())
    }

    fn signature(&self, exclude_pair: bool) -> Result<String> {
        let exclusions = [
            format!(":(exclude){LEDGER}"),
            format!(":(exclude){CHECKPOINT}"),
        ];
        let listing = |flag| {
            let mut args = vec!["ls-files", flag, "-z"];
            if exclude_pair {
                args.extend(["--", "."]);
                args.extend(exclusions.iter().map(String::as_str));
            }
            self.text(&args)
        };
        Ok(fingerprint(&serde_json::json!([
            listing("--stage")?,
            listing("-v")?,
        ])))
    }

    fn blob(&self, bytes: &[u8], write: bool) -> Result<String> {
        let mut command = self.command();
        command.args(["hash-object", "--no-filters", "--stdin"]);
        if write {
            command.arg("-w");
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        let written = child
            .stdin
            .take()
            .ok_or("Git stdin unavailable")?
            .write_all(bytes);
        if let Err(error) = written {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("write candidate object: {error}"));
        }
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "write candidate object: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        let object = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
        let object = object.trim();
        if !matches!(object.len(), 40 | 64) || !object.bytes().all(|byte| byte.is_ascii_hexdigit())
        {
            return Err("Git returned an invalid object ID".to_owned());
        }
        Ok(object.to_owned())
    }

    fn check_pair(&self, bundle: &SavedBundle, modes: [u32; 2]) -> Result<()> {
        let mut expected = String::new();
        for ((name, path), mode) in PAIR.into_iter().zip(modes) {
            let object = self.blob(bundle.member(name)?.as_bytes(), false)?;
            expected.push_str(&format!("{mode:o} {object} 0\t{path}\0"));
        }
        if self.text(&["ls-files", "--stage", "-z", "--", LEDGER, CHECKPOINT])? != expected
            || self.text(&["ls-files", "-v", "-z", "--", LEDGER, CHECKPOINT])?
                != format!("H {LEDGER}\0H {CHECKPOINT}\0")
        {
            return Err("private index does not contain the exact candidate pair".to_owned());
        }
        Ok(())
    }

    fn check_anchors(&self, bundle: &SavedBundle) -> Result<()> {
        let ledger =
            super::super::super::admission::parse(bundle.member("claims.json")?.as_bytes())
                .map_err(|e| e.to_string())?;
        validate(&ledger)?;
        let mut anchors = BTreeMap::new();
        for claim in ledger["claims"].as_array().ok_or("missing claims")? {
            for point in claim["touchpoints"]
                .as_array()
                .ok_or("missing touchpoints")?
            {
                let path = point["file"].as_str().ok_or("missing touchpoint file")?;
                let expected = point["sha256"]
                    .as_str()
                    .ok_or("missing touchpoint digest")?;
                if anchors
                    .insert(path, expected)
                    .is_some_and(|previous| previous != expected)
                {
                    return Err(format!("conflicting staged anchor digests: {path}"));
                }
            }
        }
        for (path, expected) in anchors {
            let entries = self.text(&["ls-files", "--stage", "-z", "--", path])?;
            if entries
                .split('\0')
                .filter(|entry| !entry.is_empty())
                .count()
                != 1
                || !["100644 ", "100755 "]
                    .iter()
                    .any(|mode| entries.starts_with(mode))
                || !entries.ends_with(&format!(" 0\t{path}\0"))
            {
                return Err(format!("staged anchor must be one regular file: {path}"));
            }
            let bytes = self.bytes(&["cat-file", "blob", &format!(":{path}")])?;
            if sha256_hex(&bytes) != expected {
                return Err(format!(
                    "staged anchor differs from the reviewed worktree: {path}"
                ));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Before,
    Staged,
}

struct StagedIndex {
    before: String,
    after: String,
    bytes: Vec<u8>,
    mode: u32,
    tree: String,
}

impl StagedIndex {
    fn load(root: &Path, path: &Path, bundle: &SavedBundle, modes: [u32; 2]) -> Result<Self> {
        directory(path)?;
        let names = fs::read_dir(path)
            .map_err(|e| e.to_string())?
            .take(MEMBERS.len() + 1)
            .map(|entry| entry.map(|entry| entry.file_name()))
            .collect::<std::io::Result<Vec<_>>>()
            .map_err(|e| e.to_string())?;
        if names.len() != MEMBERS.len()
            || names
                .iter()
                .any(|name| !MEMBERS.iter().any(|member| name == member))
        {
            return Err("unexpected staged-index record inventory".to_owned());
        }
        let receipt: Value = serde_json::from_str(&regular_text(&path.join("receipt.json"))?)
            .map_err(|e| e.to_string())?;
        let before = Index {
            root,
            path: path.join("before-index"),
        };
        let after = Index {
            root,
            path: path.join("after-index"),
        };
        let before_bytes = regular_bytes(&before.path)?;
        let bytes = regular_bytes(&after.path)?;
        if receipt["schema"] != 1
            || receipt["before_sha256"] != sha256_hex(&before_bytes)
            || receipt["after_sha256"] != sha256_hex(&bytes)
        {
            return Err("staged-index record was changed".to_owned());
        }
        let original = before.signature(false)?;
        if bundle.context["replay"]["index_sha256"] != original
            || before.signature(true)? != after.signature(true)?
        {
            return Err("staging changed unrelated index entries or flags".to_owned());
        }
        after.check_pair(bundle, modes)?;
        after.check_anchors(bundle)?;
        let tree = receipt["tree"]
            .as_str()
            .ok_or("staging record lacks its tree")?;
        let resolved = after.text(&[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{tree}^{{tree}}"),
        ])?;
        if resolved.trim() != tree {
            return Err("staging record tree is not an object ID".to_owned());
        }
        after.text(&[
            "diff",
            "--cached",
            "--quiet",
            "--no-ext-diff",
            "--no-textconv",
            "--ignore-submodules=none",
            tree,
            "--",
        ])?;
        let mode = receipt["mode"]
            .as_u64()
            .filter(|mode| *mode <= 0o7777)
            .ok_or("invalid index mode")? as u32;
        Ok(Self {
            before: original,
            after: after.signature(false)?,
            bytes,
            mode,
            tree: tree.to_owned(),
        })
    }

    fn phase(&self, replay: &Replay, bundle: &SavedBundle) -> Result<Phase> {
        let mut expected = bundle.context["replay"].clone();
        expected["index_sha256"] = Value::from(replay.index.clone());
        if replay.context() != expected {
            return Err("rebase or worktree changed after candidate preparation".to_owned());
        }
        if replay.index == self.before {
            Ok(Phase::Before)
        } else if replay.index == self.after {
            Ok(Phase::Staged)
        } else {
            Err(
                "index differs from both recorded before and staged states; preserving it"
                    .to_owned(),
            )
        }
    }
}

fn clear_pending(path: &Path) -> Result<()> {
    directory(path)?;
    let allowed = [
        "before-index",
        "before-index.lock",
        "after-index",
        "after-index.lock",
        "receipt.json",
    ];
    let mut paths = Vec::new();
    for entry in fs::read_dir(path)
        .map_err(|e| e.to_string())?
        .take(allowed.len() + 1)
    {
        let entry = entry.map_err(|e| e.to_string())?;
        if !allowed.iter().any(|name| entry.file_name() == *name) {
            return Err("unexpected incomplete staging record; preserving it".to_owned());
        }
        unshared_file(&entry.path())?;
        paths.push(entry.path());
    }
    for path in paths {
        fs::remove_file(path).map_err(|e| e.to_string())?;
    }
    fs::remove_dir(path).map_err(|e| e.to_string())
}

fn prepare(
    replay: &Replay,
    bundle: &SavedBundle,
    journal: &Journal,
    modes: [u32; 2],
    observe: &mut impl FnMut(Point) -> Result<()>,
) -> Result<StagedIndex> {
    let record = journal.directory.join("staging");
    if record.try_exists().map_err(|e| e.to_string())? {
        return StagedIndex::load(&replay.worktree, &record, bundle, modes);
    }
    if replay.context() != bundle.context["replay"] {
        return Err("candidate's original index or rebase changed before staging".to_owned());
    }
    let pending = journal.directory.join(".staging");
    if pending.try_exists().map_err(|e| e.to_string())? {
        clear_pending(&pending)?;
    }
    fs::create_dir(&pending).map_err(|e| e.to_string())?;
    let actual_index = replay.git_directory.join("index");
    let index_mode = mode(&actual_index)?;
    let before = Index {
        root: &replay.worktree,
        path: pending.join("before-index"),
    };
    stage_bytes(&before.path, &regular_bytes(&actual_index)?, 0o600)?;
    before.text(&["update-index", "--no-split-index"])?;
    let before_bytes = regular_bytes(&before.path)?;
    fs::File::open(&before.path)
        .and_then(|file| file.sync_all())
        .map_err(|e| e.to_string())?;
    observe(Point::OriginalSaved)?;
    let after = Index {
        root: &replay.worktree,
        path: pending.join("after-index"),
    };
    stage_bytes(&after.path, &before_bytes, 0o600)?;
    for ((name, path), mode) in PAIR.into_iter().zip(modes) {
        let object = after.blob(bundle.member(name)?.as_bytes(), true)?;
        after.text(&[
            "update-index",
            "--add",
            "--cacheinfo",
            &format!("{mode:o},{object},{path}"),
        ])?;
    }
    after.text(&[
        "update-index",
        "--no-assume-unchanged",
        "--no-skip-worktree",
        "--",
        LEDGER,
        CHECKPOINT,
    ])?;
    let tree = after.text(&["write-tree"])?;
    let bytes = regular_bytes(&after.path)?;
    fs::File::open(&after.path)
        .and_then(|file| file.sync_all())
        .map_err(|e| e.to_string())?;
    observe(Point::IndexBuilt)?;
    let receipt = serde_json::json!({
        "schema": 1, "before_sha256": sha256_hex(&before_bytes),
        "after_sha256": sha256_hex(&bytes), "tree": tree.trim(), "mode": index_mode,
    });
    stage_bytes(
        &pending.join("receipt.json"),
        encoded(&receipt).as_bytes(),
        0o600,
    )?;
    let checked = StagedIndex::load(&replay.worktree, &pending, bundle, modes)?;
    sync_directory(&pending)?;
    fs::rename(pending, record).map_err(|e| e.to_string())?;
    sync_directory(&journal.directory)?;
    Ok(checked)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::ledger::reconcile) enum Point {
    Locked,
    OriginalSaved,
    IndexBuilt,
    Planned,
    BeforePublish,
    Published,
}

pub(in crate::ledger::reconcile) fn require_git_version(reported: &str) -> Result<()> {
    let version = reported
        .strip_prefix("git version ")
        .and_then(|value| value.split_ascii_whitespace().next());
    let supported = version
        .and_then(|value| {
            let mut parts = value.split('.');
            Some((
                parts.next()?.parse::<u32>().ok()?,
                parts.next()?.parse::<u32>().ok()?,
            ))
        })
        .is_some_and(|version| version >= (2, 36));
    if supported {
        Ok(())
    } else {
        Err("candidate staging requires Git 2.36 or newer for durable object writes".to_owned())
    }
}

pub(in crate::ledger::reconcile) fn stage_with(
    root: &Path,
    candidate: &Path,
    mut observe: impl FnMut(Point) -> Result<()>,
) -> Result<String> {
    if !cfg!(unix) {
        return Err("candidate staging currently requires Unix".to_owned());
    }
    if std::env::var_os("GIT_INDEX_FILE").is_some() {
        return Err("candidate staging requires the worktree's normal Git index".to_owned());
    }
    require_git_version(super::git(root, &["version"])?.trim())?;
    if !candidate.is_absolute() || candidate.file_name().is_none() {
        return Err("candidate must be an absolute bundle directory".to_owned());
    }
    directory(candidate)?;
    let candidate = fs::canonicalize(candidate).map_err(|e| e.to_string())?;
    let bundle = Session::read_bundle(&candidate)?;
    // Admit the sealed selected bytes before creating session or Git lock state.
    super::super::super::admission::parse(bundle.member("claims.json")?.as_bytes())
        .map_err(|e| format!("candidate ledger: {e}"))?;
    let replay = Replay::read(root)?;
    let session = Session::open(
        root,
        candidate.parent().ok_or("candidate lacks its session")?,
        &replay.identity(),
    )?;
    let lock = GitLock::acquire(&replay, &candidate)?;
    let pair = Originals::check_installed(root, &bundle)?;
    bundle.check_recipe(&session, &replay)?;
    audit_selected(
        root,
        bundle.member("claims.json")?.as_bytes(),
        bundle.member("history.pin")?,
    )?;
    let journal = Journal::open(
        &replay,
        &candidate,
        &super::install::ledger_directory(root)?,
    )?;
    observe(Point::Locked)?;
    let staged = prepare(&replay, &bundle, &journal, pair.git_modes(), &mut observe)?;
    observe(Point::Planned)?;
    let validate = || -> Result<Phase> {
        lock.check()?;
        let current = Replay::read(root)?;
        let phase = staged.phase(&current, &bundle)?;
        if mode(&current.git_directory.join("index"))? != staged.mode {
            return Err("index permissions changed after staging preparation".to_owned());
        }
        Originals::check_installed(root, &bundle)?;
        bundle.check_recipe(&session, &current)?;
        Ok(phase)
    };
    if validate()? == Phase::Before {
        let pending = journal.directory.join("next-index");
        stage_bytes(&pending, &staged.bytes, staged.mode)?;
        sync_directory(&journal.directory)?;
        observe(Point::BeforePublish)?;
        validate()?;
        unshared_file(&pending)?;
        if regular_bytes(&pending)? != staged.bytes || mode(&pending)? != staged.mode {
            return Err("pending index changed; preserving it".to_owned());
        }
        fs::rename(&pending, replay.git_directory.join("index")).map_err(|e| e.to_string())?;
        sync_directory(&replay.git_directory)?;
        sync_directory(&journal.directory)?;
        observe(Point::Published)?;
    }
    if validate()? != Phase::Staged {
        return Err("candidate index publication did not finish".to_owned());
    }
    let pending = journal.directory.join("next-index");
    if pending.try_exists().map_err(|e| e.to_string())? {
        unshared_file(&pending)?;
        if regular_bytes(&pending)? != staged.bytes || mode(&pending)? != staged.mode {
            return Err("pending index changed; preserving it".to_owned());
        }
        fs::remove_file(pending).map_err(|e| e.to_string())?;
        sync_directory(&journal.directory)?;
    }
    lock.release()?;
    Ok(staged.tree)
}

pub(in crate::ledger::reconcile) fn stage(root: &Path, candidate: &Path) -> Result<String> {
    stage_with(root, candidate, |_| Ok(()))
}

pub(super) struct RecordedStage {
    pub(super) tree: String,
    pub(super) index: String,
}

pub(super) fn recorded(
    root: &Path,
    candidate: &Path,
    bundle: &SavedBundle,
) -> Result<RecordedStage> {
    let git_directory = PathBuf::from(
        super::git(root, &["rev-parse", "--path-format=absolute", "--git-dir"])?.trim(),
    );
    let journal = Journal::read(&git_directory, candidate)?;
    let original = Originals::from_bundle(bundle)?;
    let saved = StagedIndex::load(
        root,
        &journal.directory.join("staging"),
        bundle,
        original.git_modes(),
    )?;
    Ok(RecordedStage {
        tree: saved.tree,
        index: saved.after,
    })
}
