//! Immutable candidate journals with receipt selection from retained target history.

use super::{CHECKPOINT, LEDGER, Path, Result, Value, fs, git, revision, snapshot};
use std::io::Read;
use std::path::PathBuf;

pub(super) mod continuation;
pub(super) mod install;
mod journal;
pub(super) mod staging;
pub(super) use install::adopt;

const MAX_BUNDLES: usize = 512;
const MAX_FILE_BYTES: u64 = 64 * 1024 * 1024;
const MEMBERS: [&str; 10] = [
    "claims.json",
    "history.pin",
    "report.json",
    "base-claims.json",
    "target-claims.json",
    "source-claims.json",
    "target-history.pin",
    "session-context.json",
    "worktree-claims.json",
    "worktree-history.pin",
];

#[derive(Debug, PartialEq, Eq)]
struct Replay {
    worktree: PathBuf,
    git_directory: PathBuf,
    branch: String,
    original: String,
    onto: String,
    plan: String,
    source: String,
    base: String,
    target: String,
    changes: String,
    index: String,
}

impl Replay {
    fn read(root: &Path) -> Result<Self> {
        let git_directory =
            PathBuf::from(git(root, &["rev-parse", "--path-format=absolute", "--git-dir"])?.trim());
        let rebase = git_directory.join("rebase-merge");
        directory(&rebase)
            .map_err(|_| "session requires a paused merge-backend rebase".to_owned())?;
        let original = revision(root, regular_text(&rebase.join("orig-head"))?.trim())?;
        let onto = revision(root, regular_text(&rebase.join("onto"))?.trim())?;
        let source = revision(root, "REBASE_HEAD")?;
        let base = revision(root, "REBASE_HEAD^1")?;
        let target = revision(root, "HEAD")?;
        git(root, &["merge-base", "--is-ancestor", &source, &original])?;
        git(root, &["merge-base", "--is-ancestor", &onto, &target])?;
        let plan = ["done", "git-rebase-todo"]
            .into_iter()
            .map(|name| regular_text(&rebase.join(name)))
            .collect::<Result<Vec<_>>>()?
            .join("\n");
        let plan = plan
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
            .collect::<Vec<_>>();
        let excludes = [
            ".".to_owned(),
            format!(":(exclude){LEDGER}"),
            format!(":(exclude){CHECKPOINT}"),
        ];
        let diff = |cached: bool| {
            let mut args = vec![
                "diff",
                "--binary",
                "--no-ext-diff",
                "--no-textconv",
                "--ignore-submodules=none",
            ];
            if cached {
                args.push("--cached");
            }
            args.extend(["HEAD", "--"]);
            args.extend(excludes.iter().map(String::as_str));
            git(root, &args)
        };
        Ok(Self {
            worktree: fs::canonicalize(root).map_err(|e| e.to_string())?,
            git_directory,
            branch: regular_text(&rebase.join("head-name"))?.trim().to_owned(),
            original,
            onto,
            plan: super::fingerprint(&serde_json::json!(plan)),
            source,
            base,
            target,
            changes: super::fingerprint(&serde_json::json!([diff(false)?, diff(true)?])),
            index: super::fingerprint(&serde_json::json!([
                git(root, &["ls-files", "--stage", "-z"])?,
                git(root, &["ls-files", "-v", "-z"])?,
            ])),
        })
    }

    fn identity(&self) -> Value {
        serde_json::json!({
            "schema": 2, "worktree": self.worktree, "git_directory": self.git_directory,
            "branch": self.branch, "original": self.original, "onto": self.onto,
            "plan_sha256": self.plan,
        })
    }

    fn context(&self) -> Value {
        serde_json::json!({
            "identity": self.identity(), "source": self.source, "base": self.base,
            "target": self.target, "nonledger_changes_sha256": self.changes,
            "index_sha256": self.index,
        })
    }
}

fn directory(path: &Path) -> Result<()> {
    if !fs::symlink_metadata(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .is_dir()
    {
        return Err(format!("expected a concrete directory: {}", path.display()));
    }
    Ok(())
}

fn regular_text(path: &Path) -> Result<String> {
    String::from_utf8(regular_bytes(path)?).map_err(|e| e.to_string())
}

fn regular_bytes(path: &Path) -> Result<Vec<u8>> {
    let info = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !info.is_file() || info.len() > MAX_FILE_BYTES {
        return Err(format!(
            "nonregular or oversized session file: {}",
            path.display()
        ));
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err(format!("nonregular session file: {}", path.display()));
    }
    let mut bytes = Vec::new();
    file.take(MAX_FILE_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_FILE_BYTES {
        return Err("session file grew beyond its limit".to_owned());
    }
    Ok(bytes)
}

fn json(text: &str) -> Result<Value> {
    serde_json::from_str(text).map_err(|e| e.to_string())
}

fn digest(files: &[(&str, String)]) -> String {
    super::fingerprint(&Value::Array(
        files
            .iter()
            .map(|(name, text)| {
                serde_json::json!([name, super::super::sha256_hex(text.as_bytes())])
            })
            .collect(),
    ))
}

struct Session {
    root: PathBuf,
    lock: fs::File,
}

impl Drop for Session {
    fn drop(&mut self) {
        // Forked children can retain the open file description after this owner closes it.
        let _ = self.lock.unlock();
    }
}

struct SavedBundle {
    files: Vec<(&'static str, String)>,
    report: Value,
    context: Value,
}

impl SavedBundle {
    fn check_recipe(&self, session: &Session, replay: &Replay) -> Result<()> {
        let rationale = self.context["rationale"]
            .as_str()
            .ok_or("candidate lacks its rationale")?;
        if rationale == super::PLACEHOLDER || self.report["placeholder_rationale"] != false {
            return Err(
                "draft candidate cannot be adopted; review and regenerate with a rationale"
                    .to_owned(),
            );
        }
        let date = self.context["date"]
            .as_str()
            .ok_or("candidate lacks its preparation date")?;
        let prior = session.prior(&replay.worktree, replay)?;
        let regenerated = super::prepare_bundle_at(
            &replay.worktree,
            &replay.base,
            &replay.source,
            &replay.target,
            prior.as_ref(),
            rationale,
            date,
        )?;
        for (name, text) in regenerated {
            if self.member(name)? != text {
                return Err(format!(
                    "candidate {name} differs from current reconciliation; prepare a new candidate"
                ));
            }
        }
        Ok(())
    }

    fn member(&self, name: &str) -> Result<&str> {
        self.files
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, text)| text.as_str())
            .ok_or_else(|| format!("missing bundle member: {name}"))
    }
}

fn sync_directory(path: &Path) -> Result<()> {
    fs::File::open(path)
        .and_then(|directory| directory.sync_all())
        .map_err(|e| format!("sync session directory {}: {e}", path.display()))
}

fn clear_pending(path: &Path) -> Result<()> {
    directory(path)?;
    let mut files = Vec::new();
    for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        if !entry.file_type().map_err(|e| e.to_string())?.is_file()
            || !MEMBERS.iter().any(|name| entry.file_name() == *name)
            || files.len() == MEMBERS.len()
        {
            return Err("unexpected entry in incomplete session candidate".to_owned());
        }
        files.push(entry.path());
    }
    for file in files {
        fs::remove_file(file).map_err(|e| e.to_string())?;
    }
    fs::remove_dir(path).map_err(|e| e.to_string())
}

impl Session {
    fn open(root: &Path, path: &Path, identity: &Value) -> Result<Self> {
        super::external_directory(root, path)?;
        match fs::create_dir(path) {
            Ok(()) => (),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e.to_string()),
        }
        directory(path)?;
        let lock_path = path.join("lock");
        match fs::symlink_metadata(&lock_path) {
            Ok(info) if !info.is_file() => return Err("nonregular session lock".to_owned()),
            Ok(_) => (),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.to_string()),
        }
        let lock = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| e.to_string())?;
        lock.try_lock()
            .map_err(|e| format!("session is busy or cannot be locked: {e}"))?;
        let session = Self {
            root: path.to_owned(),
            lock,
        };
        let manifest = path.join("session.json");
        if manifest.try_exists().map_err(|e| e.to_string())? {
            let saved = json(&regular_text(&manifest)?)?;
            if saved["schema"] != identity["schema"] {
                return Err(
                    "unsupported session format; prepare a new session directory".to_owned(),
                );
            }
            if saved != *identity {
                return Err("session belongs to a different worktree or rebase".to_owned());
            }
        } else {
            for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
                let name = entry.map_err(|e| e.to_string())?.file_name();
                if name != "lock" && name != ".identity" {
                    return Err(
                        "session directory lacks its identity; refusing existing contents"
                            .to_owned(),
                    );
                }
            }
            let pending = path.join(".identity");
            // Only this session's interrupted initialization can leave this name.
            match fs::remove_file(&pending) {
                Ok(()) => (),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
            }
            use std::io::Write as _;
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&pending)
                .map_err(|e| e.to_string())?;
            file.write_all((super::encoded(identity) + "\n").as_bytes())
                .map_err(|e| e.to_string())?;
            file.sync_all().map_err(|e| e.to_string())?;
            fs::rename(pending, manifest).map_err(|e| e.to_string())?;
        }
        sync_directory(path)?;
        sync_directory(path.parent().ok_or("session has no parent")?)?;
        Ok(session)
    }

    fn bundles(&self) -> Result<Vec<PathBuf>> {
        let mut bundles = Vec::new();
        for entry in fs::read_dir(&self.root).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name();
            let name = name.to_str().ok_or("non-UTF-8 session entry")?;
            if matches!(name, "session.json" | "lock" | ".candidate") {
                continue;
            }
            let hash = name
                .strip_prefix("step-")
                .ok_or("unexpected session entry")?;
            if hash.len() != 64
                || !hash
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            {
                return Err("invalid session bundle name".to_owned());
            }
            directory(&entry.path())?;
            bundles.push(entry.path());
            if bundles.len() > MAX_BUNDLES {
                return Err("session exceeds 512 candidate bundles".to_owned());
            }
        }
        bundles.sort();
        Ok(bundles)
    }

    fn read_bundle(path: &Path) -> Result<SavedBundle> {
        directory(path)?;
        let names = fs::read_dir(path)
            .map_err(|e| e.to_string())?
            .take(MEMBERS.len() + 1)
            .map(|e| e.map(|e| e.file_name()))
            .collect::<std::io::Result<Vec<_>>>()
            .map_err(|e| e.to_string())?;
        if names.len() != MEMBERS.len()
            || names.iter().any(|name| !MEMBERS.iter().any(|m| name == m))
        {
            return Err("unexpected session bundle inventory".to_owned());
        }
        let files = MEMBERS
            .iter()
            .map(|&name| Ok((name, regular_text(&path.join(name))?)))
            .collect::<Result<Vec<_>>>()?;
        if path.file_name().and_then(|s| s.to_str()) != Some(&format!("step-{}", digest(&files))) {
            return Err("session candidate was modified after publication".to_owned());
        }
        let member = |name| {
            files
                .iter()
                .find(|(key, _)| *key == name)
                .map(|(_, text)| text)
                .ok_or_else(|| format!("missing bundle member: {name}"))
        };
        Ok(SavedBundle {
            report: json(member("report.json")?)?,
            context: json(member("session-context.json")?)?,
            files,
        })
    }

    fn prior(&self, root: &Path, replay: &Replay) -> Result<Option<Value>> {
        let base = super::super::admission::parse(snapshot(root, &replay.base, LEDGER)?.as_bytes())
            .map_err(|e| e.to_string())?;
        let target =
            super::super::admission::parse(snapshot(root, &replay.target, LEDGER)?.as_bytes())
                .map_err(|e| e.to_string())?;
        let source =
            super::super::admission::parse(snapshot(root, &replay.source, LEDGER)?.as_bytes())
                .map_err(|e| e.to_string())?;
        let checked_base = super::ValidatedLedger::new(&base).map_err(|e| format!("base: {e}"))?;
        let checked_target =
            super::ValidatedLedger::new(&target).map_err(|e| format!("target: {e}"))?;
        let checked_source =
            super::ValidatedLedger::new(&source).map_err(|e| format!("source: {e}"))?;
        if super::retained_base(&checked_base, &checked_target, &checked_source, None).is_ok() {
            return Ok(None);
        }
        let mut selected: Option<Value> = None;
        for path in self.bundles()? {
            let bundle = Self::read_bundle(&path)?;
            if bundle.context["replay"]["identity"] != replay.identity() {
                return Err("candidate belongs to a different session".to_owned());
            }
            let report = bundle.report;
            if report["placeholder_rationale"] != false
                || report["source_ledger_sha256"] != super::fingerprint(&base)
            {
                continue;
            }
            let commit = report["source_commit"]
                .as_str()
                .ok_or("receipt lacks source commit")?;
            let commit = revision(root, commit)?;
            if git(
                root,
                &["merge-base", "--is-ancestor", &commit, &replay.base],
            )
            .is_err()
                || super::retained_base(
                    &checked_base,
                    &checked_target,
                    &checked_source,
                    Some(&report),
                )
                .is_err()
            {
                continue;
            }
            // Equivalent receipts may arise from unchanged-ledger commits.
            let continuity = |r: &Value| {
                serde_json::json!([
                    r["source_ledger_sha256"],
                    r["candidate_history_commitment"],
                    r["replayed_reviews"]
                ])
            };
            if selected
                .as_ref()
                .is_some_and(|old| continuity(old) != continuity(&report))
            {
                return Err("ambiguous retained session receipts".to_owned());
            }
            selected = Some(report);
        }
        selected.map(Some).ok_or_else(||
            "no retained receipt with a supplied rationale; reconcile the preceding ledger step first".to_owned())
    }

    fn publish(&self, files: &[(&'static str, String)]) -> Result<PathBuf> {
        if files.len() != MEMBERS.len()
            || files.iter().zip(MEMBERS).any(|((name, text), expected)| {
                *name != expected || text.len() as u64 > MAX_FILE_BYTES
            })
        {
            return Err("invalid or oversized candidate bundle".to_owned());
        }
        let output = self.root.join(format!("step-{}", digest(files)));
        if output.try_exists().map_err(|e| e.to_string())? {
            if Self::read_bundle(&output)?.files != files {
                return Err("candidate content mismatch".to_owned());
            }
            sync_directory(&output)?;
            sync_directory(&self.root)?;
            return Ok(output);
        }
        if self.bundles()?.len() >= MAX_BUNDLES {
            return Err("session exceeds 512 candidate bundles".to_owned());
        }
        let pending = self.root.join(".candidate");
        if pending.try_exists().map_err(|e| e.to_string())? {
            // A held session lock makes this an interrupted, unpublished bundle.
            clear_pending(&pending)?;
        }
        super::write_bundle(&pending, files)?;
        sync_directory(&pending)?;
        fs::rename(&pending, &output).map_err(|e| e.to_string())?;
        sync_directory(&self.root)?;
        Ok(output)
    }
}

/// Read saved snapshots without opening a session or consulting the live worktree.
pub(super) fn explain(path: &Path) -> Result<String> {
    if !path.is_absolute() || path.file_name().is_none() {
        return Err("candidate must be an absolute bundle directory".to_owned());
    }
    let bundle = Session::read_bundle(path)?;
    let parse = |name| {
        super::super::admission::parse(bundle.member(name)?.as_bytes())
            .map_err(|error| format!("{name}: {error}"))
    };
    let target = parse("target-claims.json")?;
    let candidate = parse("claims.json")?;
    let report = parse("report.json")?;
    for (name, field) in [
        ("base-claims.json", "base_ledger_sha256"),
        ("source-claims.json", "source_ledger_sha256"),
    ] {
        let ledger = parse(name)?;
        super::ValidatedLedger::new(&ledger).map_err(|error| format!("{name}: {error}"))?;
        if report[field] != super::fingerprint(&ledger) {
            return Err(format!("report does not match {name}"));
        }
    }
    let account = super::explanation::account(&target, &candidate, &report)?;
    Ok(serde_json::to_string_pretty(&account).expect("JSON value serializes") + "\n")
}

pub(super) fn prepare(root: &Path, path: &Path, rationale: &str) -> Result<PathBuf> {
    let replay = Replay::read(root)?;
    if !git(root, &["diff", "--name-only", "--diff-filter=U"])?
        .lines()
        .any(|path| path == LEDGER || path == CHECKPOINT)
    {
        return Err("session requires an unresolved ledger or checkpoint conflict".to_owned());
    }
    let session = Session::open(root, path, &replay.identity())?;
    let originals = install::Originals::read(root)?;
    let prior = session.prior(root, &replay)?;
    let date = super::super::utc_date(std::time::SystemTime::now())?;
    let mut files = super::prepare_bundle_at(
        root,
        &replay.base,
        &replay.source,
        &replay.target,
        prior.as_ref(),
        rationale,
        &date,
    )?;
    files.push((
        "session-context.json",
        super::encoded(&serde_json::json!({
            "replay": replay.context(), "date": date, "rationale": rationale,
            "permissions": originals.permissions(),
        })) + "\n",
    ));
    files.extend(originals.members());
    if Replay::read(root)? != replay || install::Originals::read(root)? != originals {
        return Err("rebase or tracked inputs moved during preparation; retry".to_owned());
    }
    let output = session.publish(&files)?;
    let report = json(&files[2].1)?;
    let retained = prior
        .as_ref()
        .and_then(|r| r["replayed_reviews"].as_array())
        .map_or(0, Vec::len);
    let total = report["replayed_reviews"].as_array().unwrap().len();
    println!(
        "Session: {} retained mappings, {} new reviews, {} renewals. Evidence review remains required.",
        retained,
        total - retained,
        report["renewals"].as_array().unwrap().len()
    );
    Ok(output)
}
