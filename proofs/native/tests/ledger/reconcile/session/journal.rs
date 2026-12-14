//! Owned filesystem journals and Git exclusion for reconciliation transitions.

use super::{
    Path, PathBuf, Replay, Result, directory, fs, regular_bytes, regular_text, sync_directory,
};
use std::io::Write as _;

fn candidate_key(candidate: &Path) -> String {
    super::super::fingerprint(&serde_json::json!(candidate))
}

fn record_path(git_directory: &Path, candidate: &Path) -> PathBuf {
    git_directory
        .join("minerva-installations")
        .join(candidate_key(candidate))
}

pub(super) fn mode(path: &Path) -> Result<u32> {
    let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    if !metadata.is_file() {
        return Err(format!("nonregular installation file: {}", path.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        Ok(metadata.permissions().mode() & 0o7777)
    }
    #[cfg(not(unix))]
    {
        Ok(u32::from(metadata.permissions().readonly()))
    }
}

pub(super) fn set_mode(file: &fs::File, mode: u32) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        file.set_permissions(fs::Permissions::from_mode(mode))
            .map_err(|e| e.to_string())
    }
    #[cfg(not(unix))]
    {
        let _ = (file, mode);
        Err("candidate installation currently requires Unix".to_owned())
    }
}

pub(super) struct Journal {
    pub(super) directory: PathBuf,
}

impl Journal {
    pub(super) fn open(replay: &Replay, candidate: &Path, destination: &Path) -> Result<Self> {
        let root = replay.git_directory.join("minerva-installations");
        match fs::create_dir(&root) {
            Ok(()) => sync_directory(&replay.git_directory)?,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e.to_string()),
        }
        directory(&root)?;
        let record = record_path(&replay.git_directory, candidate);
        if !record.try_exists().map_err(|e| e.to_string())? {
            for (index, entry) in fs::read_dir(&root)
                .map_err(|e| e.to_string())?
                .take(super::MAX_BUNDLES)
                .enumerate()
            {
                entry.map_err(|e| e.to_string())?;
                if index + 1 == super::MAX_BUNDLES {
                    return Err("installation journal reaches 512 records; archive reviewed records before continuing".to_owned());
                }
            }
        }
        match fs::create_dir(&record) {
            Ok(()) => sync_directory(&root)?,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e.to_string()),
        }
        directory(&record)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            if fs::metadata(&record).map_err(|e| e.to_string())?.dev()
                != fs::metadata(destination).map_err(|e| e.to_string())?.dev()
            {
                return Err(
                    "installation requires the ledger and Git metadata on the same filesystem"
                        .to_owned(),
                );
            }
        }
        let expected = super::super::encoded(&serde_json::json!([1, candidate])) + "\n";
        let identity = record.join("candidate.json");
        if identity.try_exists().map_err(|e| e.to_string())? {
            if regular_text(&identity)? != expected {
                return Err("installation journal belongs to another candidate".to_owned());
            }
        } else {
            for entry in fs::read_dir(&record).map_err(|e| e.to_string())? {
                if entry.map_err(|e| e.to_string())?.file_name() != ".identity" {
                    return Err(
                        "installation journal lacks its identity; preserving its contents"
                            .to_owned(),
                    );
                }
            }
            let pending = record.join(".identity");
            stage(&pending, &expected, 0o600)?;
            fs::rename(pending, identity).map_err(|e| e.to_string())?;
        }
        let journal = Self { directory: record };
        journal.check(candidate)?;
        sync_directory(&journal.directory)?;
        sync_directory(&root)?;
        Ok(journal)
    }

    pub(super) fn read(git_directory: &Path, candidate: &Path) -> Result<Self> {
        directory(&git_directory.join("minerva-installations"))?;
        let journal = Self {
            directory: record_path(git_directory, candidate),
        };
        directory(&journal.directory)?;
        journal.check(candidate)?;
        Ok(journal)
    }

    fn check(&self, candidate: &Path) -> Result<()> {
        let expected = super::super::encoded(&serde_json::json!([1, candidate])) + "\n";
        if regular_text(&self.directory.join("candidate.json"))? != expected {
            return Err("installation journal belongs to another candidate".to_owned());
        }
        let members = [
            "candidate.json",
            "previous-claims.json",
            "previous-history.pin",
            "next-claims.json",
            "next-history.pin",
            ".staging",
            "staging",
            "next-index",
        ];
        for entry in fs::read_dir(&self.directory)
            .map_err(|e| e.to_string())?
            .take(members.len() + 1)
        {
            if !members
                .iter()
                .any(|name| entry.as_ref().is_ok_and(|entry| entry.file_name() == *name))
            {
                return Err(
                    "unexpected installation journal entry; preserving its contents".to_owned(),
                );
            }
        }
        Ok(())
    }

    pub(super) fn previous(&self, index: usize) -> PathBuf {
        self.directory.join(format!(
            "previous-{}",
            ["claims.json", "history.pin"][index]
        ))
    }

    pub(super) fn next(&self, index: usize) -> PathBuf {
        self.directory
            .join(format!("next-{}", ["claims.json", "history.pin"][index]))
    }
}

// A fully written marker is linked into index.lock without replacing an existing lock.
// The session lock excludes a live owner when recovering our marker after process death.
pub(super) struct GitLock {
    directory: PathBuf,
    marker: PathBuf,
    lock: PathBuf,
    text: String,
}

fn marker_matches(path: &Path, expected: &str) -> bool {
    fs::symlink_metadata(path)
        .is_ok_and(|info| info.is_file() && info.len() == expected.len() as u64)
        && regular_text(path).is_ok_and(|text| text == expected)
}

impl GitLock {
    pub(super) fn acquire(replay: &Replay, candidate: &Path) -> Result<Self> {
        directory(&replay.git_directory)?;
        let key = candidate_key(candidate);
        let text = super::super::encoded(&serde_json::json!({
            "minerva_reconciliation_installation": 1, "candidate": candidate,
        })) + "\n";
        let marker = replay
            .git_directory
            .join(format!("minerva-install-{key}.lock"));
        let lock = replay.git_directory.join("index.lock");
        if lock.try_exists().map_err(|e| e.to_string())? {
            if !marker_matches(&lock, &text) || !marker_matches(&marker, &text) {
                return Err(
                    "Git index is locked by another operation; resume its original operation first"
                        .to_owned(),
                );
            }
        } else {
            stage(&marker, &text, 0o600)?;
            fs::hard_link(&marker, &lock).map_err(|e| format!("acquire Git index lock: {e}"))?;
        }
        let guard = Self {
            directory: replay.git_directory.clone(),
            marker,
            lock,
            text,
        };
        guard.check()?;
        sync_directory(&guard.directory)?;
        Ok(guard)
    }

    pub(super) fn check(&self) -> Result<()> {
        if !marker_matches(&self.lock, &self.text) || !marker_matches(&self.marker, &self.text) {
            return Err("installation lost its Git index lock".to_owned());
        }
        Ok(())
    }

    pub(super) fn release(&self) -> Result<()> {
        self.check()?;
        fs::remove_file(&self.lock).map_err(|e| e.to_string())?;
        fs::remove_file(&self.marker).map_err(|e| e.to_string())?;
        sync_directory(&self.directory)
    }
}

impl Drop for GitLock {
    fn drop(&mut self) {
        if marker_matches(&self.lock, &self.text) {
            let _ = fs::remove_file(&self.lock);
        }
        if marker_matches(&self.marker, &self.text) {
            let _ = fs::remove_file(&self.marker);
        }
        let _ = sync_directory(&self.directory);
    }
}

pub(super) fn stage(path: &Path, text: &str, permissions: u32) -> Result<()> {
    stage_bytes(path, text.as_bytes(), permissions)
}

pub(super) fn stage_bytes(path: &Path, bytes: &[u8], permissions: u32) -> Result<()> {
    match fs::symlink_metadata(path) {
        Ok(_) => {
            unshared_file(path)?;
            let previous = regular_bytes(path)?;
            if !bytes.starts_with(&previous) {
                return Err(format!(
                    "unexpected installation scratch contents: {}",
                    path.display()
                ));
            }
            if previous == bytes && mode(path)? == permissions {
                fs::File::open(path)
                    .and_then(|file| file.sync_all())
                    .map_err(|e| e.to_string())?;
                return Ok(());
            }
            fs::remove_file(path).map_err(|e| e.to_string())?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.to_string()),
    }
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    set_mode(&file, permissions)?;
    file.write_all(bytes)
        .and_then(|()| file.sync_all())
        .map_err(|e| e.to_string())
}

pub(super) fn unshared_file(path: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
        if !metadata.is_file() || metadata.nlink() != 1 {
            return Err(format!(
                "nonregular or shared installation scratch: {}",
                path.display()
            ));
        }
    }
    Ok(())
}
