//! Reading a pinned project's tree from Git objects, never its working tree,
//! so local edits in a checkout cannot leak into a pin or a check.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use crate::{Pin, ProjectId, RelPath, Revision, Sha256, workspace::MAX_FILE};

use crate::exec;

const GIT: Duration = Duration::from_secs(300);

/// A local clone of a pinned project.
pub struct Checkout {
    dir: PathBuf,
}

fn git(dir: &Path) -> Command {
    let mut command = Command::new("git");
    command
        .arg("-C")
        .arg(dir)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        // A pin names a commit's own tree, never a local replacement for it.
        .env("GIT_NO_REPLACE_OBJECTS", "1");
    command
}

impl Checkout {
    /// Opens the clone at `dir`.
    ///
    /// # Errors
    ///
    /// When `dir` is not a Git checkout.
    pub fn open(dir: &Path) -> Result<Self, String> {
        exec::output(git(dir).args(["rev-parse", "--git-dir"]), GIT)
            .map_err(|error| format!("{} is not a Git checkout: {error}", dir.display()))?;
        Ok(Self {
            dir: dir.to_owned(),
        })
    }

    /// The full commit a revision names.
    pub fn resolve(&self, revision: &str) -> Result<Revision, String> {
        if revision.starts_with('-') {
            return Err(format!("refusing revision {revision:?}"));
        }
        let spec = format!("{revision}^{{commit}}");
        let full = exec::output(
            git(&self.dir).args([
                "rev-parse",
                "--verify",
                "--quiet",
                "--end-of-options",
                &spec,
            ]),
            GIT,
        )
        .map_err(|_| format!("{revision} is not a commit in {}", self.dir.display()))?;
        full.trim().parse().map_err(|error| format!("{error}"))
    }

    /// Every blob at `revision`, or only those under `only`, by path.
    /// Submodule entries are skipped: they are not files of this tree.
    pub fn files(
        &self,
        revision: &Revision,
        only: Option<&[RelPath]>,
    ) -> Result<BTreeMap<RelPath, Vec<u8>>, String> {
        let mut list = git(&self.dir);
        list.args(["ls-tree", "-r", "-z", "--full-tree", revision.as_str()]);
        if let Some(paths) = only {
            list.arg("--").args(paths.iter().map(RelPath::as_str));
        }
        let listing = exec::output(&mut list, GIT)?;
        let mut entries = Vec::new();
        for entry in listing.split('\0').filter(|entry| !entry.is_empty()) {
            let (meta, path) = entry.split_once('\t').ok_or("malformed ls-tree entry")?;
            let mut fields = meta.split(' ');
            let (Some(_mode), Some(kind), Some(object)) =
                (fields.next(), fields.next(), fields.next())
            else {
                return Err("malformed ls-tree entry".into());
            };
            match kind {
                "blob" => entries.push((
                    RelPath::new(path).map_err(|error| error.to_string())?,
                    object.to_owned(),
                )),
                "commit" => {}
                other => return Err(format!("unexpected {other} entry at {path}")),
            }
        }
        if let Some(paths) = only {
            for path in paths {
                if !entries.iter().any(|(entry, _)| entry == path) {
                    return Err(format!("{path} is not a file at {revision}"));
                }
            }
        }
        let input: String = entries
            .iter()
            .map(|(_, object)| format!("{object}\n"))
            .collect();
        let batch = exec::run(
            git(&self.dir).args(["cat-file", "--batch"]),
            Some(input.into_bytes()),
            GIT,
        )?;
        if !batch.status.success() {
            return Err(format!(
                "git cat-file failed: {}",
                String::from_utf8_lossy(&batch.stderr)
            ));
        }
        let mut rest = batch.stdout.as_slice();
        let mut files = BTreeMap::new();
        for (path, object) in entries {
            let header_end = rest
                .iter()
                .position(|&byte| byte == b'\n')
                .ok_or("truncated cat-file output")?;
            let header = std::str::from_utf8(&rest[..header_end]).map_err(|_| "cat-file header")?;
            let mut fields = header.split(' ');
            if fields.next() != Some(object.as_str()) || fields.next() != Some("blob") {
                return Err(format!("cat-file answered {header:?} for {path}"));
            }
            let size: usize = fields
                .next()
                .and_then(|size| size.parse().ok())
                .ok_or("cat-file size")?;
            if size as u64 > MAX_FILE {
                return Err(format!("{path} exceeds the read limit"));
            }
            let body = &rest[header_end + 1..];
            if body.len() < size + 1 || body[size] != b'\n' {
                return Err("truncated cat-file output".into());
            }
            files.insert(path, body[..size].to_vec());
            rest = &body[size + 1..];
        }
        Ok(files)
    }

    /// A pin of every file at `revision`.
    pub fn pin(
        &self,
        project: &ProjectId,
        origin: &str,
        revision: Revision,
    ) -> Result<(Pin, BTreeMap<RelPath, Vec<u8>>), String> {
        let files = self.files(&revision, None)?;
        let pin = Pin {
            project: project.clone(),
            origin: origin.to_owned(),
            revision,
            files: files
                .iter()
                .map(|(path, bytes)| (path.clone(), Sha256::of(bytes)))
                .collect(),
        };
        Ok((pin, files))
    }

    /// Pinned files at the pin's revision, each checked against its digest.
    pub fn staged(
        &self,
        pin: &Pin,
        paths: &[RelPath],
    ) -> Result<BTreeMap<RelPath, Vec<u8>>, String> {
        let files = self.files(&pin.revision, Some(paths))?;
        for (path, bytes) in &files {
            if pin.files.get(path) != Some(&Sha256::of(bytes)) {
                return Err(format!("{path} at {} does not match the pin", pin.revision));
            }
        }
        Ok(files)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(dir: &Path, args: &[&str]) -> String {
        let output = Command::new("git")
            .arg("-C")
            .arg(dir)
            .args([
                "-c",
                "user.name=merci",
                "-c",
                "user.email=merci@example.invalid",
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    }

    #[test]
    fn a_local_replacement_does_not_change_what_a_commit_pins() {
        let dir = std::env::temp_dir().join(format!("merci-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        run(&dir, &["init", "-q"]);
        std::fs::write(dir.join("f"), "original").unwrap();
        run(&dir, &["add", "f"]);
        run(&dir, &["commit", "-q", "-m", "original"]);
        let original = run(&dir, &["rev-parse", "HEAD"]);
        std::fs::write(dir.join("f"), "replacement").unwrap();
        run(&dir, &["commit", "-q", "-am", "replacement"]);
        let replacement = run(&dir, &["rev-parse", "HEAD"]);
        run(&dir, &["replace", &original, &replacement]);
        assert_eq!(
            run(&dir, &["cat-file", "blob", &format!("{original}:f")]),
            "replacement"
        );
        let checkout = Checkout::open(&dir).unwrap();
        let revision: Revision = original.parse().unwrap();
        let files = checkout.files(&revision, None).unwrap();
        assert_eq!(files[&RelPath::new("f").unwrap()], b"original");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
