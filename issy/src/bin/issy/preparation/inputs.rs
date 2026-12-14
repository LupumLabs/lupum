use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::Read,
    path::Path,
};

use rustix::fs::{Mode, OFlags, open, openat};
use sha2::{Digest, Sha256};

use super::{PreparationError, io_error};

const SOURCE_BYTES: usize = 256 * 1024;
const TOTAL_BYTES: usize = 4 * 1024 * 1024;
pub(super) const EXECUTABLE_BYTES: usize = 64 * 1024 * 1024;
pub(super) const INTERFACE_BYTES: usize = 8 * 1024 * 1024;
const SOURCES: &str = include_str!("sources.txt");

pub(super) fn read(file: File, limit: usize) -> Result<Vec<u8>, PreparationError> {
    if !file
        .metadata()
        .map_err(io_error("inspect input"))?
        .is_file()
    {
        return Err(PreparationError::InvalidInput("expected a regular file"));
    }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io_error("read input"))?;
    if bytes.len() > limit {
        return Err(PreparationError::InvalidInput("input exceeds byte limit"));
    }
    Ok(bytes)
}

pub(super) fn root(path: &Path) -> Result<File, PreparationError> {
    open(
        path,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
        Mode::empty(),
    )
    .map(File::from)
    .map_err(|error| io_error("open data root")(error.into()))
}

// Pin each ancestor so replacement cannot redirect later components.
pub(super) fn beneath(root: &File, path: &str) -> Result<File, PreparationError> {
    let mut parent = root.try_clone().map_err(io_error("pin data root"))?;
    let mut components = path.split('/').peekable();
    while let Some(component) = components.next() {
        if component.is_empty() || component == "." || component == ".." {
            return Err(PreparationError::InvalidInput("invalid manifest path"));
        }
        let mut flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        if components.peek().is_some() {
            flags |= OFlags::DIRECTORY;
        }
        parent = openat(&parent, component, flags, Mode::empty())
            .map(File::from)
            .map_err(|error| io_error("open manifest input")(error.into()))?;
    }
    Ok(parent)
}

pub(super) fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

pub(super) struct Sources(BTreeMap<&'static str, Vec<u8>>);

impl Sources {
    pub(super) fn snapshot(path: &Path) -> Result<Self, PreparationError> {
        let root = root(path)?;
        let mut sources = BTreeMap::new();
        let mut total = 0;
        for path in SOURCES.lines() {
            let bytes = read(beneath(&root, path)?, SOURCE_BYTES)?;
            total += bytes.len();
            if total > TOTAL_BYTES {
                return Err(PreparationError::InvalidInput(
                    "builtin sources exceed total byte limit",
                ));
            }
            sources.insert(path, bytes);
        }
        Ok(Self(sources))
    }

    pub(super) fn materialize(&self, root: &Path) -> Result<(), PreparationError> {
        for (path, bytes) in &self.0 {
            let path = root.join(path);
            fs::create_dir_all(path.parent().expect("manifest file has parent"))
                .map_err(io_error("create private source directory"))?;
            fs::write(path, bytes).map_err(io_error("write private source"))?;
        }
        Ok(())
    }

    pub(super) fn verify(&self, path: &Path) -> Result<(), PreparationError> {
        let root = root(path)?;
        for (path, expected) in &self.0 {
            if read(beneath(&root, path)?, SOURCE_BYTES)? != *expected {
                return Err(PreparationError::ChangedInput("private builtin source"));
            }
        }
        Ok(())
    }

    pub(super) fn record(&self) -> serde_json::Value {
        let mut digest = Sha256::new();
        digest.update(b"cubical-builtin-sources-v1\0");
        let files: Vec<_> = self
            .0
            .iter()
            .map(|(path, bytes)| {
                digest.update((path.len() as u64).to_be_bytes());
                digest.update(path.as_bytes());
                digest.update((bytes.len() as u64).to_be_bytes());
                digest.update(bytes);
                serde_json::json!({"path": path, "bytes": bytes.len(), "sha256": hash(bytes)})
            })
            .collect();
        serde_json::json!({"identity_sha256": format!("{:x}", digest.finalize()), "files": files})
    }
}

pub(super) fn native_bytes(path: &Path) -> Result<Vec<u8>, PreparationError> {
    use std::os::unix::fs::PermissionsExt;
    let file = crate::source::open(path.as_os_str()).map_err(io_error("open native Agda"))?;
    if file
        .metadata()
        .map_err(io_error("inspect native Agda"))?
        .permissions()
        .mode()
        & 0o6000
        != 0
    {
        return Err(PreparationError::InvalidInput(
            "privileged executable mode is not supported",
        ));
    }
    let bytes = read(file, EXECUTABLE_BYTES)?;
    #[cfg(target_os = "linux")]
    let native = bytes.starts_with(b"\x7fELF");
    #[cfg(target_os = "macos")]
    let native = [
        b"\xcf\xfa\xed\xfe",
        b"\xfe\xed\xfa\xcf",
        b"\xca\xfe\xba\xbe",
        b"\xbe\xba\xfe\xca",
        b"\xca\xfe\xba\xbf",
        b"\xbf\xba\xfe\xca",
    ]
    .iter()
    .any(|magic| bytes.starts_with(*magic));
    if !native {
        return Err(PreparationError::InvalidInput(
            "expected a native Agda executable, not a launcher script",
        ));
    }
    Ok(bytes)
}

pub(super) fn write_private(path: &Path, bytes: &[u8]) -> Result<(), PreparationError> {
    use std::io::Write;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(io_error("create preparation input"))?;
    file.write_all(bytes)
        .map_err(io_error("write preparation input"))
}

pub(super) fn paths(path: &Path) -> Result<BTreeSet<String>, PreparationError> {
    fn visit(
        directory: &File,
        prefix: &str,
        depth: usize,
        budget: &mut usize,
        files: &mut BTreeSet<String>,
    ) -> Result<(), PreparationError> {
        if depth > 8 {
            return Err(PreparationError::UnexpectedOutput("directory depth limit"));
        }
        let entries = rustix::fs::Dir::read_from(directory)
            .map_err(|error| io_error("enumerate private tree")(error.into()))?;
        for entry in entries {
            let entry = entry.map_err(|error| io_error("read private tree entry")(error.into()))?;
            let name = entry
                .file_name()
                .to_str()
                .map_err(|_| PreparationError::UnexpectedOutput("non-UTF-8 private path"))?;
            if name == "." || name == ".." {
                continue;
            }
            *budget = budget
                .checked_sub(1)
                .ok_or(PreparationError::UnexpectedOutput(
                    "private tree entry limit",
                ))?;
            let file = beneath(directory, name)?;
            let metadata = file
                .metadata()
                .map_err(io_error("inspect private tree entry"))?;
            let path = format!("{prefix}{name}");
            if metadata.is_dir() {
                visit(&file, &format!("{path}/"), depth + 1, budget, files)?;
            } else if metadata.is_file() {
                files.insert(path);
            } else {
                return Err(PreparationError::UnexpectedOutput(
                    "non-regular private tree entry",
                ));
            }
        }
        Ok(())
    }
    let mut files = BTreeSet::new();
    visit(&root(path)?, "", 0, &mut 256, &mut files)?;
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::os::unix::fs::symlink;

    fn fixture(path: &Path) {
        for name in SOURCES.lines() {
            let file = path.join(name);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, b"source").unwrap();
        }
    }

    #[test]
    fn manifest_is_bounded_unique_and_portable() {
        let names: Vec<_> = SOURCES.lines().collect();
        assert_eq!(names.len(), 36);
        let folded: BTreeSet<_> = names.iter().map(|name| name.to_ascii_lowercase()).collect();
        assert_eq!(folded.len(), names.len());
        for name in names {
            let module = name
                .strip_prefix("lib/prim/")
                .unwrap()
                .strip_suffix(".agda")
                .unwrap()
                .replace('/', ".");
            assert!(belle::frontend::contract::ModuleName::parse(&module).is_some());
            assert!(module.starts_with("Agda."));
        }
    }

    #[test]
    fn snapshots_own_sources_and_exclude_existing_interfaces() {
        let original = tempfile::tempdir().unwrap();
        fixture(original.path());
        fs::write(
            original.path().join("lib/prim/Agda/Builtin/Bool.agdai"),
            b"stale",
        )
        .unwrap();
        let sources = Sources::snapshot(original.path()).unwrap();
        let record = sources.record();
        fs::write(
            original.path().join("lib/prim/Agda/Builtin/Bool.agda"),
            b"changed",
        )
        .unwrap();
        assert_ne!(record, Sources::snapshot(original.path()).unwrap().record());
        let private = tempfile::tempdir().unwrap();
        sources.materialize(private.path()).unwrap();
        assert_eq!(paths(private.path()).unwrap().len(), 36);
        sources.verify(private.path()).unwrap();
        fs::write(
            private.path().join("lib/prim/Agda/Builtin/Bool.agda"),
            b"changed",
        )
        .unwrap();
        assert!(matches!(
            sources.verify(private.path()),
            Err(PreparationError::ChangedInput(_))
        ));
    }

    #[test]
    fn source_limits_and_required_files_are_enforced() {
        let original = tempfile::tempdir().unwrap();
        fixture(original.path());
        let first = original.path().join(SOURCES.lines().next().unwrap());
        fs::write(&first, vec![b'x'; SOURCE_BYTES]).unwrap();
        Sources::snapshot(original.path()).unwrap();
        fs::write(&first, vec![b'x'; SOURCE_BYTES + 1]).unwrap();
        assert!(matches!(
            Sources::snapshot(original.path()),
            Err(PreparationError::InvalidInput(_))
        ));
        for (index, name) in SOURCES.lines().enumerate() {
            let bytes = if index < 16 {
                vec![b'x'; SOURCE_BYTES]
            } else {
                Vec::new()
            };
            fs::write(original.path().join(name), bytes).unwrap();
        }
        Sources::snapshot(original.path()).unwrap();
        fs::write(original.path().join(SOURCES.lines().nth(16).unwrap()), b"x").unwrap();
        assert!(matches!(
            Sources::snapshot(original.path()),
            Err(PreparationError::InvalidInput(_))
        ));
        fs::remove_file(first).unwrap();
        assert!(Sources::snapshot(original.path()).is_err());
    }

    #[test]
    fn ancestors_symlinks_fifos_and_traversal_are_refused() {
        let private = tempfile::tempdir().unwrap();
        let directory = root(private.path()).unwrap();
        fs::create_dir(private.path().join("real")).unwrap();
        fs::write(private.path().join("real/file"), b"bytes").unwrap();
        symlink("real", private.path().join("alias")).unwrap();
        symlink("real/file", private.path().join("link")).unwrap();
        assert!(beneath(&directory, "alias/file").is_err());
        assert!(beneath(&directory, "link").is_err());
        assert!(beneath(&directory, "../escape").is_err());
        assert!(
            std::process::Command::new("mkfifo")
                .arg(private.path().join("fifo"))
                .status()
                .unwrap()
                .success()
        );
        assert!(matches!(
            read(beneath(&directory, "fifo").unwrap(), 1),
            Err(PreparationError::InvalidInput(_))
        ));
    }

    proptest! {
        #[test]
        fn bounded_reads_preserve_exact_bytes(bytes in prop::collection::vec(any::<u8>(), 0..2048), limit in 0usize..2048) {
            let file = tempfile::NamedTempFile::new().unwrap();
            fs::write(file.path(), &bytes).unwrap();
            let result = read(File::open(file.path()).unwrap(), limit);
            if bytes.len() <= limit {
                prop_assert_eq!(result.unwrap(), bytes);
            } else {
                prop_assert!(matches!(result, Err(PreparationError::InvalidInput(_))));
            }
        }
    }
}
