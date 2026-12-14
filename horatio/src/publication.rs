//! Atomic visibility for validated extraction artifacts.

use std::{
    fs::{self, File, OpenOptions},
    io::{self, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

const PRODUCTION_DIRECTORY: &str = "production";
const PROBE_DIRECTORY: &str = "probe";
const LLBC_FILE: &str = "ideal.llbc";
const MAX_WRITER_ROUTE_CONTEXT: usize = 8 * 1024 * 1024;
const MAX_WRITER_ROUTE_LEAN: usize = 64 * 1024;

const STAGING_ATTEMPTS: u64 = 128;
static STAGING_ID: AtomicU64 = AtomicU64::new(0);

pub(crate) fn publish_writer_route(
    destination: &Path,
    context: &horatio::lifecycle_borrows::writer_route::WriterRouteContext<'_>,
) -> Result<(), String> {
    let mut evidence = serde_json::to_vec_pretty(context)
        .map_err(|error| format!("cannot serialize writer route: {error}"))?;
    evidence.push(b'\n');
    let lean = context.lean_certificate();
    publish_writer_route_bytes(destination, &evidence, lean.as_bytes())
}

fn publish_writer_route_bytes(
    destination: &Path,
    evidence: &[u8],
    lean: &[u8],
) -> Result<(), String> {
    // Publication has its own finite bound; accepting LLBC does not reserve an
    // equally large serialized context or numeric Lean certificate.
    if evidence.len() > MAX_WRITER_ROUTE_CONTEXT || lean.len() > MAX_WRITER_ROUTE_LEAN {
        return Err("writer route output exceeds its byte bound".into());
    }
    let parent = destination_parent(destination, "writer route")?;
    ensure_absent(destination)?;
    for _ in 0..STAGING_ATTEMPTS {
        let path = staging_path(parent, "writer-route");
        match create_private_directory(&path) {
            Ok(()) => {
                let directory = StagingDirectory(Some(path));
                for (name, bytes) in [
                    ("context.json", evidence),
                    ("WriterCallRouteRetained.lean", lean),
                ] {
                    let path = directory.path().join(name);
                    let mut file = create_private_file(&path)
                        .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
                    file.write_all(bytes)
                        .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
                }
                return directory.publish(destination);
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(format!("cannot stage writer route: {error}")),
        }
    }
    Err("cannot reserve writer route staging directory".into())
}

#[derive(Debug)]
pub(crate) struct StagedOutput {
    file: File,
    staging: StagingFile,
}

#[derive(Debug)]
pub(crate) struct ReadyOutput {
    staging: StagingFile,
}

#[derive(Debug)]
pub(crate) struct StagedRewriteBundle {
    directory: StagingDirectory,
}

#[derive(Debug)]
pub(crate) struct ReadyRewriteBundle {
    directory: StagingDirectory,
}

#[derive(Debug)]
pub(crate) struct StagedProducerDirectory {
    directory: StagingDirectory,
}

#[derive(Debug)]
pub(crate) struct ReadyProducerDirectory {
    directory: StagingDirectory,
}

#[derive(Debug)]
struct StagingDirectory(Option<PathBuf>);

#[derive(Debug)]
struct StagingFile(Option<PathBuf>);

impl StagedOutput {
    pub(crate) fn create(destination: &Path) -> Result<Self, String> {
        let parent = destination_parent(destination, "producer output")?;
        ensure_absent(destination)?;

        for _ in 0..STAGING_ATTEMPTS {
            let staging = staging_path(parent, "output");
            match create_private_file(&staging) {
                Ok(file) => {
                    return Ok(Self {
                        file,
                        staging: StagingFile(Some(staging)),
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    return Err(format!(
                        "cannot create producer output staging file in {}: {error}",
                        parent.display()
                    ));
                }
            }
        }

        Err(format!(
            "cannot reserve producer output staging file in {} after {STAGING_ATTEMPTS} attempts",
            parent.display()
        ))
    }

    pub(crate) fn write(mut self, contents: &[u8]) -> Result<ReadyOutput, String> {
        self.file.write_all(contents).map_err(|error| {
            format!(
                "cannot write producer output staging file {}: {error}",
                self.staging.path().display()
            )
        })?;
        drop(self.file);
        Ok(ReadyOutput {
            staging: self.staging,
        })
    }
}

impl ReadyOutput {
    pub(crate) fn publish(self, destination: &Path) -> Result<(), String> {
        self.staging.publish(destination)
    }
}

impl StagedProducerDirectory {
    pub(crate) fn create(destination: &Path) -> Result<Self, String> {
        let parent = destination_parent(destination, "Producer snapshot")?;
        ensure_absent(destination)?;

        for _ in 0..STAGING_ATTEMPTS {
            let staging = staging_path(parent, "producer-snapshot");
            match create_private_directory(&staging) {
                Ok(()) => {
                    return Ok(Self {
                        directory: StagingDirectory(Some(staging)),
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    return Err(format!(
                        "cannot create Producer snapshot staging directory in {}: {error}",
                        parent.display()
                    ));
                }
            }
        }

        Err(format!(
            "cannot reserve Producer snapshot staging directory in {} after {STAGING_ATTEMPTS} attempts",
            parent.display()
        ))
    }

    pub(crate) fn create_file(&self, name: &str) -> Result<File, String> {
        let path = self.directory.path().join(name);
        create_private_file(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))
    }

    pub(crate) fn ready(self) -> ReadyProducerDirectory {
        ReadyProducerDirectory {
            directory: self.directory,
        }
    }
}

impl ReadyProducerDirectory {
    pub(crate) fn publish(self, destination: &Path) -> Result<(), String> {
        self.directory.publish(destination)
    }
}

impl StagingDirectory {
    fn create_branch(&self, name: &str) -> Result<(), String> {
        let path = self.path().join(name);
        create_private_directory(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))
    }

    fn write(&self, branch: &str, contents: &[u8]) -> Result<(), String> {
        let path = self.path().join(branch).join(LLBC_FILE);
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        file.write_all(contents)
            .map_err(|error| format!("cannot write {}: {error}", path.display()))
    }
}

impl StagedRewriteBundle {
    pub(crate) fn create(destination: &Path) -> Result<Self, String> {
        let parent = destination_parent(destination, "rewrite bundle")?;
        ensure_absent(destination)?;

        for _ in 0..STAGING_ATTEMPTS {
            let staging = staging_path(parent, "rewrite");
            match create_private_directory(&staging) {
                Ok(()) => {
                    let directory = StagingDirectory(Some(staging));
                    directory.create_branch(PRODUCTION_DIRECTORY)?;
                    directory.create_branch(PROBE_DIRECTORY)?;
                    return Ok(Self { directory });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    return Err(format!(
                        "cannot create rewrite staging directory in {}: {error}",
                        parent.display()
                    ));
                }
            }
        }

        Err(format!(
            "cannot reserve rewrite staging directory in {} after {STAGING_ATTEMPTS} attempts",
            parent.display()
        ))
    }

    pub(crate) fn write(
        self,
        production: &[u8],
        probe: &[u8],
    ) -> Result<ReadyRewriteBundle, String> {
        self.directory.write(PRODUCTION_DIRECTORY, production)?;
        self.directory.write(PROBE_DIRECTORY, probe)?;
        Ok(ReadyRewriteBundle {
            directory: self.directory,
        })
    }
}

impl ReadyRewriteBundle {
    pub(crate) fn publish(self, destination: &Path) -> Result<(), String> {
        self.directory.publish(destination)
    }
}

impl StagingDirectory {
    fn path(&self) -> &Path {
        self.0.as_deref().expect("staging directory is armed")
    }

    fn publish(mut self, destination: &Path) -> Result<(), String> {
        publish_noreplace(self.path(), destination)?;
        self.0 = None;
        Ok(())
    }
}

impl StagingFile {
    fn path(&self) -> &Path {
        self.0.as_deref().expect("staging file is armed")
    }

    fn publish(mut self, destination: &Path) -> Result<(), String> {
        publish_noreplace(self.path(), destination)?;
        self.0 = None;
        Ok(())
    }
}

impl Drop for StagingDirectory {
    fn drop(&mut self) {
        let Some(path) = &self.0 else {
            return;
        };
        match fs::remove_dir_all(path) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => eprintln!(
                "warning: cannot remove rewrite staging directory {}: {error}",
                path.display()
            ),
        }
    }
}

impl Drop for StagingFile {
    fn drop(&mut self) {
        let Some(path) = &self.0 else {
            return;
        };
        match fs::remove_file(path) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => eprintln!(
                "warning: cannot remove producer output staging file {}: {error}",
                path.display()
            ),
        }
    }
}

fn destination_parent<'a>(destination: &'a Path, kind: &str) -> Result<&'a Path, String> {
    if destination.file_name().is_none() {
        return Err(format!(
            "{kind} needs a final path component: {}",
            destination.display()
        ));
    }
    Ok(destination
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new(".")))
}

fn staging_path(parent: &Path, kind: &str) -> PathBuf {
    let id = STAGING_ID.fetch_add(1, Ordering::Relaxed);
    parent.join(format!(".horatio-{kind}-{}-{id}", std::process::id()))
}

#[cfg(any(
    target_vendor = "apple",
    target_os = "android",
    target_os = "linux",
    target_os = "redox"
))]
fn publish_noreplace(staging: &Path, destination: &Path) -> Result<(), String> {
    use rustix::fs::{CWD, RenameFlags, renameat_with};

    renameat_with(CWD, staging, CWD, destination, RenameFlags::NOREPLACE)
        .map_err(|error| publish_error(destination, error.into()))
}

#[cfg(not(any(
    target_vendor = "apple",
    target_os = "android",
    target_os = "linux",
    target_os = "redox"
)))]
fn publish_noreplace(_staging: &Path, destination: &Path) -> Result<(), String> {
    Err(format!(
        "cannot publish {}: atomic no-replace rename is unsupported on this platform",
        destination.display()
    ))
}

fn publish_error(destination: &Path, error: io::Error) -> String {
    if error.kind() == io::ErrorKind::AlreadyExists {
        format!(
            "publication destination already exists: {}",
            destination.display()
        )
    } else {
        format!("cannot publish {}: {error}", destination.display())
    }
}

fn ensure_absent(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        Ok(_) => Err(format!(
            "publication destination already exists: {}",
            path.display()
        )),
        Err(error) => Err(format!(
            "cannot inspect publication destination {}: {error}",
            path.display()
        )),
    }
}

fn create_private_directory(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(path)
}

fn create_private_file(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options.open(path)
}

#[cfg(test)]
mod tests {
    use super::{
        LLBC_FILE, PROBE_DIRECTORY, PRODUCTION_DIRECTORY, StagedOutput, StagedProducerDirectory,
        StagedRewriteBundle, create_private_directory,
    };
    use std::{
        fs,
        io::{self, Write},
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
    };

    static TEST_ID: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn writer_route_publishes_both_artifacts_without_replacing_existing_evidence() {
        let root = TestDirectory::create();
        let destination = root.path().join("route");
        super::publish_writer_route_bytes(&destination, b"context", b"certificate").unwrap();
        assert_eq!(
            fs::read(destination.join("context.json")).unwrap(),
            b"context"
        );
        assert_eq!(
            fs::read(destination.join("WriterCallRouteRetained.lean")).unwrap(),
            b"certificate"
        );
        assert!(super::publish_writer_route_bytes(&destination, b"changed", b"changed").is_err());
        assert_eq!(
            fs::read(destination.join("context.json")).unwrap(),
            b"context"
        );
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    #[test]
    fn writer_route_sources_reject_changes_and_missing_files() {
        let root = TestDirectory::create();
        for path in horatio::lifecycle_borrows::writer_route::SOURCE_PATHS {
            let path = root.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, b"current source").unwrap();
        }
        let before = crate::writer_route_sources(root.path()).unwrap();
        crate::recheck_writer_route_sources(root.path(), &before).unwrap();
        let first = root
            .path()
            .join(horatio::lifecycle_borrows::writer_route::SOURCE_PATHS[0]);
        fs::write(&first, b"changed source").unwrap();
        assert!(crate::recheck_writer_route_sources(root.path(), &before).is_err());
        fs::remove_file(first).unwrap();
        assert!(crate::writer_route_sources(root.path()).is_err());
    }

    #[test]
    fn writer_route_refuses_oversized_outputs_before_publication() {
        let root = TestDirectory::create();
        let destination = root.path().join("route");
        for (context, lean) in [
            (vec![b' '; super::MAX_WRITER_ROUTE_CONTEXT + 1], Vec::new()),
            (Vec::new(), vec![b' '; super::MAX_WRITER_ROUTE_LEAN + 1]),
        ] {
            assert!(super::publish_writer_route_bytes(&destination, &context, &lean).is_err());
            assert!(!destination.exists());
            assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
        }
    }

    struct TestDirectory(PathBuf);

    impl TestDirectory {
        fn create() -> Self {
            loop {
                let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir().join(format!(
                    "horatio-publication-test-{}-{id}",
                    std::process::id()
                ));
                match create_private_directory(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("cannot create test directory: {error}"),
                }
            }
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TestDirectory {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn bundle_is_invisible_until_both_files_are_ready() {
        let root = TestDirectory::create();
        let destination = root.path().join("bundle");
        let bundle = StagedRewriteBundle::create(&destination)
            .unwrap()
            .write(b"production", b"probe")
            .unwrap();

        assert!(!destination.exists());
        bundle.publish(&destination).unwrap();
        assert_eq!(
            fs::read(destination.join(PRODUCTION_DIRECTORY).join(LLBC_FILE)).unwrap(),
            b"production"
        );
        assert_eq!(
            fs::read(destination.join(PROBE_DIRECTORY).join(LLBC_FILE)).unwrap(),
            b"probe"
        );
    }

    #[test]
    fn failed_staging_is_removed_without_publishing() {
        let root = TestDirectory::create();
        let destination = root.path().join("bundle");
        let staging = {
            let bundle = StagedRewriteBundle::create(&destination).unwrap();
            let staging = bundle.directory.path().to_owned();
            bundle
                .directory
                .write(PRODUCTION_DIRECTORY, b"production")
                .unwrap();
            assert!(staging.exists());
            staging
        };

        assert!(!staging.exists());
        assert!(!destination.exists());
    }

    #[test]
    fn existing_destination_is_preserved() {
        let root = TestDirectory::create();
        let destination = root.path().join("bundle");
        fs::create_dir(&destination).unwrap();
        fs::write(destination.join("sentinel"), "kept").unwrap();

        let error = StagedRewriteBundle::create(&destination).unwrap_err();

        assert!(error.contains("destination already exists"));
        assert_eq!(
            fs::read_to_string(destination.join("sentinel")).unwrap(),
            "kept"
        );
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn destination_created_after_bundle_staging_is_preserved() {
        let root = TestDirectory::create();
        let destination = root.path().join("bundle");
        let bundle = StagedRewriteBundle::create(&destination)
            .unwrap()
            .write(b"production", b"probe")
            .unwrap();
        fs::create_dir(&destination).unwrap();

        let error = bundle.publish(&destination).unwrap_err();

        assert!(error.contains("destination already exists"));
        assert_eq!(fs::read_dir(&destination).unwrap().count(), 0);
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn producer_output_is_invisible_until_complete() {
        let root = TestDirectory::create();
        let destination = root.path().join("producer.llbc");
        let output = StagedOutput::create(&destination)
            .unwrap()
            .write(b"validated llbc")
            .unwrap();

        assert!(!destination.exists());
        output.publish(&destination).unwrap();
        assert_eq!(fs::read(&destination).unwrap(), b"validated llbc");
    }

    #[test]
    fn existing_producer_output_is_preserved() {
        let root = TestDirectory::create();
        let destination = root.path().join("producer.llbc");
        fs::write(&destination, b"existing").unwrap();

        let error = StagedOutput::create(&destination).unwrap_err();

        assert!(error.contains("publication destination already exists"));
        assert_eq!(fs::read(&destination).unwrap(), b"existing");
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn destination_created_after_output_staging_is_preserved() {
        let root = TestDirectory::create();
        let destination = root.path().join("producer.llbc");
        let output = StagedOutput::create(&destination)
            .unwrap()
            .write(b"validated llbc")
            .unwrap();
        fs::write(&destination, b"existing").unwrap();

        let error = output.publish(&destination).unwrap_err();

        assert!(error.contains("destination already exists"));
        assert_eq!(fs::read(&destination).unwrap(), b"existing");
    }

    #[test]
    fn incomplete_artifact_directory_is_removed_without_publication() {
        let root = TestDirectory::create();
        let destination = root.path().join("contact");
        let path = {
            let staged = StagedProducerDirectory::create(&destination).unwrap();
            staged
                .create_file("Artifact.lean")
                .unwrap()
                .write_all(b"partial")
                .unwrap();
            let path = staged.directory.path().to_owned();
            assert!(path.exists());
            assert!(!destination.exists());
            path
        };
        assert!(!path.exists());
        assert!(!destination.exists());
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn prepared_artifact_directory_is_published_together_with_private_permissions() {
        let root = TestDirectory::create();
        let destination = root.path().join("contact");
        let staged = StagedProducerDirectory::create(&destination).unwrap();
        for (name, contents) in [
            ("Artifact.lean", b"lean".as_slice()),
            ("record.json", b"{}".as_slice()),
        ] {
            staged
                .create_file(name)
                .unwrap()
                .write_all(contents)
                .unwrap();
        }
        assert!(!destination.exists());
        staged.ready().publish(&destination).unwrap();
        assert_eq!(
            fs::read(destination.join("Artifact.lean")).unwrap(),
            b"lean"
        );
        assert_eq!(fs::read(destination.join("record.json")).unwrap(), b"{}");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&destination).unwrap().permissions().mode() & 0o777,
                0o700
            );
            for name in ["Artifact.lean", "record.json"] {
                assert_eq!(
                    fs::metadata(destination.join(name))
                        .unwrap()
                        .permissions()
                        .mode()
                        & 0o777,
                    0o600
                );
            }
        }
    }

    #[cfg(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    ))]
    #[test]
    fn artifact_directory_publication_preserves_racing_destination_and_removes_staging() {
        let root = TestDirectory::create();
        let destination = root.path().join("contact");
        let staged = StagedProducerDirectory::create(&destination).unwrap();
        let path = staged.directory.path().to_owned();
        staged
            .create_file("Artifact.lean")
            .unwrap()
            .write_all(b"new")
            .unwrap();
        fs::create_dir(&destination).unwrap();
        fs::write(destination.join("sentinel"), b"kept").unwrap();
        assert!(
            staged
                .ready()
                .publish(&destination)
                .unwrap_err()
                .contains("destination already exists")
        );
        assert_eq!(fs::read(destination.join("sentinel")).unwrap(), b"kept");
        assert_eq!(fs::read_dir(&destination).unwrap().count(), 1);
        assert!(!path.exists());
    }

    #[cfg(not(any(
        target_vendor = "apple",
        target_os = "android",
        target_os = "linux",
        target_os = "redox"
    )))]
    #[test]
    fn unsupported_hosts_refuse_publication() {
        let root = TestDirectory::create();
        let destination = root.path().join("producer.llbc");
        let output = StagedOutput::create(&destination)
            .unwrap()
            .write(b"validated llbc")
            .unwrap();

        let error = output.publish(&destination).unwrap_err();

        assert!(error.contains("unsupported on this platform"));
        assert!(!destination.exists());
    }
}
