//! Stable filesystem boundary for generated Producer artifacts.

use crate::publication::StagedProducerDirectory;
use horatio::ArtifactKind;
use std::{
    ffi::OsString,
    fmt,
    fs::File,
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

const ARTIFACTS: [ProducerArtifact; 4] = [
    ProducerArtifact::Types,
    ProducerArtifact::Functions,
    ProducerArtifact::TypesExternal,
    ProducerArtifact::FunctionsExternal,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ProducerArtifact {
    Types,
    Functions,
    TypesExternal,
    FunctionsExternal,
}

impl ProducerArtifact {
    const fn file_name(self) -> &'static str {
        match self {
            Self::Types => "Types.lean",
            Self::Functions => "Funs.lean",
            Self::TypesExternal => "TypesExternal_Template.lean",
            Self::FunctionsExternal => "FunsExternal_Template.lean",
        }
    }

    const fn kind(self) -> ArtifactKind {
        match self {
            Self::Types => ArtifactKind::LeanTypes,
            Self::Functions => ArtifactKind::LeanFunctions,
            Self::TypesExternal => ArtifactKind::LeanTypesExternal,
            Self::FunctionsExternal => ArtifactKind::LeanFunctionsExternal,
        }
    }

    #[cfg(any(target_vendor = "apple", target_os = "android", target_os = "linux"))]
    fn from_file_name(name: &std::ffi::CStr) -> Option<Self> {
        ARTIFACTS
            .into_iter()
            .find(|artifact| name.to_bytes() == artifact.file_name().as_bytes())
    }

    const fn index(self) -> usize {
        match self {
            Self::Types => 0,
            Self::Functions => 1,
            Self::TypesExternal => 2,
            Self::FunctionsExternal => 3,
        }
    }
}

impl fmt::Display for ProducerArtifact {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.file_name())
    }
}

/// Exact admitted file identities, held open until the private snapshot is complete.
#[derive(Debug)]
pub(crate) struct ValidatedProducerOutput {
    files: [File; ARTIFACTS.len()],
}

impl ValidatedProducerOutput {
    pub(crate) fn open(directory: &Path) -> Result<Self, ManifestError> {
        open_producer_output(directory)
    }

    pub(crate) fn publish(self, destination: &Path) -> Result<(), ManifestError> {
        let staging = StagedProducerDirectory::create(destination).map_err(|message| {
            ManifestError::Publication {
                destination: destination.to_owned(),
                message,
            }
        })?;

        for (artifact, source) in ARTIFACTS.into_iter().zip(self.files) {
            let mut target = staging
                .create_file(artifact.file_name())
                .map_err(|message| ManifestError::Publication {
                    destination: destination.to_owned(),
                    message,
                })?;
            let limit = artifact.kind().byte_limit() as u64;
            let mut bounded = source.take(limit + 1);
            let copied = io::copy(&mut bounded, &mut target)
                .map_err(|source| ManifestError::CopyArtifact { artifact, source })?;
            if copied > limit {
                return Err(ManifestError::ArtifactTooLarge {
                    artifact,
                    size: copied,
                    limit,
                });
            }
            target
                .flush()
                .map_err(|source| ManifestError::CopyArtifact { artifact, source })?;
        }

        staging
            .ready()
            .publish(destination)
            .map_err(|message| ManifestError::Publication {
                destination: destination.to_owned(),
                message,
            })
    }
}

#[cfg(any(target_vendor = "apple", target_os = "android", target_os = "linux"))]
fn open_producer_output(directory: &Path) -> Result<ValidatedProducerOutput, ManifestError> {
    use rustix::fs::{Dir, Mode, OFlags, open, openat};

    let directory_fd = open(
        directory,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|error| ManifestError::OpenDirectory {
        directory: directory.to_owned(),
        source: error.into(),
    })?;
    let entries = Dir::read_from(&directory_fd).map_err(|error| ManifestError::ReadDirectory {
        directory: directory.to_owned(),
        source: error.into(),
    })?;
    let mut pending = PendingFiles::default();

    for entry in entries {
        let entry = entry.map_err(|error| ManifestError::ReadEntry {
            directory: directory.to_owned(),
            source: error.into(),
        })?;
        let name = entry.file_name();
        if name.to_bytes() == b"." || name.to_bytes() == b".." {
            continue;
        }
        let artifact = ProducerArtifact::from_file_name(name).ok_or_else(|| {
            use std::os::unix::ffi::OsStringExt;
            ManifestError::UnexpectedArtifact {
                directory: directory.to_owned(),
                name: OsString::from_vec(name.to_bytes().to_vec()),
            }
        })?;
        let file = File::from(
            openat(
                &directory_fd,
                name,
                OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(|error| ManifestError::OpenArtifact {
                directory: directory.to_owned(),
                artifact,
                source: error.into(),
            })?,
        );
        let metadata = file
            .metadata()
            .map_err(|source| ManifestError::InspectArtifact {
                directory: directory.to_owned(),
                artifact,
                source,
            })?;
        if !metadata.is_file() {
            return Err(ManifestError::NotRegularFile {
                directory: directory.to_owned(),
                artifact,
            });
        }
        let size = metadata.len();
        let limit = artifact.kind().byte_limit() as u64;
        if size > limit {
            return Err(ManifestError::ArtifactTooLarge {
                artifact,
                size,
                limit,
            });
        }
        pending.insert(directory, artifact, file)?;
    }

    pending.finish(directory)
}

#[cfg(not(any(target_vendor = "apple", target_os = "android", target_os = "linux")))]
fn open_producer_output(_directory: &Path) -> Result<ValidatedProducerOutput, ManifestError> {
    Err(ManifestError::UnsupportedPlatform)
}

#[derive(Default)]
struct PendingFiles {
    files: [Option<File>; ARTIFACTS.len()],
}

impl PendingFiles {
    fn insert(
        &mut self,
        directory: &Path,
        artifact: ProducerArtifact,
        file: File,
    ) -> Result<(), ManifestError> {
        let slot = &mut self.files[artifact.index()];
        if slot.replace(file).is_some() {
            return Err(ManifestError::DuplicateArtifact {
                directory: directory.to_owned(),
                artifact,
            });
        }
        Ok(())
    }

    fn finish(mut self, directory: &Path) -> Result<ValidatedProducerOutput, ManifestError> {
        for artifact in ARTIFACTS {
            if self.files[artifact.index()].is_none() {
                return Err(ManifestError::MissingArtifact {
                    directory: directory.to_owned(),
                    artifact,
                });
            }
        }
        Ok(ValidatedProducerOutput {
            files: [
                self.files[0].take().expect("Types.lean was checked"),
                self.files[1].take().expect("Funs.lean was checked"),
                self.files[2]
                    .take()
                    .expect("TypesExternal_Template.lean was checked"),
                self.files[3]
                    .take()
                    .expect("FunsExternal_Template.lean was checked"),
            ],
        })
    }
}

#[derive(Debug)]
pub(crate) enum ManifestError {
    #[cfg(not(any(target_vendor = "apple", target_os = "android", target_os = "linux")))]
    UnsupportedPlatform,
    OpenDirectory {
        directory: PathBuf,
        source: io::Error,
    },
    ReadDirectory {
        directory: PathBuf,
        source: io::Error,
    },
    ReadEntry {
        directory: PathBuf,
        source: io::Error,
    },
    OpenArtifact {
        directory: PathBuf,
        artifact: ProducerArtifact,
        source: io::Error,
    },
    InspectArtifact {
        directory: PathBuf,
        artifact: ProducerArtifact,
        source: io::Error,
    },
    UnexpectedArtifact {
        directory: PathBuf,
        name: OsString,
    },
    DuplicateArtifact {
        directory: PathBuf,
        artifact: ProducerArtifact,
    },
    MissingArtifact {
        directory: PathBuf,
        artifact: ProducerArtifact,
    },
    NotRegularFile {
        directory: PathBuf,
        artifact: ProducerArtifact,
    },
    ArtifactTooLarge {
        artifact: ProducerArtifact,
        size: u64,
        limit: u64,
    },
    CopyArtifact {
        artifact: ProducerArtifact,
        source: io::Error,
    },
    Publication {
        destination: PathBuf,
        message: String,
    },
}

impl fmt::Display for ManifestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            #[cfg(not(any(target_vendor = "apple", target_os = "android", target_os = "linux")))]
            Self::UnsupportedPlatform => formatter.write_str(
                "Producer snapshots require no-follow directory-relative opens on this platform",
            ),
            Self::OpenDirectory { directory, source } => {
                write!(formatter, "cannot open {}: {source}", directory.display())
            }
            Self::ReadDirectory { directory, source } => {
                write!(formatter, "cannot read {}: {source}", directory.display())
            }
            Self::ReadEntry { directory, source } => write!(
                formatter,
                "cannot enumerate an entry in {}: {source}",
                directory.display()
            ),
            Self::OpenArtifact {
                directory,
                artifact,
                source,
            } => write!(
                formatter,
                "cannot open Producer artifact {artifact} in {}: {source}",
                directory.display()
            ),
            Self::InspectArtifact {
                directory,
                artifact,
                source,
            } => write!(
                formatter,
                "cannot inspect Producer artifact {artifact} in {}: {source}",
                directory.display()
            ),
            Self::UnexpectedArtifact { directory, name } => write!(
                formatter,
                "unexpected Producer artifact {:?} in {}",
                name,
                directory.display()
            ),
            Self::DuplicateArtifact {
                directory,
                artifact,
            } => write!(
                formatter,
                "duplicate Producer artifact {artifact} in {}",
                directory.display()
            ),
            Self::MissingArtifact {
                directory,
                artifact,
            } => write!(
                formatter,
                "missing Producer artifact {artifact} in {}",
                directory.display()
            ),
            Self::NotRegularFile {
                directory,
                artifact,
            } => write!(
                formatter,
                "Producer artifact {artifact} in {} is not a regular file",
                directory.display()
            ),
            Self::ArtifactTooLarge {
                artifact,
                size,
                limit,
            } => write!(
                formatter,
                "Producer artifact {artifact} is {size} bytes, exceeding the {limit}-byte limit"
            ),
            Self::CopyArtifact { artifact, source } => {
                write!(
                    formatter,
                    "cannot snapshot Producer artifact {artifact}: {source}"
                )
            }
            Self::Publication {
                destination,
                message,
            } => write!(
                formatter,
                "cannot publish Producer snapshot {}: {message}",
                destination.display()
            ),
        }
    }
}

#[cfg(all(
    test,
    any(target_vendor = "apple", target_os = "android", target_os = "linux")
))]
mod tests {
    use super::{ARTIFACTS, ManifestError, ProducerArtifact, ValidatedProducerOutput};
    use std::{
        fs,
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
    };

    static TEST_ID: AtomicU64 = AtomicU64::new(0);

    struct TestDirectory(PathBuf);

    impl TestDirectory {
        fn create() -> Self {
            loop {
                let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir().join(format!(
                    "horatio-producer-manifest-{}-{id}",
                    std::process::id()
                ));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("cannot create test directory: {error}"),
                }
            }
        }

        fn path(&self) -> &Path {
            &self.0
        }

        fn write_manifest(&self) {
            for artifact in ARTIFACTS {
                fs::write(self.path().join(artifact.file_name()), artifact.file_name()).unwrap();
            }
        }
    }

    impl Drop for TestDirectory {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn exact_manifest_is_published_as_snapshot() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        let destination = directory.path().with_extension("snapshot");

        ValidatedProducerOutput::open(directory.path())
            .unwrap()
            .publish(&destination)
            .unwrap();

        for artifact in ARTIFACTS {
            assert_eq!(
                fs::read_to_string(destination.join(artifact.file_name())).unwrap(),
                artifact.file_name()
            );
        }
        assert_eq!(fs::read_dir(&destination).unwrap().count(), ARTIFACTS.len());
        fs::remove_dir_all(destination).unwrap();
    }

    #[test]
    fn missing_artifact_is_refused() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        fs::remove_file(directory.path().join("Funs.lean")).unwrap();

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(
            error,
            ManifestError::MissingArtifact {
                artifact: ProducerArtifact::Functions,
                ..
            }
        ));
    }

    #[test]
    fn extra_artifact_is_refused() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        fs::write(directory.path().join("Unbound.lean"), "unbound").unwrap();

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(error, ManifestError::UnexpectedArtifact { .. }));
    }

    #[test]
    fn non_file_artifact_is_refused() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        let types = directory.path().join("Types.lean");
        fs::remove_file(&types).unwrap();
        fs::create_dir(&types).unwrap();

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(error, ManifestError::NotRegularFile { .. }));
    }

    #[test]
    fn fifo_artifact_is_refused_without_waiting_for_a_writer() {
        use std::process::Command;

        let directory = TestDirectory::create();
        directory.write_manifest();
        let functions = directory.path().join("Funs.lean");
        fs::remove_file(&functions).unwrap();
        let status = Command::new("mkfifo").arg(&functions).status().unwrap();
        assert!(status.success());

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(error, ManifestError::NotRegularFile { .. }));
    }

    #[test]
    fn symlinked_artifact_is_refused() {
        use std::os::unix::fs::symlink;

        let directory = TestDirectory::create();
        directory.write_manifest();
        let types = directory.path().join("Types.lean");
        fs::remove_file(&types).unwrap();
        symlink(directory.path().join("Funs.lean"), &types).unwrap();

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(error, ManifestError::OpenArtifact { .. }));
    }

    #[test]
    fn symlinked_directory_is_refused() {
        use std::os::unix::fs::symlink;

        let directory = TestDirectory::create();
        directory.write_manifest();
        let link = directory.path().with_extension("link");
        symlink(directory.path(), &link).unwrap();

        let error = ValidatedProducerOutput::open(&link).unwrap_err();

        assert!(matches!(error, ManifestError::OpenDirectory { .. }));
        fs::remove_file(link).unwrap();
    }

    #[test]
    fn oversized_artifact_is_refused() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        let functions = directory.path().join("Funs.lean");
        fs::File::options()
            .write(true)
            .open(&functions)
            .unwrap()
            .set_len(ProducerArtifact::Functions.kind().byte_limit() as u64 + 1)
            .unwrap();

        let error = ValidatedProducerOutput::open(directory.path()).unwrap_err();

        assert!(matches!(
            error,
            ManifestError::ArtifactTooLarge {
                artifact: ProducerArtifact::Functions,
                ..
            }
        ));
    }

    #[test]
    fn growth_after_admission_is_bounded_and_not_published() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        let admitted = ValidatedProducerOutput::open(directory.path()).unwrap();
        let functions = directory.path().join("Funs.lean");
        fs::File::options()
            .write(true)
            .open(functions)
            .unwrap()
            .set_len(ProducerArtifact::Functions.kind().byte_limit() as u64 + 1)
            .unwrap();
        let destination = directory.path().with_extension("snapshot");

        let error = admitted.publish(&destination).unwrap_err();

        assert!(matches!(
            error,
            ManifestError::ArtifactTooLarge {
                artifact: ProducerArtifact::Functions,
                ..
            }
        ));
        assert!(!destination.exists());
    }

    #[test]
    fn path_replacement_cannot_change_admitted_bytes() {
        let directory = TestDirectory::create();
        directory.write_manifest();
        let admitted = ValidatedProducerOutput::open(directory.path()).unwrap();
        let moved = directory.path().with_extension("admitted");
        let destination = directory.path().with_extension("snapshot");
        fs::rename(directory.path(), &moved).unwrap();
        fs::create_dir(directory.path()).unwrap();
        for artifact in ARTIFACTS {
            fs::write(directory.path().join(artifact.file_name()), "replacement").unwrap();
        }

        admitted.publish(&destination).unwrap();

        for artifact in ARTIFACTS {
            assert_eq!(
                fs::read_to_string(destination.join(artifact.file_name())).unwrap(),
                artifact.file_name()
            );
        }
        fs::remove_dir_all(moved).unwrap();
        fs::remove_dir_all(destination).unwrap();
    }
}
