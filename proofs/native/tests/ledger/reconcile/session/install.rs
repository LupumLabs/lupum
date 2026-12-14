//! Checked installation from immutable before/after snapshots.

use super::journal::{GitLock, Journal, mode, stage, unshared_file};
use super::{
    Path, PathBuf, Replay, Result, SavedBundle, Session, Value, directory, fs, regular_text,
    sync_directory,
};

const FILES: [(&str, &str, &str); 2] = [
    ("claims.json", super::LEDGER, "worktree-claims.json"),
    ("history.pin", super::CHECKPOINT, "worktree-history.pin"),
];

#[derive(Debug, PartialEq, Eq)]
struct Original {
    text: String,
    mode: u32,
}

impl Original {
    fn read(path: &Path) -> Result<Option<Self>> {
        match fs::symlink_metadata(path) {
            Ok(_) => Ok(Some(Self {
                text: regular_text(path)?,
                mode: mode(path)?,
            })),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Originals([Original; 2]);

pub(super) fn ledger_directory(root: &Path) -> Result<PathBuf> {
    let ledger = root.join(Path::new(super::LEDGER).parent().expect("ledger directory"));
    directory(&ledger)?;
    Ok(ledger)
}

impl Originals {
    pub(super) fn read(root: &Path) -> Result<Self> {
        ledger_directory(root)?;
        let read = |(_, path, _): (&str, &str, &str)| -> Result<Original> {
            let path = root.join(path);
            Ok(Original {
                text: regular_text(&path)?,
                mode: mode(&path)?,
            })
        };
        Ok(Self([read(FILES[0])?, read(FILES[1])?]))
    }

    pub(super) fn from_bundle(bundle: &SavedBundle) -> Result<Self> {
        let modes = bundle.context["permissions"]
            .as_array()
            .filter(|modes| modes.len() == FILES.len())
            .ok_or("invalid saved permissions")?;
        let read = |index: usize| -> Result<Original> {
            let mode = modes[index]
                .as_u64()
                .filter(|mode| *mode <= 0o7777)
                .ok_or("invalid saved permissions")? as u32;
            Ok(Original {
                text: bundle.member(FILES[index].2)?.to_owned(),
                mode,
            })
        };
        Ok(Self([read(0)?, read(1)?]))
    }

    pub(super) fn check_installed(root: &Path, bundle: &SavedBundle) -> Result<Self> {
        let current = Self::read(root)?;
        let recorded = Self::from_bundle(bundle)?;
        for (index, original) in current.0.iter().enumerate() {
            if original.mode != recorded.0[index].mode
                || original.text != bundle.member(FILES[index].0)?
            {
                return Err(format!(
                    "{} is not the installed candidate; adopt it before staging",
                    FILES[index].0
                ));
            }
        }
        Ok(current)
    }

    pub(super) fn git_modes(&self) -> [u32; 2] {
        self.0.each_ref().map(|original| {
            if original.mode & 0o111 == 0 {
                0o100644
            } else {
                0o100755
            }
        })
    }

    pub(super) fn permissions(&self) -> Value {
        serde_json::json!(self.0.each_ref().map(|original| original.mode))
    }

    pub(super) fn members(&self) -> [(&'static str, String); 2] {
        std::array::from_fn(|i| (FILES[i].2, self.0[i].text.clone()))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FileState {
    Original,
    Captured,
    Installed,
}

struct CheckedInstallation<'a> {
    session: &'a Session,
    replay: Replay,
    bundle: SavedBundle,
    originals: Originals,
    directory: PathBuf,
    journal: Journal,
}

impl<'a> CheckedInstallation<'a> {
    fn new(
        session: &'a Session,
        replay: Replay,
        candidate: &Path,
        bundle: SavedBundle,
    ) -> Result<Self> {
        let originals = Originals::from_bundle(&bundle)?;
        let directory = ledger_directory(&replay.worktree)?;
        let journal = Journal::open(&replay, candidate, &directory)?;
        let checked = Self {
            session,
            replay,
            bundle,
            originals,
            directory,
            journal,
        };
        checked.validate()?;
        Ok(checked)
    }

    fn unchanged(&self) -> Result<()> {
        if Replay::read(&self.replay.worktree)? != self.replay
            || self.bundle.context["replay"] != self.replay.context()
        {
            return Err("candidate inputs no longer match the rebase, index, or worktree; prepare a new candidate".to_owned());
        }
        ledger_directory(&self.replay.worktree)?;
        Ok(())
    }

    fn states(&self) -> Result<[FileState; 2]> {
        let state = |i: usize| {
            let previous = Original::read(&self.journal.previous(i))?;
            if previous
                .as_ref()
                .is_some_and(|old| *old != self.originals.0[i])
            {
                return Err(format!(
                    "concurrent save preserved at {}; resolve it before further installation",
                    self.journal.previous(i).display()
                ));
            }
            let Some(current) = Original::read(&self.directory.join(FILES[i].0))? else {
                return if previous.is_some() {
                    Ok(FileState::Captured)
                } else {
                    Err(format!(
                        "{} is missing without a retained capture",
                        FILES[i].0
                    ))
                };
            };
            if current.mode != self.originals.0[i].mode {
                return Err(format!(
                    "{} permissions changed after preparation",
                    FILES[i].0
                ));
            }
            if current.text == self.bundle.member(FILES[i].0)? {
                Ok(FileState::Installed)
            } else if current == self.originals.0[i] && previous.is_none() {
                Ok(FileState::Original)
            } else {
                Err(format!(
                    "{} differs from both recorded original and candidate; preserving caller changes",
                    FILES[i].0
                ))
            }
        };
        Ok([state(0)?, state(1)?])
    }

    fn validate(&self) -> Result<()> {
        self.unchanged()?;
        self.bundle.check_recipe(self.session, &self.replay)?;
        self.states()?;
        self.unchanged()
    }

    fn scratch(&self, index: usize) -> PathBuf {
        self.journal.next(index)
    }

    fn check_scratch(&self, index: usize) -> Result<()> {
        let scratch = self.scratch(index);
        unshared_file(&scratch)?;
        if regular_text(&scratch)? != self.bundle.member(FILES[index].0)?
            || mode(&scratch)? != self.originals.0[index].mode
        {
            return Err(format!(
                "{} installation scratch changed; preserving it",
                FILES[index].0
            ));
        }
        Ok(())
    }

    fn clear_published_scratch(&self, index: usize) -> Result<()> {
        let scratch = self.scratch(index);
        let saved = Original::read(&scratch)?;
        let expected = self.bundle.member(FILES[index].0)?;
        if saved.as_ref().is_none_or(|saved| {
            saved.text != expected || saved.mode != self.originals.0[index].mode
        }) {
            return Err(format!(
                "{} published scratch changed; preserving it",
                FILES[index].0
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            let next = fs::symlink_metadata(&scratch).map_err(|e| e.to_string())?;
            let live = fs::symlink_metadata(self.directory.join(FILES[index].0))
                .map_err(|e| e.to_string())?;
            if !next.is_file()
                || !live.is_file()
                || (next.dev(), next.ino()) != (live.dev(), live.ino())
            {
                return Err(format!(
                    "{} published scratch is no longer linked to the candidate; preserving it",
                    FILES[index].0
                ));
            }
        }
        fs::remove_file(scratch).map_err(|e| e.to_string())
    }

    fn apply(&self, lock: &GitLock, mut observe: impl FnMut(Point) -> Result<()>) -> Result<()> {
        lock.check()?;
        self.validate()?;
        observe(Point::Locked)?;
        let states = self.states()?;
        for (i, state) in states.into_iter().enumerate() {
            if state != FileState::Installed {
                stage(
                    &self.scratch(i),
                    self.bundle.member(FILES[i].0)?,
                    self.originals.0[i].mode,
                )?;
            }
        }
        sync_directory(&self.journal.directory)?;
        observe(Point::Staged)?;
        for (i, state) in self.states()?.into_iter().enumerate() {
            if state != FileState::Installed {
                self.check_scratch(i)?;
            }
        }
        let points = [
            (
                Point::BeforeLedgerCapture,
                Point::LedgerCaptured,
                Point::BeforeLedgerPublish,
                Point::LedgerPublished,
                Point::Ledger,
            ),
            (
                Point::BeforeCheckpointCapture,
                Point::CheckpointCaptured,
                Point::BeforeCheckpointPublish,
                Point::CheckpointPublished,
                Point::Checkpoint,
            ),
        ];
        for (i, (before_capture, captured, before_publish, published, installed)) in
            points.into_iter().enumerate()
        {
            lock.check()?;
            self.unchanged()?;
            let state = self.states()?[i];
            if state != FileState::Installed {
                self.check_scratch(i)?;
                let destination = self.directory.join(FILES[i].0);
                let previous = self.journal.previous(i);
                if state == FileState::Original {
                    observe(before_capture)?;
                    fs::rename(&destination, &previous)
                        .map_err(|e| format!("capture {}: {e}", FILES[i].0))?;
                    sync_directory(&self.directory)?;
                    sync_directory(&self.journal.directory)?;
                    observe(captured)?;
                }
                if Original::read(&previous)?.as_ref() != Some(&self.originals.0[i]) {
                    // Exclusive restoration cannot overwrite a newer editor save.
                    if fs::hard_link(&previous, &destination).is_ok() {
                        sync_directory(&self.directory)?;
                    }
                    return Err(format!(
                        "concurrent save preserved at {}; installation refused",
                        previous.display()
                    ));
                }
                fs::File::open(&previous)
                    .and_then(|file| file.sync_all())
                    .map_err(|e| e.to_string())?;
                observe(before_publish)?;
                fs::hard_link(self.scratch(i), &destination).map_err(|e| {
                    format!(
                        "publish {} without replacement: {e}; captured original remains at {}",
                        FILES[i].0,
                        previous.display()
                    )
                })?;
                sync_directory(&self.directory)?;
                observe(published)?;
                self.clear_published_scratch(i)?;
                sync_directory(&self.journal.directory)?;
            }
            observe(installed)?;
        }
        self.validate()?;
        if self.states()? != [FileState::Installed; 2] {
            return Err(
                "candidate installation did not finish; repeat adoption to recover".to_owned(),
            );
        }
        lock.check()?;
        for i in 0..FILES.len() {
            let scratch = self.scratch(i);
            if scratch.try_exists().map_err(|e| e.to_string())? {
                self.clear_published_scratch(i)?;
            }
        }
        sync_directory(&self.journal.directory)?;
        sync_directory(&self.directory)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::ledger::reconcile) enum Point {
    Locked,
    Staged,
    BeforeLedgerCapture,
    LedgerCaptured,
    BeforeLedgerPublish,
    LedgerPublished,
    Ledger,
    BeforeCheckpointCapture,
    CheckpointCaptured,
    BeforeCheckpointPublish,
    CheckpointPublished,
    Checkpoint,
}

pub(in crate::ledger::reconcile) fn adopt_with(
    root: &Path,
    candidate: &Path,
    observe: impl FnMut(Point) -> Result<()>,
) -> Result<()> {
    if !cfg!(unix) {
        return Err("candidate installation currently requires Unix".to_owned());
    }
    if !candidate.is_absolute() || candidate.file_name().is_none() {
        return Err("candidate must be an absolute bundle directory".to_owned());
    }
    directory(candidate)?;
    let parent = candidate
        .parent()
        .ok_or("candidate has no session directory")?;
    directory(parent)?;
    let replay = Replay::read(root)?;
    let session = Session::open(root, parent, &replay.identity())?;
    let candidate = fs::canonicalize(candidate).map_err(|e| e.to_string())?;
    let bundle = Session::read_bundle(&candidate)?;
    let lock = GitLock::acquire(&replay, &candidate)?;
    let checked = CheckedInstallation::new(&session, replay, &candidate, bundle)?;
    checked.apply(&lock, observe)?;
    lock.release()
}

pub(in crate::ledger::reconcile) fn adopt(root: &Path, candidate: &Path) -> Result<()> {
    adopt_with(root, candidate, |_| Ok(()))
}
