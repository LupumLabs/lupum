//! Ledger: the spoor of one agent session, shared by every wrapper in it.
//!
//! An agent session usually runs several MCP servers, each behind its own wrapper process.
//! Content one wrapper reveals (an inbox) constrains calls through another (a web poster) only
//! if the wrappers share their rises. The ledger is an append-only file of rises:
//!
//! ```text
//! {"prev":"sha256:<digest of the previous line>","spoor":{"confidentiality":..,"integrity":..,"sources":[names]}}
//! ```
//!
//! Invariants:
//! - Merging is join, so order, duplication, and concurrency between wrappers cannot lower a
//!   label. Sources travel by name; a wrapper ignores names it does not register, which is
//!   exact because none of its clearances can bar a source it does not know.
//! - Each line commits to its predecessor. A reader keeps its offset and the digest of the
//!   last line it verified; a file that shrinks below that offset, a line that breaks the
//!   chain from it, or a line over [`MAX_LINE_BYTES`] is tampering, and the reader then absorbs
//!   the top label (fail closed) rather than skip. Reading is streamed, a line at a time.
//! - A writer appends while holding an exclusive lock on a sidecar file and first catches up,
//!   so its `prev` is the true tail. Readers take the same lock shared, so a half-written
//!   line is never parsed.
//! - The chain is only as trustworthy as the file. It catches an append that does not extend
//!   what a reader verified, and a file cut below a reader's offset. It does not catch a
//!   rewrite of lines a reader already consumed, nor a whole file replaced by a shorter valid
//!   chain before a new reader opens it: no head is kept anywhere else. Anything that must not
//!   lower a session's label (a wrapped server included) must not be able to write the ledger
//!   directory; isolate it with filesystem permissions or a sandbox.

use std::{
    io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
};

use core::fmt;

use serde::Deserialize;
use wolves::{DataClassification, Integrity, SourceSet, Spoor};

use crate::{
    canon::Digest, daemon::open_regular_nofollow, policy::SourceRegistry, receipt::label_json,
};

/// Longest ledger line accepted, newline excluded.
pub const MAX_LINE_BYTES: usize = 64 * 1024;

/// The label a reader absorbs when the ledger cannot be trusted.
pub const TAMPERED: Spoor = Spoor::new(
    DataClassification::Restricted,
    Integrity::Untrusted,
    SourceSet::ALL,
);

/// Why a ledger operation failed.
#[derive(Debug)]
pub enum LedgerError {
    /// The file, lock, or daemon socket could not be opened, locked, read, or written.
    Io(io::Error),
    /// A ledger daemon returned a malformed, rejected, or regressed response.
    Protocol(&'static str),
}

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "ledger I/O failed: {e}"),
            Self::Protocol(reason) => write!(f, "ledger daemon protocol failed: {reason}"),
        }
    }
}

impl core::error::Error for LedgerError {}

impl From<io::Error> for LedgerError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// What catching up found.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CatchUp {
    /// Join of every new verified rise (or [`TAMPERED`]).
    pub evidence: Option<Spoor>,
    /// The chain or length check failed.
    pub tampered: bool,
}

/// One wrapper's view of a session ledger.
#[derive(Debug)]
pub struct Ledger {
    path: PathBuf,
    lock_path: PathBuf,
    offset: u64,
    head: Digest,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Line {
    prev: Digest,
    spoor: LineSpoor,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LineSpoor {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: Vec<String>,
}

impl Ledger {
    /// Opens (creating if needed) the ledger at `path`; nothing is read yet.
    pub fn open(path: &Path) -> Result<Self, LedgerError> {
        let lock_path = path.with_extension("lock");
        let _ = open_regular_nofollow(path, false, false, true, true)?;
        let _ = open_regular_nofollow(&lock_path, false, false, true, true)?;
        Ok(Self {
            path: path.to_owned(),
            lock_path,
            offset: 0,
            head: Digest::ZERO,
        })
    }

    /// Reads and verifies every line appended since the last call.
    pub fn catch_up(&mut self, registry: &SourceRegistry) -> Result<CatchUp, LedgerError> {
        let lock = open_regular_nofollow(&self.lock_path, true, false, false, false)?;
        lock.lock_shared()?;
        let result = self.read_new(registry);
        lock.unlock()?;
        result
    }

    /// Catches up, then appends `spoor` as the new tail.
    pub fn append(
        &mut self,
        spoor: Spoor,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, LedgerError> {
        let lock = open_regular_nofollow(&self.lock_path, false, false, true, false)?;
        lock.lock()?;
        let result = self.read_new(registry).and_then(|caught| {
            let line = serde_json::json!({
                "prev": self.head.to_string(),
                "spoor": label_json(spoor, registry),
            });
            let mut bytes = serde_json::to_vec(&line).unwrap_or_default();
            bytes.push(b'\n');
            let mut file = open_regular_nofollow(&self.path, false, true, false, false)?;
            // Under the exclusive lock every complete line has been read, so anything past
            // `offset` is the torn tail of a writer that died mid-append: cut it, or the new
            // line would fuse with it.
            if !caught.tampered && file.metadata()?.len() > self.offset {
                file.set_len(self.offset)?;
            }
            file.seek(SeekFrom::End(0))?;
            file.write_all(&bytes)?;
            file.sync_data()?;
            self.head = Digest::of_bytes(&bytes[..bytes.len() - 1]);
            self.offset = file.metadata()?.len();
            Ok(caught)
        });
        lock.unlock()?;
        result
    }

    fn read_new(&mut self, registry: &SourceRegistry) -> Result<CatchUp, LedgerError> {
        let mut file = open_regular_nofollow(&self.path, true, false, false, false)?;
        let len = file.metadata()?.len();
        if len < self.offset {
            return Ok(self.tamper());
        }
        file.seek(SeekFrom::Start(self.offset))?;
        self.read_from(BufReader::new(file.take(len - self.offset)), registry)
    }

    /// Verifies the lines in `reader` (everything after `offset`). The cursor moves only once
    /// all of them are read, so a read that fails part-way loses nothing: the next catch-up
    /// reads the same rises again.
    fn read_from<R: BufRead>(
        &mut self,
        mut reader: R,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, LedgerError> {
        let mut head = self.head;
        let mut offset = self.offset;
        let mut evidence: Option<Spoor> = None;
        let mut raw = Vec::new();
        loop {
            raw.clear();
            let cap = MAX_LINE_BYTES as u64 + 1;
            let read = (&mut reader).take(cap).read_until(b'\n', &mut raw)?;
            if read == 0 {
                break;
            }
            let Some(line) = raw.strip_suffix(b"\n") else {
                if raw.len() > MAX_LINE_BYTES {
                    return Ok(self.tamper());
                }
                // A torn tail: a writer died mid-append. The next append cuts it.
                break;
            };
            let Ok(parsed) = serde_json::from_slice::<Line>(line) else {
                return Ok(self.tamper());
            };
            if parsed.prev != head {
                return Ok(self.tamper());
            }
            let sources = parsed
                .spoor
                .sources
                .iter()
                .filter_map(|name| registry.id(name))
                .fold(SourceSet::EMPTY, SourceSet::with);
            let spoor = Spoor::new(
                parsed.spoor.confidentiality,
                parsed.spoor.integrity,
                sources,
            );
            evidence = Some(evidence.map_or(spoor, |e| e.join(spoor)));
            head = Digest::of_bytes(line);
            offset += read as u64;
        }
        self.head = head;
        self.offset = offset;
        Ok(CatchUp {
            evidence,
            tampered: false,
        })
    }

    fn tamper(&mut self) -> CatchUp {
        CatchUp {
            evidence: Some(TAMPERED),
            tampered: true,
        }
    }
}

/// Private steps opened to [`crate::fuzz_harness`]; built only for fuzzing and tests.
#[cfg(any(test, fuzzing))]
pub(crate) mod fuzz_door {
    use std::{io::BufRead, path::PathBuf};

    use super::{CatchUp, Ledger, LedgerError};
    use crate::{canon::Digest, policy::SourceRegistry};

    /// A view at offset 0 with a zero head and no file behind it: only [`read_from`] may run
    /// on it.
    pub fn detached() -> Ledger {
        Ledger {
            path: PathBuf::new(),
            lock_path: PathBuf::new(),
            offset: 0,
            head: Digest::ZERO,
        }
    }

    /// Verifies `reader` as every byte after the ledger's offset.
    pub fn read_from<R: BufRead>(
        ledger: &mut Ledger,
        reader: R,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, LedgerError> {
        ledger.read_from(reader, registry)
    }

    /// Bytes verified so far, and the digest of the last line verified.
    pub fn cursor(ledger: &Ledger) -> (u64, Digest) {
        (ledger.offset, ledger.head)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU32, Ordering};

    use super::*;
    use crate::policy::{Policy, tests::mail_policy};

    fn registry() -> SourceRegistry {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy()).unwrap()).unwrap();
        policy.sources().clone()
    }

    fn scratch(name: &str) -> PathBuf {
        static COUNTER: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "wolfgang-ledger-{}-{}-{name}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir.join("session.spoor.jsonl")
    }

    #[test]
    fn rises_written_by_one_wrapper_reach_another_by_join() {
        let registry = registry();
        let path = scratch("join");
        let mut mail = Ledger::open(&path).unwrap();
        let mut web = Ledger::open(&path).unwrap();
        let inbox = Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::single(registry.id("mail").unwrap()),
        );
        let page = Spoor::new(
            DataClassification::Public,
            Integrity::Untrusted,
            SourceSet::single(registry.id("web").unwrap()),
        );
        assert_eq!(mail.append(inbox, &registry).unwrap().evidence, None);
        let caught = web.append(page, &registry).unwrap();
        assert_eq!(caught.evidence, Some(inbox));
        let caught = mail.catch_up(&registry).unwrap();
        assert_eq!(caught.evidence, Some(page));
        assert_eq!(mail.catch_up(&registry).unwrap().evidence, None);
    }

    #[test]
    fn truncation_and_broken_chains_read_as_the_top_label() {
        let registry = registry();
        let path = scratch("tamper");
        let mut writer = Ledger::open(&path).unwrap();
        let mut reader = Ledger::open(&path).unwrap();
        let inbox = Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        writer.append(inbox, &registry).unwrap();
        writer.append(inbox, &registry).unwrap();
        assert_eq!(reader.catch_up(&registry).unwrap().evidence, Some(inbox));

        std::fs::write(&path, b"").unwrap();
        let caught = reader.catch_up(&registry).unwrap();
        assert!(caught.tampered);
        assert_eq!(caught.evidence, Some(TAMPERED));

        let path = scratch("forged");
        let mut reader = Ledger::open(&path).unwrap();
        std::fs::write(
            &path,
            br#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000001","spoor":{"confidentiality":"public","integrity":"trusted","sources":[]}}
"#,
        )
        .unwrap();
        assert!(reader.catch_up(&registry).unwrap().tampered);
    }

    #[test]
    fn a_torn_tail_is_cut_rather_than_fused_with_the_next_rise() {
        let registry = registry();
        let path = scratch("torn");
        let mut writer = Ledger::open(&path).unwrap();
        let inbox = Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        writer.append(inbox, &registry).unwrap();
        let mut file = std::fs::OpenOptions::new()
            .append(true)
            .open(&path)
            .unwrap();
        file.write_all(br#"{"prev":"sha256:ab"#).unwrap();
        drop(file);

        let mut survivor = Ledger::open(&path).unwrap();
        let page = Spoor::new(
            DataClassification::Public,
            Integrity::Untrusted,
            SourceSet::EMPTY,
        );
        let caught = survivor.append(page, &registry).unwrap();
        assert!(!caught.tampered);
        assert_eq!(caught.evidence, Some(inbox));

        let mut reader = Ledger::open(&path).unwrap();
        let caught = reader.catch_up(&registry).unwrap();
        assert!(!caught.tampered);
        assert_eq!(caught.evidence, Some(inbox.join(page)));
        assert!(!writer.catch_up(&registry).unwrap().tampered);
    }

    #[test]
    fn a_read_that_fails_part_way_loses_no_rise() {
        struct Failing;
        impl Read for Failing {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("disk went away"))
            }
        }
        let registry = registry();
        let path = scratch("partial");
        let inbox = Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        Ledger::open(&path)
            .unwrap()
            .append(inbox, &registry)
            .unwrap();
        let written = std::fs::read(&path).unwrap();

        let mut reader = Ledger::open(&path).unwrap();
        let interrupted = io::BufReader::new(written.as_slice().chain(Failing));
        assert!(reader.read_from(interrupted, &registry).is_err());
        assert_eq!((reader.offset, reader.head), (0, Digest::ZERO));
        assert_eq!(reader.catch_up(&registry).unwrap().evidence, Some(inbox));
    }

    #[test]
    fn oversized_lines_are_tampering_whether_or_not_they_end() {
        let registry = registry();
        for ending in ["\n", ""] {
            let path = scratch("oversized");
            let line = format!("{}{ending}", "x".repeat(MAX_LINE_BYTES + 1));
            std::fs::write(&path, line).unwrap();
            let mut reader = Ledger::open(&path).unwrap();
            let caught = reader.catch_up(&registry).unwrap();
            assert!(caught.tampered, "ending {ending:?}");
            assert_eq!(caught.evidence, Some(TAMPERED));
        }
    }

    #[test]
    fn unknown_source_names_are_ignored_and_axes_still_merge() {
        let registry = registry();
        let path = scratch("names");
        std::fs::write(
            &path,
            br#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000000","spoor":{"confidentiality":"confidential","integrity":"untrusted","sources":["dns","web"]}}
"#,
        )
        .unwrap();
        let mut reader = Ledger::open(&path).unwrap();
        let evidence = reader.catch_up(&registry).unwrap().evidence.unwrap();
        assert_eq!(evidence.confidentiality(), DataClassification::Confidential);
        assert_eq!(evidence.integrity(), Integrity::Untrusted);
        assert_eq!(
            evidence.sources(),
            SourceSet::single(registry.id("web").unwrap())
        );
    }

    #[cfg(unix)]
    #[test]
    fn ledger_enforces_0600_and_refuses_symlinks() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let path = scratch("perm-symlink");
        let _ledger = Ledger::open(&path).unwrap();
        let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        let lock_mode = std::fs::metadata(path.with_extension("lock"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(lock_mode, 0o600);

        let link = scratch("symlink-target");
        symlink(&path, &link).unwrap();
        assert!(Ledger::open(&link).is_err());

        let lock_link_base = scratch("lock-symlink");
        symlink(&path, lock_link_base.with_extension("lock")).unwrap();
        assert!(Ledger::open(&lock_link_base).is_err());
    }
}
