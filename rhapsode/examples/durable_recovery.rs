//! End-to-end `DurableText` + `FileStore` recovery walkthrough demonstrating:
//! - `ViewVersion` and `OperationId` idempotent replay,
//! - `DurableError::Stale` contention across handles -> `reload()` -> `receipt()`,
//! - `DurableError::OutcomeUnknown` (both post-commit ack loss and pre-commit I/O
//!   failure) -> `reload()` -> `receipt()` without duplicating edits, and
//! - peer sync between `DurableText` and an in-memory `Text` peer.
//!
//! Host responsibilities: `rhapsode` assumes the host authenticates peers,
//! assigns exclusive station IDs per generation, and provisions a private
//! checkpoint directory on crash-consistent local storage. All handles in this
//! walkthrough run in-process against trusted peers for illustration.

#[cfg(all(feature = "std", unix))]
mod demo {
    use std::collections::BTreeMap;
    use std::error::Error;
    use std::fs::{self, DirBuilder, File};
    use std::io;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use rhapsode::durable::{CommitStatus, DurableError, FileStore, Manifest, OperationId, Store};
    use rhapsode::text::{DocumentId, TextLimits};
    use rhapsode::{DurableText, Text, Writer};

    const DOC_ID: DocumentId = DocumentId(42);
    const MAX_CHECKPOINT_BYTES: usize = 4 * 1024 * 1024;
    static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

    /// Private `0o700` scratch directory cleaned up on drop.
    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new() -> io::Result<Self> {
            let base = std::env::temp_dir();
            let pid = process::id();
            for _ in 0..64 {
                let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                let path = base.join(format!("rhapsode-durable-example-{pid}-{seq}"));
                match DirBuilder::new().mode(0o700).create(&path) {
                    Ok(()) => {
                        let guard = Self { path };
                        // `FileStore` requires a durable directory entry; sync the
                        // parent directory before opening the store.
                        File::open(&base)?.sync_all()?;
                        return Ok(guard);
                    }
                    Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(err) => return Err(err),
                }
            }
            Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "could not allocate unique scratch directory",
            ))
        }

        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    #[derive(Clone, Copy)]
    enum Fault {
        None,
        /// Fail before touching disk: the edit never becomes durable.
        FailBeforeWrite,
        /// Persist to `FileStore` first, then report an I/O error (lost ack).
        FailAfterWrite,
    }

    /// Thin `Store` wrapper around `FileStore` for demonstrating `OutcomeUnknown`
    /// recovery in both pre-commit and post-commit failure cases.
    struct FaultyStore {
        inner: FileStore,
        next_fault: Fault,
    }

    impl FaultyStore {
        fn open(dir: &Path) -> io::Result<Self> {
            Ok(Self {
                inner: FileStore::open(dir, MAX_CHECKPOINT_BYTES)?,
                next_fault: Fault::None,
            })
        }

        fn arm(&mut self, fault: Fault) {
            self.next_fault = fault;
        }
    }

    impl Store for FaultyStore {
        type Error = io::Error;

        fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
            self.inner.load()
        }

        fn commit(
            &mut self,
            expected: Option<&[u8]>,
            next: &[u8],
        ) -> Result<CommitStatus, Self::Error> {
            match std::mem::replace(&mut self.next_fault, Fault::None) {
                Fault::None => self.inner.commit(expected, next),
                Fault::FailBeforeWrite => Err(io::Error::other("simulated pre-commit I/O error")),
                Fault::FailAfterWrite => {
                    let status = self.inner.commit(expected, next)?;
                    if status != CommitStatus::Committed {
                        return Ok(status);
                    }
                    Err(io::Error::other("simulated post-commit ack loss"))
                }
            }
        }

        fn append(&mut self, expected: &[u8], tail: &[u8]) -> Result<bool, Self::Error> {
            match std::mem::replace(&mut self.next_fault, Fault::None) {
                Fault::None => self.inner.append(expected, tail),
                Fault::FailBeforeWrite => Err(io::Error::other("simulated pre-append I/O error")),
                Fault::FailAfterWrite => {
                    let appended = self.inner.append(expected, tail)?;
                    if !appended {
                        return Ok(false);
                    }
                    Err(io::Error::other("simulated post-append ack loss"))
                }
            }
        }
    }

    pub(super) fn run() -> Result<(), Box<dyn Error>> {
        let dir = TempDir::new()?;
        // Scope all `DurableText` handles inside a block so every `FileStore`
        // closes its file descriptors before `dir` drops.
        let final_text = run_in_dir(dir.path())?;
        println!("durable_recovery verified: final_text={final_text:?}");
        Ok(())
    }

    fn run_in_dir(dir: &Path) -> Result<String, Box<dyn Error>> {
        let quotas = BTreeMap::from([(1_u32, 1_000_u32), (2_u32, 1_000_u32)]);
        let manifest = Manifest::empty(DOC_ID, quotas, TextLimits::default(), 64)?;

        // 1. Create a durable writer, commit op 1, and verify idempotent replay.
        let mut writer = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(1),
            FileStore::open(dir, MAX_CHECKPOINT_BYTES)?,
        )?;
        let op1 = writer.next_operation().expect("journal has room");
        let view0 = writer.view_version();
        let receipt1 = writer.insert(op1, view0, 0, "hello ")?;
        assert_eq!(receipt1.debit(), 6);
        assert_eq!(writer.text(), "hello ");

        // Replaying the exact same `(op1, view0, 0..0, "hello ")` returns the
        // identical receipt without duplicating text or advancing revision.
        let view_after_op1 = writer.view_version();
        let replay1 = writer.insert(op1, view0, 0, "hello ")?;
        assert_eq!(replay1, receipt1);
        assert_eq!(writer.view_version(), view_after_op1);
        assert_eq!(writer.text(), "hello ");

        // 2. Stale contention: two handles share the same station's authoritative
        //    slot (simulating a stale cached handle racing a newer handle for
        //    station 1). The first commits op 2; the stale handle gets `Stale`
        //    and recovers via `reload()`.
        let mut competing = DurableText::open(
            manifest.clone(),
            Writer::assume_exclusive(1),
            FileStore::open(dir, MAX_CHECKPOINT_BYTES)?,
        )?;
        let op2 = writer.next_operation().expect("journal has room");
        let view1 = writer.view_version();
        let receipt2 = writer.insert(op2, view1, 6, "world")?;
        assert_eq!(writer.text(), "hello world");

        let stale_err = competing
            .insert(op2, view1, 6, "world")
            .expect_err("stale handle must fail compare-and-commit");
        assert!(matches!(stale_err, DurableError::Stale));

        competing.reload()?;
        assert_eq!(competing.text(), "hello world");
        assert_eq!(
            competing.receipt(op2, view1, &(6..6), "world")?,
            Some(receipt2)
        );
        drop(competing);
        drop(writer);

        // 3. `OutcomeUnknown` recovery (post-commit ack loss): the write actually
        //    landed on disk, so `reload()` + `receipt()` proves we must NOT re-apply it.
        let mut faulty_store = FaultyStore::open(dir)?;
        faulty_store.arm(Fault::FailAfterWrite);
        let mut recovered =
            DurableText::open(manifest.clone(), Writer::assume_exclusive(1), faulty_store)?;
        let op3 = recovered.next_operation().expect("journal has room");
        let view2 = recovered.view_version();
        let err_after = recovered
            .insert(op3, view2, 11, "!")
            .expect_err("lost ack must report OutcomeUnknown");
        assert!(matches!(err_after, DurableError::OutcomeUnknown(_)));

        // While inactive after an unknown outcome, further edits are refused.
        assert!(matches!(
            recovered.insert(op3, view2, 11, "!"),
            Err(DurableError::Inactive)
        ));

        recovered.reload()?;
        let landed = recovered
            .receipt(op3, view2, &(11..11), "!")?
            .expect("post-commit fault landed on disk; receipt prevents duplicate insert");
        assert_eq!(landed.operation(), op3);
        assert_eq!(landed.debit(), 1);
        assert_eq!(recovered.text(), "hello world!");

        // 4. `OutcomeUnknown` recovery (pre-commit failure): nothing landed on disk,
        //    so `reload()` + `receipt()` returns `None` and retrying is safe.
        let mut store = recovered.into_store();
        store.arm(Fault::FailBeforeWrite);
        let mut recovered =
            DurableText::open(manifest.clone(), Writer::assume_exclusive(1), store)?;
        let op4: OperationId = recovered.next_operation().expect("journal has room");
        let view3 = recovered.view_version();
        let err_before = recovered
            .insert(op4, view3, 12, "?")
            .expect_err("pre-commit error must report OutcomeUnknown");
        assert!(matches!(err_before, DurableError::OutcomeUnknown(_)));

        recovered.reload()?;
        assert_eq!(recovered.receipt(op4, view3, &(12..12), "?")?, None);
        // Undecided: always re-select offsets against the reloaded view (if
        // another handle had committed in the meantime, old offsets would be stale).
        let view_reloaded = recovered.view_version();
        assert_eq!(view_reloaded, view3);
        let end_offset = recovered.len();
        let receipt4 = recovered.insert(op4, view_reloaded, end_offset, "?")?;
        assert_eq!(receipt4.debit(), 1);
        assert_eq!(recovered.text(), "hello world!?");

        // 5. Peer sync between `DurableText` (station 1) and an in-memory `Text` (station 2).
        let mut peer = Text::new(DOC_ID, Writer::assume_exclusive(2), manifest.limits());
        let peer_edit = peer.insert(0, "prefix: ")?;
        assert!(recovered.receive(&peer_edit)?);
        let answer_for_peer = recovered.changes_since(&peer.claim())?;
        assert!(peer.receive(&answer_for_peer)?);

        assert_eq!(recovered.text(), "prefix: hello world!?");
        assert_eq!(peer.text(), recovered.text());
        assert!(recovered.changes_since(&peer.claim())?.is_empty());
        assert!(peer.changes_since(&recovered.claim())?.is_empty());

        Ok(recovered.text())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    #[cfg(all(feature = "std", unix))]
    {
        demo::run()?;
    }
    #[cfg(not(all(feature = "std", unix)))]
    {
        println!("durable_recovery requires feature `std` on a Unix platform.");
    }
    Ok(())
}
