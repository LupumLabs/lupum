//! Multi-process `FileStore` contention, `max_checkpoint_bytes` fold-boundary,
//! abandoned staging recovery, and always-declining `Store` tests.

use std::cell::RefCell;
use std::num::NonZeroU32;
use std::rc::Rc;

use rhapsode::durable::{CommitStatus, DurableText, Manifest, OperationId, Store};
use rhapsode::text::{DocumentId, TextLimits};
use rhapsode::{Text, Writer};

const DOCUMENT: DocumentId = DocumentId(0x9001);
const STATION: u32 = 1;
const PEER: u32 = 2;

fn op(n: u32) -> OperationId {
    OperationId::new(NonZeroU32::new(n).unwrap())
}

/// Byte length of the leading checkpoint frame (27-byte header + body + 4-byte CRC-32).
fn checkpoint_frame_len(head: &[u8]) -> usize {
    let body_len = u32::from_be_bytes(head[23..27].try_into().unwrap()) as usize;
    27 + body_len + 4
}

#[derive(Default)]
struct DecliningSlot {
    head: Option<Vec<u8>>,
    commits: usize,
    append_attempts: usize,
}

#[derive(Clone)]
struct DecliningStore(Rc<RefCell<DecliningSlot>>);

impl Store for DecliningStore {
    type Error = core::convert::Infallible;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.0.borrow().head.clone())
    }

    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        let mut slot = self.0.borrow_mut();
        if slot.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        slot.head = Some(next.to_vec());
        slot.commits += 1;
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, _expected: &[u8], _tail: &[u8]) -> Result<bool, Self::Error> {
        self.0.borrow_mut().append_attempts += 1;
        Ok(false)
    }
}

/// Verifies a `Store` that always declines `append` preserves exact receipts,
/// replay idempotence, peer sync, and strictly compacted checkpoint heads.
#[test]
fn always_declining_store_preserves_state_and_compacted_head() {
    let limits = TextLimits::MAX.with_max_retained(128);
    let manifest =
        Manifest::empty(DOCUMENT, [(STATION, 64), (PEER, 64)].into(), limits, 32).unwrap();
    let store = DecliningStore(Rc::new(RefCell::new(DecliningSlot::default())));
    let mut writer = DurableText::create(
        manifest.clone(),
        Writer::assume_exclusive(STATION),
        store.clone(),
    )
    .unwrap();
    let mut peer = Text::new(DOCUMENT, Writer::assume_exclusive(PEER), limits);

    let mut receipts = Vec::new();
    for i in 1..=15u32 {
        let view = writer.view_version();
        let len = writer.len();
        let piece = format!("{:x}", i % 16);
        let receipt = writer.insert(op(i), view, len, &piece).unwrap();
        receipts.push((op(i), view, len..len, piece, receipt));

        if i % 5 == 0 {
            let p_len = peer.len();
            peer.insert(p_len, "*").unwrap();
            let delta = peer.changes_since(&writer.claim()).unwrap();
            assert!(writer.receive(&delta).unwrap());
        }
    }

    let slot = store.0.borrow();
    // 1 create + 15 local edits + 3 peer receives = 19 full commits; every append attempt declined.
    assert_eq!(slot.commits, 19);
    assert!(slot.append_attempts >= 15);
    let head = slot.head.clone().unwrap();
    // Head must be a single compacted checkpoint (no WAL tail).
    assert_eq!(head.len(), checkpoint_frame_len(&head));
    drop(slot);

    // Reopen and verify exact state + idempotent replay of every prior decision without new commits.
    let mut reopened =
        DurableText::open(manifest, Writer::assume_exclusive(STATION), store.clone()).unwrap();
    assert_eq!(reopened.text(), writer.text());
    let commits_before_replay = store.0.borrow().commits;
    for (id, view, range, text, expected_receipt) in receipts {
        let got = reopened.replace(id, view, range, &text).unwrap();
        assert_eq!(got, expected_receipt);
    }
    assert_eq!(store.0.borrow().commits, commits_before_replay);
}

#[cfg(all(unix, feature = "std"))]
mod unix_filestore {
    use super::*;

    use std::fs;
    use std::io::ErrorKind;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;
    use std::time::{Duration, Instant};

    use rhapsode::durable::{DurableError, FileStore};

    struct ChildGuard(Vec<(String, Child)>);

    impl Drop for ChildGuard {
        fn drop(&mut self) {
            for (_, child) in &mut self.0 {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            static SEQ: AtomicUsize = AtomicUsize::new(0);
            let parent = std::env::temp_dir();
            loop {
                let path = parent.join(format!(
                    "rhapsode-durable-boundary-{tag}-{}-{}",
                    std::process::id(),
                    SEQ.fetch_add(1, Ordering::Relaxed)
                ));
                match fs::DirBuilder::new().mode(0o700).create(&path) {
                    Ok(()) => return Self(path),
                    Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("cannot create {}: {e}", path.display()),
                }
            }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn race_manifest() -> Manifest {
        let limits = TextLimits::MAX.with_max_retained(64);
        Manifest::empty(DOCUMENT, [(STATION, 32)].into(), limits, 16).unwrap()
    }

    const MP_ROLE: &str = "RHAPSODE_TEST_MP_ROLE";
    const MP_DIR: &str = "RHAPSODE_TEST_MP_DIR";
    const MP_COORD: &str = "RHAPSODE_TEST_MP_COORD";
    const MP_OP: &str = "RHAPSODE_TEST_MP_OP";
    const MP_TAG: &str = "RHAPSODE_TEST_MP_TAG";

    fn wait_for_file(path: &Path, timeout: Duration) {
        let start = Instant::now();
        while !path.exists() {
            assert!(
                start.elapsed() < timeout,
                "timed out waiting for {}",
                path.display()
            );
            thread::sleep(Duration::from_millis(5));
        }
    }

    /// True multi-process `FileStore` advisory-lock contention across spawned child processes.
    /// Each round races 3 independent OS processes on the same checkpoint directory; exactly
    /// one commits per revision and every loser receives `Stale` without corruption.
    #[test]
    fn multi_process_filestore_advisory_lock_contention() {
        if std::env::var_os(MP_ROLE).as_deref() == Some(std::ffi::OsStr::new("child")) {
            let dir = PathBuf::from(std::env::var_os(MP_DIR).unwrap());
            let coord = PathBuf::from(std::env::var_os(MP_COORD).unwrap());
            let op_num: u32 = std::env::var(MP_OP).unwrap().parse().unwrap();
            let tag = std::env::var(MP_TAG).unwrap();

            let store = FileStore::open(&dir, 1 << 20).unwrap();
            let mut writer =
                DurableText::open(race_manifest(), Writer::assume_exclusive(STATION), store)
                    .unwrap();
            let view = writer.view_version();
            let before_text = writer.text();

            // Signal parent that this child has opened the checkpoint and is poised to race.
            fs::write(coord.join(format!("ready-{tag}")), b"1").unwrap();
            wait_for_file(&coord.join("go"), Duration::from_secs(15));

            let outcome = match writer.insert(op(op_num), view, before_text.chars().count(), &tag) {
                Ok(receipt) => {
                    assert_eq!(receipt.operation(), op(op_num));
                    format!("COMMITTED:{tag}")
                }
                Err(DurableError::Stale) => {
                    // Confirmed local view stays intact until reload.
                    assert_eq!(writer.text(), before_text);
                    writer.reload().unwrap();
                    assert_eq!(writer.view_version().revision, u64::from(op_num));
                    format!("STALE:{tag}:{}", writer.text())
                }
                Err(other) => panic!("unexpected contention outcome for {tag}: {other:?}"),
            };
            fs::write(coord.join(format!("outcome-{tag}")), outcome).unwrap();
            return;
        }

        let dir = TempDir::new("mp-lock");
        let manifest = race_manifest();
        let initial = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        drop(initial);

        let exe = std::env::current_exe().unwrap();
        let mut expected_text = String::new();

        for round in 1..=2u32 {
            let coord = TempDir::new("mp-coord");
            let tags = [
                format!("A{round}"),
                format!("B{round}"),
                format!("C{round}"),
            ];
            let mut children = ChildGuard(Vec::new());
            for tag in &tags {
                let child = Command::new(&exe)
                    .args([
                        "--exact",
                        "unix_filestore::multi_process_filestore_advisory_lock_contention",
                    ])
                    .env(MP_ROLE, "child")
                    .env(MP_DIR, &dir.0)
                    .env(MP_COORD, &coord.0)
                    .env(MP_OP, round.to_string())
                    .env(MP_TAG, tag)
                    .spawn()
                    .unwrap();
                children.0.push((tag.clone(), child));
            }

            // Wait until every child process has opened the checkpoint and is poised to commit.
            for tag in &tags {
                wait_for_file(
                    &coord.0.join(format!("ready-{tag}")),
                    Duration::from_secs(15),
                );
            }
            fs::write(coord.0.join("go"), b"go").unwrap();

            // Wait with a bounded deadline so a lock deadlock fails cleanly and `ChildGuard`
            // kills and reaps any stuck children on timeout or early failure.
            let deadline = Instant::now() + Duration::from_secs(15);
            let mut remaining = std::mem::take(&mut children.0);
            let mut statuses = Vec::with_capacity(tags.len());
            while !remaining.is_empty() {
                let mut still_running = Vec::new();
                for (tag, mut child) in remaining {
                    match child.try_wait().unwrap() {
                        Some(status) => statuses.push((tag, status)),
                        None => still_running.push((tag, child)),
                    }
                }
                remaining = still_running;
                if !remaining.is_empty() {
                    if Instant::now() >= deadline {
                        // Return outstanding children to `ChildGuard` so Drop kills and reaps them.
                        children.0 = remaining;
                        panic!("round {round}: timed out waiting for child processes");
                    }
                    thread::sleep(Duration::from_millis(5));
                }
            }

            for (tag, status) in statuses {
                assert!(
                    status.success(),
                    "round {round} child {tag} failed: {status:?}"
                );
            }

            let mut winners = Vec::new();
            let mut stales = Vec::new();
            for tag in &tags {
                let outcome = fs::read_to_string(coord.0.join(format!("outcome-{tag}"))).unwrap();
                if let Some(winner) = outcome.strip_prefix("COMMITTED:") {
                    winners.push(winner.to_owned());
                } else if let Some(rest) = outcome.strip_prefix("STALE:") {
                    stales.push(rest.to_owned());
                } else {
                    panic!("unexpected outcome file for {tag}: {outcome:?}");
                }
            }

            assert_eq!(winners.len(), 1, "round {round} winners={winners:?}");
            assert_eq!(stales.len(), 2, "round {round} stales={stales:?}");
            expected_text.push_str(&winners[0]);

            // Every stale loser reloaded the exact winning text, and a fresh open matches.
            for entry in &stales {
                let (_, reloaded_text) = entry.split_once(':').unwrap();
                assert_eq!(reloaded_text, expected_text);
            }
            let verify = DurableText::open(
                manifest.clone(),
                Writer::assume_exclusive(STATION),
                FileStore::open(&dir.0, 1 << 20).unwrap(),
            )
            .unwrap();
            assert_eq!(verify.text(), expected_text);
            assert_eq!(verify.view_version().revision, u64::from(round));
        }
    }

    /// Exercises the `max_checkpoint_bytes` fold boundary: WAL appends fit under the cap,
    /// while folding the checkpoint after reopen exceeds the cap (splitting a visible run
    /// with scattered deletions grows the folded snapshot more than the appended WAL records).
    /// Confirms clean refusal, state preservation, and recovery with a higher cap.
    #[test]
    fn wal_appends_fit_cap_while_folded_checkpoint_exceeds_cap_recovers_with_higher_cap() {
        let limits = TextLimits::MAX.with_max_retained(256);
        let manifest = Manifest::empty(DOCUMENT, [(STATION, 128)].into(), limits, 32).unwrap();

        // Measure exact on-disk sizes in a reference directory first so the cap sits
        // strictly between `wal_size` and `folded_size`.
        let measure_dir = TempDir::new("cap-measure");
        let mut ref_writer = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&measure_dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        let v0 = ref_writer.view_version();
        ref_writer
            .insert(op(1), v0, 0, &"abcdefghij".repeat(6))
            .unwrap();
        // Split the single 60-char run with 6 separated 1-char deletions (each WAL record is
        // ~53 B, while folding splits the snapshot run and adds decision rows).
        for i in 0..6u32 {
            let v = ref_writer.view_version();
            let pos = (i as usize) * 5 + 2;
            ref_writer.delete(op(2 + i), v, pos..pos + 1).unwrap();
        }
        let wal_bytes = fs::read(measure_dir.0.join("checkpoint")).unwrap();
        let expected_after_wal = ref_writer.text();
        drop(ref_writer);

        // Reopening drops journal ownership, so the next commit folds everything into one checkpoint.
        let mut ref_fold = DurableText::open(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&measure_dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        let vf = ref_fold.view_version();
        ref_fold.delete(op(8), vf, 0..1).unwrap();
        let folded_size = fs::metadata(measure_dir.0.join("checkpoint"))
            .unwrap()
            .len() as usize;
        assert!(
            folded_size > wal_bytes.len(),
            "expected folded checkpoint ({folded_size}) > WAL head ({})",
            wal_bytes.len()
        );

        // Now run with `tight_cap = wal_bytes.len()`: every WAL append fits under the cap.
        let tight_cap = wal_bytes.len();
        let dir = TempDir::new("cap-tight");
        let mut writer = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, tight_cap).unwrap(),
        )
        .unwrap();
        let v0 = writer.view_version();
        writer
            .insert(op(1), v0, 0, &"abcdefghij".repeat(6))
            .unwrap();
        for i in 0..6u32 {
            let v = writer.view_version();
            let pos = (i as usize) * 5 + 2;
            writer.delete(op(2 + i), v, pos..pos + 1).unwrap();
        }
        assert_eq!(writer.text(), expected_after_wal);
        let on_disk_before_fold = fs::read(dir.0.join("checkpoint")).unwrap();
        assert_eq!(on_disk_before_fold.len(), tight_cap);
        // Confirm WAL records actually appended past the leading checkpoint frame.
        assert!(
            on_disk_before_fold.len() > checkpoint_frame_len(&on_disk_before_fold),
            "expected WAL tail behind leading checkpoint frame"
        );
        drop(writer);

        // Reopen under the same `tight_cap`: loading succeeds, but folding on the next edit
        // exceeds `max_checkpoint_bytes` and refuses cleanly with `OutcomeUnknown(InvalidInput)`.
        let mut reopened_tight = DurableText::open(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, tight_cap).unwrap(),
        )
        .unwrap();
        assert_eq!(reopened_tight.text(), expected_after_wal);
        let v_pre_fail = reopened_tight.view_version();
        let err = reopened_tight.delete(op(8), v_pre_fail, 0..1).unwrap_err();
        match err {
            DurableError::OutcomeUnknown(io_err) => {
                assert_eq!(io_err.kind(), ErrorKind::InvalidInput);
            }
            other => panic!("expected OutcomeUnknown(InvalidInput), got {other:?}"),
        }
        // Confirmed state and on-disk bytes remain intact, and no staging file was left behind.
        assert_eq!(reopened_tight.text(), expected_after_wal);
        assert_eq!(
            fs::read(dir.0.join("checkpoint")).unwrap(),
            on_disk_before_fold
        );
        assert!(!dir.0.join(".checkpoint.tmp").exists());

        // Reopening with a higher cap recovers every decision and folds cleanly.
        let mut recovered = DurableText::open(
            manifest,
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, folded_size + 4096).unwrap(),
        )
        .unwrap();
        assert_eq!(recovered.text(), expected_after_wal);
        assert_eq!(recovered.view_version(), v_pre_fail);
        assert_eq!(
            recovered.receipt(op(8), v_pre_fail, &(0..1), "").unwrap(),
            None
        );
        let r8 = recovered.delete(op(8), v_pre_fail, 0..1).unwrap();
        assert_eq!(r8.operation(), op(8));
        assert_eq!(recovered.text(), &expected_after_wal[1..]);
        let on_disk_after_fold = fs::read(dir.0.join("checkpoint")).unwrap();
        assert_eq!(
            on_disk_after_fold.len(),
            checkpoint_frame_len(&on_disk_after_fold),
            "expected higher-cap recovery commit to fold into one compacted checkpoint"
        );
    }

    /// Verifies that abandoned `.checkpoint.tmp` staging files (truncated or garbage) are
    /// ignored on `open` / `reload` and cleanly replaced on the next durable commit.
    #[test]
    fn abandoned_staging_files_survive_open_and_are_cleaned_on_next_commit() {
        let limits = TextLimits::MAX.with_max_retained(64);
        let manifest = Manifest::empty(DOCUMENT, [(STATION, 32)].into(), limits, 16).unwrap();
        let dir = TempDir::new("abandoned-staging");

        let mut writer = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        let v0 = writer.view_version();
        writer.insert(op(1), v0, 0, "seed").unwrap();
        drop(writer);

        // Plant a truncated/corrupted `.checkpoint.tmp` alongside the valid checkpoint.
        let staged_path = dir.0.join(".checkpoint.tmp");
        fs::write(&staged_path, b"RHAP\x01\x04\x05truncated-staging-garbage").unwrap();

        let mut reopened = DurableText::open(
            manifest.clone(),
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        assert_eq!(reopened.text(), "seed");
        // Opening and reloading alone do not mutate the directory or remove `.checkpoint.tmp`.
        assert!(staged_path.exists());
        reopened.reload().unwrap();
        assert_eq!(reopened.text(), "seed");
        assert!(staged_path.exists());

        // First commit after reopen replaces via staged publish, clearing abandoned `.checkpoint.tmp`.
        let v1 = reopened.view_version();
        reopened.insert(op(2), v1, 4, "!").unwrap();
        assert!(!staged_path.exists());
        assert_eq!(reopened.text(), "seed!");

        let mut entries: Vec<_> = fs::read_dir(&dir.0)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        entries.sort();
        assert_eq!(entries, [".lock", "checkpoint"]);

        let verify = DurableText::open(
            manifest,
            Writer::assume_exclusive(STATION),
            FileStore::open(&dir.0, 1 << 20).unwrap(),
        )
        .unwrap();
        assert_eq!(verify.text(), "seed!");
    }
}
