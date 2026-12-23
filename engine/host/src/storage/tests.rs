use std::fs;

use super::file_wal::{
    FenceRecoveryPauseHook, append_after_lease_pause_hook, fence_recovery_pause_hook,
};
use super::*;
use loup::{LeaseGeneration, PartitionStorage, RequestId};

#[test]
fn current_thread_read_range_does_not_block_during_fence_epoch_wal_recovery() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("current_thread runtime");

    rt.block_on(async {
        let dir = std::env::temp_dir().join(format!(
            "lupum_fence_nonblocking_read_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).expect("open file wal");
        let partition = PartitionStorage::partition(&wal);
        let epoch1 = PartitionStorage::fence_epoch(&mut wal, Epoch(1)).expect("fence 1");
        PartitionStorage::append(
            &mut wal,
            epoch1,
            None,
            Tick(1),
            DurableLogRecord {
                partition,
                offset: Offset(0),
                epoch: epoch1,
                session: SessionId(1),
                request_id: RequestId(1),
                kind: loup::RecordKind::EpisodeRecord,
                workspace_cas: None,
                payload: b"committed-payload".to_vec(),
            },
        )
        .expect("append record");

        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        *fence_recovery_pause_hook().lock().expect("pause hook lock") =
            Some(FenceRecoveryPauseHook {
                target_dir: dir.clone(),
                entered_tx,
                release_rx,
            });

        let wal_for_fence = wal.clone();
        let fence_task = tokio::spawn(async move {
            AsyncPartitionStorage::fence_epoch(&wal_for_fence, Epoch(2)).await
        });

        // Wait asynchronously for `fence_epoch` on the blocking pool to enter disk recovery
        // under `_dir_lock`.
        let entered = tokio::time::timeout(
            std::time::Duration::from_secs(5),
            tokio::task::spawn_blocking(move || entered_rx.recv()),
        )
        .await
        .expect("fence_epoch must reach WAL recovery promptly")
        .expect("blocking recv join");
        assert!(entered.is_ok(), "fence_epoch must enter recovery hook");

        // While `fence_epoch` is paused inside WAL reconstruction under `_dir_lock`, concurrent
        // `AsyncPartitionStorage::read_range` and metadata reads on this `current_thread` Tokio
        // runtime must complete immediately without waiting for recovery or disk I/O.
        let records = tokio::time::timeout(
            std::time::Duration::from_secs(2),
            AsyncPartitionStorage::read_range(&wal, Offset(0), 10),
        )
        .await
        .expect("read_range must not stall on current_thread during WAL recovery")
        .expect("read_range must succeed");
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].payload, b"committed-payload");
        assert_eq!(
            AsyncPartitionStorage::durable_epoch(&wal)
                .await
                .expect("durable_epoch"),
            Epoch(1)
        );

        let _ = release_tx.send(());
        let new_epoch = tokio::time::timeout(std::time::Duration::from_secs(5), fence_task)
            .await
            .expect("fence_epoch must finish after release")
            .expect("fence join")
            .expect("fence_epoch must succeed");
        assert_eq!(new_epoch, Epoch(2));
        assert_eq!(
            AsyncPartitionStorage::durable_epoch(&wal)
                .await
                .expect("durable_epoch after fence"),
            Epoch(2)
        );

        let _ = fs::remove_dir_all(&dir);
    });
}

#[test]
fn append_and_revoke_lease_are_linearizable_and_reads_remain_nonblocking() {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("current_thread runtime");

    rt.block_on(async {
        let dir = std::env::temp_dir().join(format!(
            "lupum_append_revoke_atomic_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).expect("open file wal");
        let partition = PartitionStorage::partition(&wal);
        let epoch1 = PartitionStorage::fence_epoch(&mut wal, Epoch(1)).expect("fence 1");
        let lease = LeaseToken {
            epoch: epoch1,
            holder: SessionId(7),
            generation: LeaseGeneration(1),
            expires_at: Tick(100),
        };
        AsyncPartitionStorage::install_lease(&wal, epoch1, lease, Tick(1))
            .await
            .expect("install lease");

        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        *append_after_lease_pause_hook()
            .lock()
            .expect("append pause hook lock") = Some(FenceRecoveryPauseHook {
            target_dir: dir.clone(),
            entered_tx,
            release_rx,
        });

        let wal_for_append = wal.clone();
        let append_task = tokio::spawn(async move {
            AsyncPartitionStorage::append(
                &wal_for_append,
                epoch1,
                Some(lease),
                Tick(2),
                DurableLogRecord {
                    partition,
                    offset: Offset(0),
                    epoch: epoch1,
                    session: SessionId(7),
                    request_id: RequestId(1),
                    kind: loup::RecordKind::EpisodeRecord,
                    workspace_cas: None,
                    payload: b"leased-record".to_vec(),
                },
            )
            .await
        });

        // Wait until `append` has validated the lease and paused prior to WAL write/sync.
        let entered = tokio::time::timeout(
            std::time::Duration::from_secs(5),
            tokio::task::spawn_blocking(move || entered_rx.recv()),
        )
        .await
        .expect("append must reach post-lease pause hook promptly")
        .expect("blocking recv join");
        assert!(entered.is_ok(), "append must enter pause hook");

        // Race `revoke_lease` against the paused `append` on this `current_thread` runtime.
        let wal_for_revoke = wal.clone();
        let revoke_task = tokio::spawn(async move {
            AsyncPartitionStorage::revoke_lease(&wal_for_revoke, epoch1, lease).await
        });
        tokio::time::sleep(std::time::Duration::from_millis(30)).await;
        assert!(
            !revoke_task.is_finished(),
            "revoke_lease MUST serialize behind in-flight authorized append through publication"
        );

        // Meanwhile, `tail_offset` and `read_range` on this `current_thread` runtime must
        // remain non-blocking (never waiting on WAL disk I/O or `lease_op_lock`).
        let pre_tail = tokio::time::timeout(
            std::time::Duration::from_secs(2),
            AsyncPartitionStorage::tail_offset(&wal),
        )
        .await
        .expect("tail_offset must not stall during in-flight append")
        .expect("tail_offset");
        assert_eq!(pre_tail, Offset(0));
        let pre_recs = tokio::time::timeout(
            std::time::Duration::from_secs(2),
            AsyncPartitionStorage::read_range(&wal, Offset(0), 10),
        )
        .await
        .expect("read_range must not stall during in-flight append")
        .expect("read_range");
        assert!(pre_recs.is_empty());

        // Release the paused `append`: once `revoke_lease` returns, ANY reader MUST already
        // observe the committed `tail_offset == Offset(1)` (never a stale `Offset(0)`).
        let _ = release_tx.send(());
        let revoke_res = tokio::time::timeout(std::time::Duration::from_secs(5), revoke_task)
            .await
            .expect("revoke_lease must finish once append releases")
            .expect("revoke join");
        revoke_res.expect("revoke_lease must succeed");
        let post_revoke_tail = AsyncPartitionStorage::tail_offset(&wal)
            .await
            .expect("tail_offset after revoke");
        assert_eq!(
            post_revoke_tail,
            Offset(1),
            "reader observing tail after revoke_lease completes MUST see the committed append"
        );
        let append_res = tokio::time::timeout(std::time::Duration::from_secs(5), append_task)
            .await
            .expect("append must finish")
            .expect("append join");
        assert_eq!(append_res.expect("append must succeed"), Offset(0));

        // Subsequent append with the revoked lease is strictly rejected.
        let post_err = AsyncPartitionStorage::append(
            &wal,
            epoch1,
            Some(lease),
            Tick(3),
            DurableLogRecord {
                partition,
                offset: Offset(1),
                epoch: epoch1,
                session: SessionId(7),
                request_id: RequestId(2),
                kind: loup::RecordKind::EpisodeRecord,
                workspace_cas: None,
                payload: b"after-revoke".to_vec(),
            },
        )
        .await
        .expect_err("append after revoke_lease must fail");
        assert_eq!(post_err, StorageError::LeaseRejected);

        let _ = fs::remove_dir_all(&dir);
    });
}

#[test]
fn memory_storage_lease_futures_complete_inline_outside_tokio() {
    use std::task::{Context, Poll, Waker};

    fn poll_once<F: Future + ?Sized>(mut fut: Pin<&mut F>) -> F::Output {
        let waker = Waker::noop();
        let mut cx = Context::from_waker(waker);
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(out) => out,
            Poll::Pending => panic!("in-memory storage future must resolve immediately"),
        }
    }

    let storage = MemoryPartitionStorage::new(Epoch(1), 64 * 1024);
    let lease = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        holder: SessionId(42),
        expires_at: Tick(100),
    };
    let mut install_fut = AsyncPartitionStorage::install_lease(&storage, Epoch(1), lease, Tick(1));
    poll_once(install_fut.as_mut()).expect("install_lease must succeed outside Tokio");
    assert_eq!(PartitionStorage::active_lease(&storage), Some(lease));

    let mut revoke_fut = AsyncPartitionStorage::revoke_lease(&storage, Epoch(1), lease);
    poll_once(revoke_fut.as_mut()).expect("revoke_lease must succeed outside Tokio");
    assert_eq!(PartitionStorage::active_lease(&storage), None);
}
