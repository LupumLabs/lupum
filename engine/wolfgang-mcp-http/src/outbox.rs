//! Byte-bounded and count-bounded ordered client output queue with deadline-enforced writing.
//!
//! Guarantees that queued replies never exceed `max_bytes` (while still admitting a single
//! oversized frame when the queue is otherwise empty), bounds every `write_all` + `flush` call,
//! and propagates writer errors or client disconnect immediately to all producers.

use std::{
    collections::VecDeque,
    io,
    sync::{Arc, Mutex},
    time::Duration,
};

use tokio::{
    io::{AsyncWrite, AsyncWriteExt},
    sync::{Notify, watch},
};

/// Default maximum frames queued for the client writer.
pub const DEFAULT_OUTBOX_MAX_FRAMES: usize = 256;
/// Default aggregate byte ceiling for queued client frames (32 MiB).
pub const DEFAULT_OUTBOX_MAX_BYTES: usize = 32 * 1024 * 1024;
/// Default timeout for both outbox admission and writer progress (`write_all` + `flush`).
pub const DEFAULT_CLIENT_WRITE_TIMEOUT: Duration = Duration::from_secs(30);

/// Why pushing to [`ClientOutbox`] failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OutboxPushError {
    /// Client writer closed, disconnected, or failed.
    Closed,
    /// Client stopped draining within the write timeout.
    TimedOut,
    /// Proxy is shutting down.
    Cancelled,
}

struct QueueInner {
    frames: VecDeque<Vec<u8>>,
    queued_bytes: usize,
    /// No more producers will enqueue (normal shutdown).
    producers_closed: bool,
    /// Consumer (writer) exited or failed; producers must stop immediately.
    writer_closed: bool,
}

/// Shared, byte-bounded FIFO queue feeding the dedicated client stdout writer task.
#[derive(Clone)]
pub(crate) struct ClientOutbox {
    max_frames: usize,
    max_bytes: usize,
    inner: Arc<Mutex<QueueInner>>,
    not_full: Arc<Notify>,
    not_empty: Arc<Notify>,
}

impl ClientOutbox {
    pub(crate) fn new(max_frames: usize, max_bytes: usize) -> Self {
        Self {
            max_frames: max_frames.max(1),
            max_bytes: max_bytes.max(1),
            inner: Arc::new(Mutex::new(QueueInner {
                frames: VecDeque::new(),
                queued_bytes: 0,
                producers_closed: false,
                writer_closed: false,
            })),
            not_full: Arc::new(Notify::new()),
            not_empty: Arc::new(Notify::new()),
        }
    }

    /// Enqueues `frame` subject to both frame-count and aggregate byte ceilings (allowing a single
    /// frame larger than `max_bytes` when the queue is otherwise empty).
    pub(crate) async fn push(
        &self,
        frame: Vec<u8>,
        timeout: Duration,
        cancel_rx: &mut watch::Receiver<bool>,
    ) -> Result<(), OutboxPushError> {
        let len = frame.len();
        let deadline = tokio::time::Instant::now().checked_add(timeout);
        let mut pending = Some(frame);

        loop {
            let notified = {
                let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
                if inner.writer_closed {
                    return Err(OutboxPushError::Closed);
                }
                let fits = inner.frames.is_empty()
                    || (inner.frames.len() < self.max_frames
                        && inner.queued_bytes.saturating_add(len) <= self.max_bytes);
                if fits {
                    inner.queued_bytes = inner.queued_bytes.saturating_add(len);
                    inner
                        .frames
                        .push_back(pending.take().expect("frame present"));
                    self.not_empty.notify_one();
                    return Ok(());
                }
                self.not_full.notified()
            };

            let sleep_fut = async {
                match deadline {
                    Some(at) => tokio::time::sleep_until(at).await,
                    None => std::future::pending::<()>().await,
                }
            };
            tokio::select! {
                biased;
                _ = wait_cancelled(cancel_rx) => return Err(OutboxPushError::Cancelled),
                _ = sleep_fut => return Err(OutboxPushError::TimedOut),
                _ = notified => {}
            }
        }
    }

    /// Best-effort enqueue used during fatal teardown to deliver final error replies.
    /// Returns `false` if the writer is closed or did not free capacity within `timeout`.
    pub(crate) async fn push_best_effort(&self, frame: Vec<u8>, timeout: Duration) -> bool {
        let len = frame.len();
        let deadline = tokio::time::Instant::now().checked_add(timeout);
        let mut pending = Some(frame);

        loop {
            let notified = {
                let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
                if inner.writer_closed {
                    return false;
                }
                let fits = inner.frames.is_empty()
                    || (inner.frames.len() < self.max_frames
                        && inner.queued_bytes.saturating_add(len) <= self.max_bytes);
                if fits {
                    inner.queued_bytes = inner.queued_bytes.saturating_add(len);
                    inner
                        .frames
                        .push_back(pending.take().expect("frame present"));
                    self.not_empty.notify_one();
                    return true;
                }
                self.not_full.notified()
            };

            match deadline {
                Some(at) => {
                    if tokio::time::timeout_at(at, notified).await.is_err() {
                        return false;
                    }
                }
                None => notified.await,
            }
        }
    }

    /// Signals that no more frames will be enqueued so the writer drains and exits cleanly.
    pub(crate) fn close_producers(&self) {
        let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        inner.producers_closed = true;
        self.not_empty.notify_waiters();
    }

    /// Signals that the writer failed or exited so blocked producers unblock immediately.
    pub(crate) fn close_writer(&self) {
        let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        inner.writer_closed = true;
        self.not_full.notify_waiters();
    }

    async fn pop(&self) -> Option<Vec<u8>> {
        loop {
            let notified = {
                let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
                if let Some(frame) = inner.frames.pop_front() {
                    inner.queued_bytes = inner.queued_bytes.saturating_sub(frame.len());
                    self.not_full.notify_waiters();
                    return Some(frame);
                }
                if inner.producers_closed {
                    return None;
                }
                self.not_empty.notified()
            };
            notified.await;
        }
    }
}

/// Runs the dedicated client writer loop with bounded progress per frame, propagating any I/O
/// failure or stall immediately via `on_failure`.
pub(crate) async fn run_writer_loop<W, F>(
    outbox: ClientOutbox,
    mut writer: W,
    write_timeout: Duration,
    on_failure: F,
) -> Result<(), io::Error>
where
    W: AsyncWrite + Unpin,
    F: FnOnce(),
{
    while let Some(frame) = outbox.pop().await {
        let res = tokio::time::timeout(write_timeout, async {
            writer.write_all(&frame).await?;
            writer.flush().await
        })
        .await;
        match res {
            Ok(Ok(())) => {}
            Ok(Err(err)) => {
                outbox.close_writer();
                on_failure();
                return Err(err);
            }
            Err(_) => {
                outbox.close_writer();
                on_failure();
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "client output writer stalled past write timeout",
                ));
            }
        }
    }
    outbox.close_writer();
    Ok(())
}

async fn wait_cancelled(rx: &mut watch::Receiver<bool>) {
    if *rx.borrow() {
        return;
    }
    while rx.changed().await.is_ok() {
        if *rx.borrow() {
            return;
        }
    }
}
