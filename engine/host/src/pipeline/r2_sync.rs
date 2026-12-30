//! Has Cloudflare R2 follow what happens here to the objects of `plethos`.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, RwLock, Weak};
use std::time::Duration;

use tokio::sync::{OwnedRwLockReadGuard, RwLock as AsyncRwLock, Semaphore, watch};
use tokio::time::timeout;

use crate::plethos::{NotDeleted, NotDone, PlethosObject, PlethosObjectStore, R2Client};

/// The bucket and the key of an object, as they are stored.
type Name = (String, String);

/// What became of an object in R2, once that is known.
type Outcome = Option<Became>;

#[derive(Clone, Copy, Debug)]
struct Became {
    /// For those who stored it here.
    stored: &'static str,
    /// For those who deleted it here.
    deleted: &'static str,
}

/// Sends R2 what an object is here by the time that it is its turn, and changes no object there twice at once.
/// So no older version replaces a newer one, whoever waits for that and whoever goes away.
#[derive(Debug)]
pub(super) struct R2Sync {
    /// Whoever locks the store too does that first.
    objects: Mutex<Objects>,
    /// One for each change that R2 is asked for at once, as each may hold on to an object of up to 1 MiB.
    slots: Semaphore,
}

#[derive(Debug)]
struct Objects {
    in_use: BTreeMap<Name, InUse>,
    /// With so many, those that nobody uses are dropped.
    sweep_at: usize,
    /// What R2 may have or do that is not as it is here. That is known until it is settled or the gateway ends.
    unsettled: BTreeMap<Name, Unsettled>,
    /// How many of them will be so until the gateway ends.
    never_settled: usize,
    /// How many of those there can be. No other object is deleted or changed in R2 then.
    most_unsettled: usize,
}

#[derive(Debug, Default)]
struct InUse {
    /// Whoever changes the object in R2 has this alone, and those who read it from there share it.
    lock: Arc<AsyncRwLock<()>>,
    /// The change that waits for the lock. It will send whatever is stored until then.
    next: Option<Next>,
}

#[derive(Debug)]
struct Next {
    /// The last of those that it is for.
    done: Done,
    outcome: watch::Receiver<Outcome>,
}

/// What a request did to an object here, for R2 to follow. What comes from R2 itself is none of these.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Done {
    Stored,
    Deleted,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Unsettled {
    /// It was deleted here, and R2 may still have it.
    deletion: Option<Deletion>,
    /// R2 is asked for this just now, and may do it at any time.
    asked: Option<Wanted>,
    /// The changes that R2 will not answer any more. It may still make each of them, also after later ones.
    unanswered: Option<Unanswered>,
}

/// How far the last deletion of an object here has come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Deletion {
    /// Whatever R2 is asked for was so before. If it confirms that, it can have the object again since then.
    New,
    /// R2 was asked to delete the object after that.
    Asked,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Unanswered {
    /// All of them are this one.
    Only(Wanted),
    Several,
}

/// What an object is to be in R2.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Wanted {
    Gone,
    Stored {
        content_type: String,
        sha256: String,
    },
}

/// There is no room to know of one more object that it is unsettled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TooManyUnsettled {
    /// One of the others may still be settled. If not, all of this is only forgotten with the gateway.
    pub(super) is_for_now: bool,
}

impl From<TooManyUnsettled> for NotDeleted {
    fn from(TooManyUnsettled { is_for_now }: TooManyUnsettled) -> Self {
        Self::R2IsBehind { is_for_now }
    }
}

impl Objects {
    /// Changes what is known of an object, if there is room.
    fn note<T>(
        &mut self,
        name: &Name,
        on: impl FnOnce(&mut Unsettled) -> T,
    ) -> Result<T, TooManyUnsettled> {
        let earlier = self.unsettled.remove(name);
        if earlier.is_none() && self.unsettled.len() >= self.most_unsettled {
            let is_for_now = self.never_settled < self.unsettled.len();
            return Err(TooManyUnsettled { is_for_now });
        }
        let mut object = earlier.unwrap_or_default();
        self.never_settled -= usize::from(object.unanswered.is_some());
        let done = on(&mut object);
        self.never_settled += usize::from(object.unanswered.is_some());
        if object != Unsettled::default() {
            self.unsettled.insert(name.clone(), object);
        }
        Ok(done)
    }
}

impl Unsettled {
    /// R2 is about to be asked for what is `wanted`.
    fn ask(&mut self, wanted: Wanted) {
        self.give_up();
        if wanted == Wanted::Gone {
            self.deletion = self.deletion.map(|_| Deletion::Asked);
        }
        self.asked = Some(wanted);
    }

    /// The `answer` to that. Whether R2 surely has what was wanted from now on.
    fn answer(&mut self, answer: Result<(), &NotDone>) -> bool {
        if answer.is_err_and(|error| error.may_still_happen) {
            self.give_up();
        }
        let Some(wanted) = self.asked.take() else {
            return false;
        };
        let is_settled = answer.is_ok() && self.is_no_other_unanswered(&wanted);
        if is_settled && wanted == Wanted::Gone {
            self.deletion = self.deletion.filter(|it| *it == Deletion::New);
        }
        is_settled
    }

    /// If R2 has not answered yet, nobody will know it.
    fn give_up(&mut self) {
        if let Some(wanted) = self.asked.take() {
            let is_no_other = self.is_no_other_unanswered(&wanted);
            self.unanswered = Some(match is_no_other {
                true => Unanswered::Only(wanted),
                false => Unanswered::Several,
            });
        }
    }

    fn is_no_other_unanswered(&self, wanted: &Wanted) -> bool {
        match &self.unanswered {
            None => true,
            Some(Unanswered::Only(it)) => it == wanted,
            Some(Unanswered::Several) => false,
        }
    }
}

impl Default for R2Sync {
    fn default() -> Self {
        Self::for_at_most(65_536)
    }
}

impl R2Sync {
    const MOST_CHANGES: usize = 32;

    /// Nobody waits longer than this. That is twice as long as R2 may take to answer one request.
    const WAIT: Duration = Duration::from_secs(60);

    fn for_at_most(most_unsettled: usize) -> Self {
        Self {
            objects: Mutex::new(Objects {
                in_use: BTreeMap::new(),
                sweep_at: 0,
                unsettled: BTreeMap::new(),
                never_settled: 0,
                most_unsettled,
            }),
            slots: Semaphore::new(Self::MOST_CHANGES),
        }
    }

    fn with<T>(&self, name: &Name, on: impl FnOnce(&mut InUse) -> T) -> T {
        let mut objects = self.objects.lock().expect("R2 sync lock");
        if objects.in_use.len() >= objects.sweep_at {
            // One whose runtime has ended will never be sent.
            let is_next = |next: &Next| next.outcome.has_changed().is_ok();
            let is_used = |it: &InUse| {
                it.next.as_ref().is_some_and(is_next) || Arc::strong_count(&it.lock) > 1
            };
            objects.in_use.retain(|_, object| is_used(object));
            objects.sweep_at = 2 * objects.in_use.len() + 1;
        }
        on(objects.in_use.entry(name.clone()).or_default())
    }

    fn note<T>(
        &self,
        name: &Name,
        on: impl FnOnce(&mut Unsettled) -> T,
    ) -> Result<T, TooManyUnsettled> {
        let mut objects = self.objects.lock().expect("R2 sync lock");
        objects.note(name, on)
    }

    /// Notes that the object is deleted here, once `delete` has said so. That is not done if there is no room to
    /// know of it, as the object would come back from R2. The store has to be locked.
    pub(super) fn delete<E>(
        &self,
        name: &Name,
        delete: impl FnOnce() -> Result<bool, E>,
    ) -> Result<Result<bool, E>, TooManyUnsettled> {
        self.note(name, |object| {
            let deleted = delete()?;
            if deleted {
                object.deletion = Some(Deletion::New);
            }
            Ok(deleted)
        })
    }

    /// Whether what was deleted under this name may still be in R2, or come back there.
    pub(super) fn is_deleted(&self, name: &Name) -> bool {
        let objects = self.objects.lock().expect("R2 sync lock");
        let object = objects.unsettled.get(name);
        object.is_some_and(|it| it.deletion.is_some())
    }

    /// Until this is dropped, R2 is asked for no change of the object. `None` if it takes too long to answer
    /// earlier ones.
    pub(super) async fn reading(&self, name: &Name) -> Option<OwnedRwLockReadGuard<()>> {
        let lock = self.with(name, |object| object.lock.clone());
        timeout(Self::WAIT, lock.read_owned()).await.ok()
    }

    /// Has R2 follow what was `done` to the object here, which goes on even if nobody waits for the outcome. For
    /// that, the `store` has to be locked from then on, so that no other change of it is taken for this one.
    pub(super) fn follow(
        self: &Arc<Self>,
        runtime: &tokio::runtime::Handle,
        gateway: &Arc<()>,
        client: &Arc<R2Client>,
        store: &Arc<RwLock<PlethosObjectStore>>,
        name: Name,
        done: Done,
    ) -> Following {
        let outcome = self.with(&name, |object| {
            // One whose runtime has ended tells nothing.
            let next = object.next.as_mut();
            if let Some(next) = next.filter(|next| next.outcome.has_changed().is_ok()) {
                next.done = done;
                return next.outcome.clone();
            }
            let (tells, outcome) = watch::channel(None);
            object.next = Some(Next {
                done,
                outcome: outcome.clone(),
            });
            let turn = Turn {
                sync: self.clone(),
                gateway: Arc::downgrade(gateway),
                client: client.clone(),
                store: Arc::downgrade(store),
                lock: object.lock.clone(),
                name: name.clone(),
            };
            runtime.spawn(async move { tells.send_replace(Some(turn.send().await)) });
            outcome
        });
        Following { done, outcome }
    }

    /// Waits until R2 has answered all that was to be sent until now, or says `false` if that takes too long.
    pub(super) async fn finish(&self) -> bool {
        let objects: Vec<_> = {
            let objects = self.objects.lock().expect("R2 sync lock");
            let objects = objects.in_use.values();
            objects
                .map(|it| {
                    let next = it.next.as_ref().map(|next| next.outcome.clone());
                    (it.lock.clone(), next)
                })
                .collect()
        };
        if objects.is_empty() {
            return true;
        }
        let finish = async {
            for (lock, next) in objects {
                if let Some(mut next) = next {
                    // It is an error if its runtime has ended, and then nothing is sent any more.
                    let _ = next.wait_for(Option::is_some).await;
                }
                // One that is no longer the next has the lock until R2 has answered.
                drop(lock.read().await);
            }
        };
        timeout(Self::WAIT, finish).await.is_ok()
    }
}

/// What becomes of a change in R2.
#[must_use]
pub(super) struct Following {
    done: Done,
    outcome: watch::Receiver<Outcome>,
}

impl Following {
    /// Waits until R2 has what the object was here then, or something newer, or it is not sure that it does.
    pub(super) async fn outcome(mut self) -> &'static str {
        let outcome = timeout(R2Sync::WAIT, self.outcome.wait_for(Option::is_some)).await;
        let became = outcome.ok().and_then(Result::ok).and_then(|it| *it);
        became.map_or("error", |became| match self.done {
            Done::Stored => became.stored,
            Done::Deleted => became.deleted,
        })
    }
}

/// The next change of an object in R2.
struct Turn {
    sync: Arc<R2Sync>,
    /// Tracks live `ServicePipeline` clones without ever upgrading, so a worker holding `store`
    /// cannot keep the gateway alive for queued workers on other keys.
    gateway: Weak<()>,
    client: Arc<R2Client>,
    /// Does not keep the archive open once the gateway is gone.
    store: Weak<RwLock<PlethosObjectStore>>,
    lock: Arc<AsyncRwLock<()>>,
    name: Name,
}

impl Turn {
    async fn send(self) -> Became {
        let _alone = self.lock.clone().write_owned().await;
        // Whoever has a slot waits for no object, so there will be one.
        let _slot = self.sync.slots.acquire().await;
        // What is done to it here from then on is for the next one to send.
        let take = || self.sync.with(&self.name, |object| object.next.take());
        let (is_stored, is_deleted, object) = {
            let Some(store) = self.store.upgrade() else {
                take();
                return Became {
                    stored: "error",
                    deleted: "error",
                };
            };
            let store = store.read().expect("plethos store lock");
            // Check gateway liveness while holding `store.read()`, so no local write can coalesce
            // a newer mutation into `Next` and then drop the last `ServicePipeline` before `take`.
            if self.gateway.strong_count() == 0 {
                take();
                return Became {
                    stored: "error",
                    deleted: "error",
                };
            }
            // If it was deleted last, what is stored here has come from R2 since then.
            let is_stored = take().is_some_and(|next| next.done == Done::Stored);
            let is_for_r2 = self.client.write_through() && is_stored;
            let object = store.stored(&self.name).filter(|_| is_for_r2);
            let object = object.filter(|it| it.meta.classification != "restricted");
            if object.is_some() {
                // If it is deleted from here on, that is noted again. Without room, it was not before.
                let _ = self.sync.note(&self.name, |it| it.deletion = None);
            }
            (is_stored, self.sync.is_deleted(&self.name), object.cloned())
        };
        let is_kept_here = is_stored && object.is_none();
        let became = match object {
            // R2 has confirmed to somebody else that what was deleted is gone.
            None if !is_deleted => "synced",
            object => self.change(object).await,
        };
        Became {
            // Something restricted has replaced it, so R2 has neither.
            stored: if is_kept_here { "local-only" } else { became },
            deleted: became,
        }
    }

    /// Has R2 store the `object`, or else delete what it has.
    async fn change(&self, object: Option<PlethosObject>) -> &'static str {
        let wanted = object
            .as_ref()
            .map_or(Wanted::Gone, |object| Wanted::Stored {
                content_type: object.meta.content_type.clone(),
                sha256: object.meta.content_sha256.clone(),
            });
        let is_stored = matches!(wanted, Wanted::Stored { .. });
        if let Err(error) = self.sync.note(&self.name, |it| it.ask(wanted)) {
            let error = NotDeleted::from(error);
            tracing::warn!(target: "lupum::pipeline::r2_sync", %error, "plethos does not ask R2 to change one more object");
            return "error";
        }
        let _asked = Asked(self);
        let (bucket, key) = &self.name;
        let sent = object
            .as_ref()
            .map(|object| (&*object.meta.content_type, &*object.bytes));
        let answer = self.client.change(bucket, key, sent).await;
        if let Err(error) = &answer {
            tracing::warn!(target: "lupum::pipeline::r2_sync", error = %error.why, "plethos could not change an object in R2");
        }
        if let Some(store) = self.store.upgrade() {
            let mut store = store.write().expect("plethos store lock");
            match &answer {
                Err(_) => store.note_r2_error(),
                Ok(()) if is_stored => store.note_r2_write(),
                Ok(()) => store.note_r2_delete(),
            }
        }
        let answer = answer.as_ref().copied();
        let is_settled = self.sync.note(&self.name, |it| it.answer(answer));
        // There is room, as it was unsettled until now.
        if is_settled == Ok(true) {
            "synced"
        } else {
            "error"
        }
    }
}

/// A request to change an object in R2. Without this, nobody hears the answer any more.
struct Asked<'a>(&'a Turn);

impl Drop for Asked<'_> {
    fn drop(&mut self) {
        // This may be dropped while something panics.
        if let Ok(mut objects) = self.0.sync.objects.lock() {
            let _ = objects.note(&self.0.name, Unsettled::give_up);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicBool, Ordering};

    use axum::body::{Body, to_bytes};
    use axum::http::{Method, Request, StatusCode};
    use proptest::prelude::*;
    use tower::ServiceExt;

    use super::*;
    use crate::{GatewayConfig, R2RemoteConfig, ServicePipeline, build_router};

    async fn in_front_of(r2: axum::Router) -> ServicePipeline {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let address = listener.local_addr().unwrap();
        tokio::spawn(async move { axum::serve(listener, r2).await.unwrap() });
        let mut config = GatewayConfig::default();
        config.plethos.seed_demo_objects = false;
        config.plethos.r2 = Some(R2RemoteConfig {
            endpoint: format!("http://{address}"),
            bucket: "r2-test-bucket".into(),
            region: "auto".into(),
            key_prefix: String::new(),
            access_key_id_env: "CARGO_PKG_NAME".into(),
            secret_access_key_env: "CARGO_PKG_NAME".into(),
            write_through: true,
            read_through: true,
            timeout_ms: 30_000,
        });
        ServicePipeline::with_local_defaults(config).unwrap()
    }

    #[tokio::test]
    async fn what_comes_from_r2_is_not_sent_back() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let may_answer = Arc::new(Semaphore::new(1));
        let answers = may_answer.clone();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            tells.send(method).unwrap();
            may_answer.acquire().await.unwrap().forget();
            StatusCode::OK
        });
        let gateway = in_front_of(r2).await;
        let put = gateway.plethos_put_object("bucket", "a", "text/plain", "internal", vec![]);
        assert_eq!(put.await.unwrap().2, "synced");
        assert_eq!(asked.recv().await, Some(Method::PUT));
        let delete = || {
            let gateway = gateway.clone();
            tokio::spawn(async move { gateway.plethos_delete("bucket", "a").await.unwrap() })
        };
        let first = delete();
        assert_eq!(asked.recv().await, Some(Method::DELETE));
        let second = delete();
        let name = ("bucket".to_owned(), "a".to_owned());
        while gateway.r2_sync.with(&name, |object| object.next.is_none()) {
            tokio::task::yield_now().await;
        }
        // Once R2 has deleted it, somebody reads what another gateway has stored there since.
        let theirs = b"theirs".to_vec();
        {
            let mut store = gateway.plethos_store.write().unwrap();
            let archived = store.archive_from_r2("bucket", "a", "text/plain", theirs);
            assert!(archived.is_ok());
        }
        answers.add_permits(2);
        for deleted in [first, second] {
            assert_eq!(deleted.await.unwrap(), Some("synced"));
        }
        gateway.finish_r2_changes().await;
        assert!(asked.try_recv().is_err());
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn what_a_runtime_leaves_behind_is_forgotten() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let may_answer = Arc::new(Semaphore::new(1));
        let answers = may_answer.clone();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            tells.send(method).unwrap();
            may_answer.acquire().await.unwrap().forget();
            StatusCode::OK
        });
        let gateway = in_front_of(r2).await;
        let put = gateway.plethos_put_object("bucket", "a", "text/plain", "internal", vec![]);
        assert_eq!(put.await.unwrap().2, "synced");
        assert_eq!(asked.recv().await, Some(Method::PUT));
        let delete = || {
            let gateway = gateway.clone();
            async move { gateway.plethos_delete("bucket", "a").await.unwrap() }
        };
        let first = tokio::spawn(delete());
        assert_eq!(asked.recv().await, Some(Method::DELETE));
        let name = ("bucket".to_owned(), "a".to_owned());
        let next_is = |is: fn(Option<&Next>) -> bool| {
            gateway
                .r2_sync
                .with(&name, |object| is(object.next.as_ref()))
        };
        // Another one is to delete it too, but ends before it is its turn.
        let other = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(1)
            .enable_all()
            .build()
            .unwrap();
        other.spawn(delete());
        while next_is(|next| next.is_none()) {
            tokio::task::yield_now().await;
        }
        other.shutdown_background();
        while next_is(|next| next.is_some_and(|next| next.outcome.has_changed().is_ok())) {
            tokio::task::yield_now().await;
        }
        answers.add_permits(1);
        assert_eq!(first.await.unwrap(), Some("synced"));
        gateway.finish_r2_changes().await;
        for n in 0..8 {
            let other = ("bucket".to_owned(), n.to_string());
            gateway.r2_sync.with(&other, |_| ());
        }
        let objects = gateway.r2_sync.objects.lock().unwrap();
        assert!(!objects.in_use.contains_key(&name));
        assert!(objects.unsettled.is_empty());
    }

    #[tokio::test]
    async fn no_deletion_waits_for_what_r2_never_answers() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let may_answer = Arc::new(Semaphore::new(0));
        let has_failed = Arc::new(AtomicBool::new(false));
        let answers = may_answer.clone();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            tells.send(method).unwrap();
            may_answer.acquire().await.unwrap().forget();
            match has_failed.swap(true, Ordering::SeqCst) {
                true => StatusCode::OK,
                false => StatusCode::INTERNAL_SERVER_ERROR,
            }
        });
        let mut gateway = in_front_of(r2).await;
        gateway.r2_sync = Arc::new(R2Sync::for_at_most(1));
        let put = |key: &'static str| {
            let gateway = gateway.clone();
            tokio::spawn(async move {
                let put =
                    gateway.plethos_put_object("bucket", key, "text/plain", "internal", vec![]);
                put.await.unwrap().2
            })
        };
        let is_refused = async |is_for_now: bool| {
            let request = Request::delete("/v1/s3/bucket/b");
            let request = request.body(Body::empty()).unwrap();
            let answer = build_router(gateway.clone()).oneshot(request).await;
            let (head, body) = answer.unwrap().into_parts();
            assert_eq!(head.status, StatusCode::SERVICE_UNAVAILABLE);
            let body = to_bytes(body, 1 << 16).await.unwrap();
            let body = String::from_utf8(body.to_vec()).unwrap();
            assert!(body.contains("r2_is_behind"), "{body}");
            let retryable = format!("\"retryable\":{is_for_now}");
            assert!(body.contains(&retryable), "{body}");
            assert!(gateway.plethos_get_object("bucket", "b").await.is_some());
        };
        let first = put("a");
        assert_eq!(asked.recv().await, Some(Method::PUT));
        assert_eq!(put("b").await.unwrap(), "error");
        // R2 may still answer.
        is_refused(true).await;
        answers.add_permits(1);
        assert_eq!(first.await.unwrap(), "error");
        is_refused(false).await;
        // Now it has the same, but may still store it once more after something else.
        let again = put("a");
        assert_eq!(asked.recv().await, Some(Method::PUT));
        is_refused(false).await;
        answers.add_permits(1);
        assert_eq!(again.await.unwrap(), "synced");
        is_refused(false).await;
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn what_nobody_waits_for_is_never_settled() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            tells.send(method).unwrap();
            std::future::pending::<StatusCode>().await
        });
        let mut gateway = in_front_of(r2).await;
        gateway.r2_sync = Arc::new(R2Sync::for_at_most(1));
        let sync = gateway.r2_sync.clone();
        let other = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(1)
            .enable_all()
            .build()
            .unwrap();
        other.spawn(async move {
            let put = gateway.plethos_put_object("bucket", "a", "text/plain", "internal", vec![]);
            put.await.unwrap().2
        });
        assert_eq!(asked.recv().await, Some(Method::PUT));
        let delete = || {
            let name = ("bucket".to_owned(), "b".to_owned());
            sync.delete(&name, || Ok::<_, ()>(true)).unwrap_err()
        };
        assert!(delete().is_for_now);
        other.shutdown_background();
        let is_known = async {
            while delete().is_for_now {
                tokio::task::yield_now().await;
            }
        };
        timeout(R2Sync::WAIT, is_known).await.unwrap();
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn a_deletion_that_cannot_be_noted_can_be_asked_for_again() {
        let refuses = Arc::new(AtomicBool::new(true));
        let is_refusing = refuses.clone();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            match method != Method::GET && is_refusing.load(Ordering::SeqCst) {
                true => StatusCode::FORBIDDEN,
                false => StatusCode::OK,
            }
        });
        let mut gateway = in_front_of(r2).await;
        gateway.r2_sync = Arc::new(R2Sync::for_at_most(1));
        for n in 0..8 {
            let key = format!("a{n}");
            let put = gateway.plethos_put_object("bucket", &key, "text/plain", "internal", vec![]);
            assert_eq!(put.await.unwrap().2, "error");
        }
        let delete = async |key: &str| {
            let request = Request::delete(format!("/v1/s3/{key}"));
            let request = request.body(Body::empty()).unwrap();
            let answer = build_router(gateway.clone()).oneshot(request).await;
            let (head, body) = answer.unwrap().into_parts();
            let body = to_bytes(body, 1 << 16).await.unwrap();
            let sync = head.headers.get("x-lupum-r2-sync");
            let sync = sync.map(|it| it.to_str().unwrap().to_owned());
            (head.status, sync, String::from_utf8(body.to_vec()).unwrap())
        };
        let mut deleting = tokio::task::JoinSet::new();
        for n in 0..8 {
            let gateway = gateway.clone();
            deleting.spawn(async move {
                let deleted = gateway.plethos_delete("bucket", &format!("a{n}")).await;
                deleted.map(|sync| (n, sync))
            });
        }
        let deleted = deleting.join_all().await;
        let deleted: Vec<_> = deleted.into_iter().flatten().collect();
        let [(first, Some("error"))] = deleted[..] else {
            panic!("{deleted:?}");
        };
        // What is read from R2 needs no room, but to delete it does.
        assert!(gateway.plethos_get_object("bucket", "b").await.is_some());
        let (status, _, body) = delete("bucket/b").await;
        assert_eq!(status, StatusCode::SERVICE_UNAVAILABLE);
        assert!(body.contains("\"retryable\":true"), "{body}");
        assert!(gateway.plethos_get_object("bucket", "b").await.is_some());
        // There need not be any for what is not here.
        assert_eq!(delete("bucket/c").await.0, StatusCode::NOT_FOUND);
        assert_eq!(delete("NO_BUCKET/b").await.0, StatusCode::BAD_REQUEST);
        refuses.store(false, Ordering::SeqCst);
        for key in [format!("bucket/a{first}"), "bucket/b".to_owned()] {
            let (status, sync, _) = delete(&key).await;
            assert_eq!(
                (status, sync.as_deref()),
                (StatusCode::NO_CONTENT, Some("synced"))
            );
        }
    }

    #[tokio::test]
    async fn a_queued_worker_stops_once_the_gateway_drops_even_if_the_store_arc_is_held() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let may_answer = Arc::new(Semaphore::new(0));
        let answers = may_answer.clone();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            let _ = tells.send(method);
            may_answer.acquire().await.unwrap().forget();
            StatusCode::OK
        });
        let gateway = in_front_of(r2).await;
        // Simulate another worker temporarily holding an Arc<RwLock<PlethosObjectStore>>.
        let held_store = Arc::clone(&gateway.plethos_store);
        let first = {
            let gateway = gateway.clone();
            tokio::spawn(async move {
                gateway
                    .plethos_put_object("bucket", "a", "text/plain", "internal", b"1".to_vec())
                    .await
            })
        };
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(10), asked.recv())
                .await
                .unwrap(),
            Some(Method::PUT)
        );
        let queued = {
            let gateway = gateway.clone();
            tokio::spawn(async move {
                gateway
                    .plethos_put_object("bucket", "a", "text/plain", "internal", b"2".to_vec())
                    .await
            })
        };
        let name = ("bucket".to_owned(), "a".to_owned());
        tokio::time::timeout(Duration::from_secs(10), async {
            while gateway.r2_sync.with(&name, |object| object.next.is_none()) {
                tokio::task::yield_now().await;
            }
        })
        .await
        .expect("second mutation queued");
        first.abort();
        queued.abort();
        let _ = first.await;
        let _ = queued.await;
        // Drop the last ServicePipeline while `held_store` keeps `store.upgrade()` alive.
        drop(gateway);
        answers.add_permits(1);
        let unexpected = tokio::time::timeout(Duration::from_millis(200), asked.recv()).await;
        assert!(
            unexpected.is_err(),
            "queued worker must not call R2 after last ServicePipeline drops"
        );
        drop(held_store);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn a_worker_blocked_on_store_read_stops_if_the_gateway_drops() {
        let (tells, mut asked) = tokio::sync::mpsc::unbounded_channel();
        let r2 = axum::Router::new().fallback(move |method: Method| async move {
            let _ = tells.send(method);
            StatusCode::OK
        });
        let gateway = in_front_of(r2).await;
        let sync = Arc::clone(&gateway.r2_sync);
        let client = Arc::clone(gateway.r2_client.as_ref().unwrap());
        let store = Arc::clone(&gateway.plethos_store);
        let name = ("bucket".to_owned(), "blocked".to_owned());
        let gateway_token = Arc::new(());

        // Hold the store write lock so the spawned worker upgrades `store` and blocks on `read()`.
        let following = {
            let mut write_guard = store.write().unwrap();
            write_guard
                .put_object(
                    "bucket",
                    "blocked",
                    "text/plain",
                    "internal",
                    b"v1".to_vec(),
                )
                .unwrap();
            let following = sync.follow(
                &tokio::runtime::Handle::current(),
                &gateway_token,
                &client,
                &store,
                name.clone(),
                Done::Stored,
            );
            // Let the worker reach `store.read()` while `gateway_token` is still alive.
            std::thread::sleep(Duration::from_millis(50));
            // Drop the last gateway token before releasing the store write lock.
            drop(gateway_token);
            following
        };
        assert_eq!(following.outcome().await, "error");
        let unexpected = tokio::time::timeout(Duration::from_millis(200), asked.recv()).await;
        assert!(
            unexpected.is_err(),
            "worker blocked on store.read() must discard queued work once gateway drops"
        );
        drop(gateway);
    }

    proptest! {
        /// Here, R2 may make a change that it did not answer at any time.
        #[test]
        fn r2_has_for_good_what_is_settled(
            steps in prop::collection::vec(
                (0..2_usize, 0..3_u8, 0..5_u8, any::<bool>()),
                1..24,
            ),
        ) {
            let sync = R2Sync::for_at_most(1);
            let names = ["a", "b"].map(|key| ("bucket".to_owned(), key.to_owned()));
            let mut may_still_happen: [Vec<Wanted>; 2] = Default::default();
            let mut are_deleted = [false; 2];
            for (n, what, answer, is_deleted_since) in steps {
                let is_other_for_now = may_still_happen[1 - n].is_empty();
                let (name, may_still_happen) = (&names[n], &mut may_still_happen[n]);
                let wanted = match what {
                    0 => Wanted::Gone,
                    _ => Wanted::Stored { content_type: String::new(), sha256: what.to_string() },
                };
                let is_known = are_deleted[n] || !may_still_happen.is_empty();
                let has_room = is_known || sync.objects.lock().unwrap().unsettled.is_empty();
                let noted = match what {
                    0 => sync.delete(name, || Ok::<_, ()>(true)).map(|_| ()),
                    _ => sync.note(name, |it| it.deletion = None),
                };
                let is_full = TooManyUnsettled { is_for_now: is_other_for_now };
                prop_assert_eq!(noted, has_room.then_some(()).ok_or(is_full));
                if !has_room {
                    continue;
                }
                are_deleted[n] = what == 0;
                prop_assert_eq!(sync.note(name, |it| it.ask(wanted.clone())), Ok(()));
                may_still_happen.push(wanted.clone());
                if is_deleted_since {
                    // It was stored here again, and that is not sent yet.
                    are_deleted[n] = true;
                    prop_assert!(sync.delete(name, || Ok::<_, ()>(true)).is_ok());
                }
                let failed = |may_still_happen| NotDone { why: String::new(), may_still_happen };
                let answer = match answer {
                    // Whoever asked is gone.
                    0 => {
                        prop_assert_eq!(sync.note(name, Unsettled::give_up), Ok(()));
                        continue;
                    }
                    1 => Err(failed(true)),
                    2 => Err(failed(false)),
                    _ => Ok(()),
                };
                if !answer.as_ref().is_err_and(|it| it.may_still_happen) {
                    may_still_happen.pop();
                }
                let answer = answer.as_ref().copied();
                let is_settled = sync.note(name, |it| it.answer(answer));
                let is_all_the_same = may_still_happen.iter().all(|it| *it == wanted);
                prop_assert_eq!(is_settled, Ok(answer.is_ok() && is_all_the_same));
                are_deleted[n] &= is_settled != Ok(true) || is_deleted_since;
                prop_assert_eq!(sync.is_deleted(name), are_deleted[n]);
            }
            prop_assert!(sync.objects.lock().unwrap().unsettled.len() <= 1);
        }
    }
}
