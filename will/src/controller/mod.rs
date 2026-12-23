//! Concurrent, independent sessions under one deterministic owner.
//!
//! Each session is a minerva station. Its [`SessionId`] names the station, a
//! command's identity is the [`Dot`] `(session, counter)`, and the session's
//! own [`FifoIdeal`] releases its commands strictly in counter order. The
//! controller performs no I/O, reads no clock, draws no randomness, and mutates
//! only through `&mut self`.
//!
//! Authority is branded. [`SessionController::scope`] mints a controller under
//! a fresh invariant lifetime, and every [`SessionGrant`] and [`Seat`] it issues
//! carries that lifetime: a token from one controller does not type-check
//! against another and cannot outlive its own. Within a controller a grant acts
//! only on its own session, and closing consumes it.
//!
//! Backpressure is per session. A submission is judged only by its session's
//! delivered frontier and buffer: a counter more than `max_pending` past the
//! frontier is refused, so a full buffer always holds the next deliverable
//! command and no session can wedge itself. The shared quantities are the
//! population limit at open and the exclusive seats, nothing else.

use alloc::collections::{BTreeMap, BTreeSet};
use core::{
    fmt,
    marker::PhantomData,
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
};
use minerva::{
    kairos::Kairos,
    metis::{Dot, Event, FifoIdeal, VersionVector},
};

#[cfg(test)]
mod tests;

/// Invariant lifetime tying grants and seats to the controller that minted them.
#[derive(Clone, Copy)]
struct Brand<'brand>(PhantomData<fn(&'brand ()) -> &'brand ()>);

impl Brand<'_> {
    const fn new() -> Self {
        Self(PhantomData)
    }
}

/// Validated population and per-session buffer bounds. There is no default.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ControllerLimits {
    /// Sessions holding a population slot, open or draining.
    sessions: NonZeroUsize,
    /// Commands one session may buffer: its window past the delivered frontier.
    pending: NonZeroUsize,
}

impl ControllerLimits {
    /// Ceiling on [`max_sessions`](Self::max_sessions); one release scans at
    /// most this many sessions.
    pub const MAX_SESSIONS: NonZeroUsize = NonZeroUsize::new(1024).unwrap();
    /// Ceiling on [`max_pending`](Self::max_pending).
    pub const MAX_PENDING: NonZeroUsize = NonZeroUsize::new(1024).unwrap();

    /// Validates both bounds against their ceilings.
    ///
    /// # Errors
    ///
    /// [`LimitsError`] names the bound above its ceiling.
    pub const fn new(
        max_sessions: NonZeroUsize,
        max_pending: NonZeroUsize,
    ) -> Result<Self, LimitsError> {
        if max_sessions.get() > Self::MAX_SESSIONS.get() {
            return Err(LimitsError::SessionsAboveCeiling);
        }
        if max_pending.get() > Self::MAX_PENDING.get() {
            return Err(LimitsError::PendingAboveCeiling);
        }
        Ok(Self {
            sessions: max_sessions,
            pending: max_pending,
        })
    }

    /// Sessions that may hold a population slot at once, draining ones included.
    #[must_use]
    pub const fn max_sessions(self) -> NonZeroUsize {
        self.sessions
    }

    /// Commands one session may buffer, which is also how far past its
    /// delivered frontier a counter may lie.
    #[must_use]
    pub const fn max_pending(self) -> NonZeroUsize {
        self.pending
    }

    /// The admission window as a counter distance.
    fn window(self) -> u64 {
        u64::try_from(self.pending.get()).unwrap_or(u64::MAX)
    }
}

/// A limit above its ceiling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum LimitsError {
    /// `max_sessions` exceeds [`ControllerLimits::MAX_SESSIONS`].
    #[error("session limit exceeds {}", ControllerLimits::MAX_SESSIONS)]
    SessionsAboveCeiling,
    /// `max_pending` exceeds [`ControllerLimits::MAX_PENDING`].
    #[error("pending limit exceeds {}", ControllerLimits::MAX_PENDING)]
    PendingAboveCeiling,
}

/// A session's identity and its minerva station.
///
/// Minted only by [`SessionController::open`], in increasing order, and never
/// reused within one controller.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SessionId(NonZeroU32);

impl SessionId {
    /// The nonzero identity.
    #[must_use]
    pub const fn get(self) -> NonZeroU32 {
        self.0
    }

    /// The station every dot of this session carries.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.0.get()
    }
}

/// Move-only proof that one session of one controller is open.
///
/// Session-scoped calls borrow it and [`SessionController::close`] consumes
/// it, so a closed session has no grant. Dropping it instead leaves the session
/// open, holding its population slot, until the controller is dropped.
///
/// It is neither [`Clone`] nor [`Copy`]:
///
/// ```compile_fail
/// fn duplicable<T: Clone>() {}
/// duplicable::<will::controller::SessionGrant<'static>>();
/// ```
///
/// ```compile_fail
/// fn copyable<T: Copy>() {}
/// copyable::<will::controller::SessionGrant<'static>>();
/// ```
///
/// It does not type-check against another controller:
///
/// ```compile_fail
/// # use core::num::{NonZeroU64, NonZeroUsize};
/// # use will::controller::{ControllerLimits, SessionController};
/// # let limits = ControllerLimits::new(NonZeroUsize::MIN, NonZeroUsize::MIN).unwrap();
/// SessionController::<u8>::scope(limits, |mut first| {
///     let grant = first.open().unwrap();
///     SessionController::<u8>::scope(limits, |mut second| {
///         let _ = second.submit(&grant, NonZeroU64::MIN, 0);
///     });
/// });
/// ```
///
/// It cannot escape its controller:
///
/// ```compile_fail
/// # use core::num::NonZeroUsize;
/// # use will::controller::{ControllerLimits, SessionController};
/// # let limits = ControllerLimits::new(NonZeroUsize::MIN, NonZeroUsize::MIN).unwrap();
/// let _escaped = SessionController::<u8>::scope(limits, |mut controller| controller.open());
/// ```
///
/// And it does not survive its own close:
///
/// ```compile_fail
/// # use core::num::{NonZeroU64, NonZeroUsize};
/// # use will::controller::{ControllerLimits, SessionController};
/// # let limits = ControllerLimits::new(NonZeroUsize::MIN, NonZeroUsize::MIN).unwrap();
/// SessionController::<u8>::scope(limits, |mut controller| {
///     let grant = controller.open().unwrap();
///     let _ = controller.close(grant);
///     let _ = controller.submit(&grant, NonZeroU64::MIN, 0);
/// });
/// ```
///
/// The same calls against the minting controller, before the close, compile:
///
/// ```
/// # use core::num::{NonZeroU64, NonZeroUsize};
/// # use will::controller::{ControllerLimits, SessionController, SessionGrant};
/// # let limits = ControllerLimits::new(NonZeroUsize::MIN, NonZeroUsize::MIN).unwrap();
/// fn named<T>() {}
/// named::<SessionGrant<'static>>();
/// SessionController::<u8>::scope(limits, |mut first| {
///     let grant = first.open().unwrap();
///     SessionController::<u8>::scope(limits, |_second| {
///         let _ = first.submit(&grant, NonZeroU64::MIN, 0);
///     });
///     let _ = first.submit(&grant, NonZeroU64::MIN, 0);
///     let _ = first.close(grant);
/// });
/// ```
#[must_use = "a dropped grant leaves its session open until the controller is dropped"]
pub struct SessionGrant<'brand> {
    id: SessionId,
    _brand: Brand<'brand>,
}

impl SessionGrant<'_> {
    /// The session this grant speaks for.
    #[must_use]
    pub const fn id(&self) -> SessionId {
        self.id
    }
}

impl fmt::Debug for SessionGrant<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SessionGrant")
            .field("id", &self.id)
            .finish()
    }
}

/// An exclusive seat: at most one live [`Seat`] per kind per controller.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum SeatKind {
    /// The OS copy and paste buffer.
    Pasteboard,
}

impl fmt::Display for SeatKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Pasteboard => "pasteboard",
        })
    }
}

/// Move-only token for the one live seat of its kind.
///
/// [`SessionController::return_seat`] consumes it. A dropped token leaks the
/// seat until the controller is dropped, and its holder can no longer close:
/// a lost token never hands the seat on silently.
///
/// ```compile_fail
/// fn duplicable<T: Clone>() {}
/// duplicable::<will::controller::Seat<'static>>();
/// ```
///
/// ```compile_fail
/// fn copyable<T: Copy>() {}
/// copyable::<will::controller::Seat<'static>>();
/// ```
///
/// ```
/// fn named<T>() {}
/// named::<will::controller::Seat<'static>>();
/// ```
#[must_use = "a dropped seat stays held until the controller is dropped"]
pub struct Seat<'brand> {
    kind: SeatKind,
    holder: SessionId,
    _brand: Brand<'brand>,
}

impl Seat<'_> {
    /// The seat this token holds.
    #[must_use]
    pub const fn kind(&self) -> SeatKind {
        self.kind
    }

    /// The session holding it.
    #[must_use]
    pub const fn holder(&self) -> SessionId {
        self.holder
    }
}

impl fmt::Debug for Seat<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Seat")
            .field("kind", &self.kind)
            .field("holder", &self.holder)
            .finish()
    }
}

/// Holder of each seat kind. The exhaustive match and destructure below make
/// a new kind a compile error until it has a slot and is scanned.
#[derive(Default)]
struct Seats {
    pasteboard: Option<SessionId>,
}

impl Seats {
    const fn slot_mut(&mut self, kind: SeatKind) -> &mut Option<SessionId> {
        match kind {
            SeatKind::Pasteboard => &mut self.pasteboard,
        }
    }

    fn holders(&self) -> [(SeatKind, Option<SessionId>); 1] {
        let Self { pasteboard } = *self;
        [(SeatKind::Pasteboard, pasteboard)]
    }

    fn held_by(&self, id: SessionId) -> Option<SeatKind> {
        self.holders()
            .into_iter()
            .find_map(|(kind, holder)| (holder == Some(id)).then_some(kind))
    }

    fn held(&self) -> usize {
        self.holders()
            .into_iter()
            .filter(|(_, holder)| holder.is_some())
            .count()
    }
}

/// Lifecycle phase, in the `Open -> Draining -> Closed` vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SessionPhase {
    /// A grant exists and admission is open.
    Open,
    /// Closed to admission; buffered in-sequence commands still release.
    Draining,
    /// Retired: no slot, no buffer, and an identity that is never reissued.
    Closed,
}

/// Counts for one session. Carries no payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SessionStatus {
    id: SessionId,
    phase: SessionPhase,
    pending: usize,
    delivered: u64,
}

impl SessionStatus {
    /// The session.
    #[must_use]
    pub const fn id(self) -> SessionId {
        self.id
    }

    /// Its lifecycle phase.
    #[must_use]
    pub const fn phase(self) -> SessionPhase {
        self.phase
    }

    /// Commands buffered and not yet released.
    #[must_use]
    pub const fn pending(self) -> usize {
        self.pending
    }

    /// Its delivered frontier: every counter up to this one has been released.
    #[must_use]
    pub const fn delivered(self) -> u64 {
        self.delivered
    }
}

/// How an admitted submission was taken.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Admission {
    /// Newly buffered; it releases after every lower counter of its session.
    Buffered,
    /// A retry of a buffered dot. The first payload stands; this one is dropped.
    AlreadyPending,
    /// A replay at or below the delivered frontier; the payload is dropped.
    AlreadyReleased,
}

/// One released command, the next in its session's counter order.
#[must_use = "a released command is lost unless it is delivered"]
pub struct Delivery<T> {
    session: SessionId,
    counter: NonZeroU64,
    payload: T,
}

impl<T> Delivery<T> {
    /// The session that submitted it.
    #[must_use]
    pub const fn session(&self) -> SessionId {
        self.session
    }

    /// Its identity: the session's station and its counter.
    #[must_use]
    pub const fn dot(&self) -> Dot {
        Dot::new(self.session.station(), self.counter)
    }

    /// The opaque payload.
    #[must_use]
    pub const fn payload(&self) -> &T {
        &self.payload
    }

    /// Takes the payload.
    #[must_use]
    pub fn into_payload(self) -> T {
        self.payload
    }
}

impl<T> fmt::Debug for Delivery<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Delivery")
            .field("session", &self.session)
            .field("counter", &self.counter)
            .finish_non_exhaustive()
    }
}

/// What closing did with the session's buffer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CloseOutcome {
    /// Nothing was releasable. The session retired at once, freeing its slot,
    /// and dropped its `discarded` buffered commands.
    Closed {
        /// Buffered commands stranded behind a counter gap.
        discarded: usize,
    },
    /// `releasable` in-sequence commands still drain through
    /// [`SessionController::release`]. The session keeps its slot until the
    /// last of them is released, then retires and drops the rest.
    Draining {
        /// The gap-free run above the delivered frontier.
        releasable: usize,
        /// Buffered commands stranded behind a counter gap.
        discarded: usize,
    },
}

/// Why `open` refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum OpenError {
    /// Every identity has been minted; this controller opens no more sessions.
    #[error("session identities are exhausted")]
    IdentitiesExhausted,
    /// Every population slot is held by an open or draining session.
    #[error("session population is at its limit of {limit}")]
    PopulationFull {
        /// The configured population limit.
        limit: NonZeroUsize,
    },
}

/// Why `submit` refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum SubmitError {
    /// The counter lies more than `window` past the session's delivered
    /// frontier. Retry once releases advance the frontier.
    #[error("command counter lies beyond the {window}-command delivery window")]
    BeyondWindow {
        /// The session's window, [`ControllerLimits::max_pending`].
        window: NonZeroUsize,
    },
    /// The grant names no open session. Unreachable while grants are only
    /// minted and consumed by their own controller; answered, not panicked.
    #[error("session is not open")]
    NotOpen,
}

/// A refused submission with its unconsumed payload.
pub struct SubmitRefusal<T> {
    reason: SubmitError,
    payload: T,
}

impl<T> SubmitRefusal<T> {
    /// Why it was refused.
    #[must_use]
    pub const fn reason(&self) -> SubmitError {
        self.reason
    }

    /// Takes back the payload.
    #[must_use]
    pub fn into_payload(self) -> T {
        self.payload
    }

    /// The reason and the payload.
    #[must_use]
    pub fn into_parts(self) -> (SubmitError, T) {
        (self.reason, self.payload)
    }
}

impl<T> fmt::Debug for SubmitRefusal<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SubmitRefusal")
            .field("reason", &self.reason)
            .finish_non_exhaustive()
    }
}

impl<T> fmt::Display for SubmitRefusal<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.reason, formatter)
    }
}

impl<T> core::error::Error for SubmitRefusal<T> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.reason)
    }
}

/// Why `take_seat` refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum SeatError {
    /// The seat is held. The holder, possibly the caller, is not disclosed.
    #[error("seat is held")]
    Held,
    /// The grant names no open session. Unreachable while grants are only
    /// minted and consumed by their own controller; answered, not panicked.
    #[error("session is not open")]
    NotOpen,
}

/// Why `close` refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum CloseError {
    /// The session holds this seat; return it first.
    #[error("session holds the {kind} seat")]
    HoldsSeat {
        /// The held seat.
        kind: SeatKind,
    },
}

/// A refused close with the grant handed back; the session is unchanged.
pub struct CloseRefusal<'brand> {
    reason: CloseError,
    grant: SessionGrant<'brand>,
}

impl<'brand> CloseRefusal<'brand> {
    /// Why it was refused.
    #[must_use]
    pub const fn reason(&self) -> CloseError {
        self.reason
    }

    /// Takes back the grant.
    #[must_use = "a dropped grant leaves its session open until the controller is dropped"]
    pub fn into_grant(self) -> SessionGrant<'brand> {
        self.grant
    }
}

impl fmt::Debug for CloseRefusal<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CloseRefusal")
            .field("reason", &self.reason)
            .field("grant", &self.grant)
            .finish()
    }
}

impl fmt::Display for CloseRefusal<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.reason, formatter)
    }
}

impl core::error::Error for CloseRefusal<'_> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.reason)
    }
}

/// A session that holds a population slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    Open,
    Draining,
}

/// One session's delivery state.
struct Session<T> {
    phase: Phase,
    /// The session's own FIFO buffer; its progress is the delivered frontier.
    buffer: FifoIdeal<T>,
    /// Buffered counters, mirroring `buffer`. Minerva keeps pre-delivery
    /// twins, so this index is what makes a retry idempotent.
    pending: BTreeSet<u64>,
    /// Admissions so far: the controller-owned clock behind each stamp.
    admissions: u64,
    /// Service turn: the least recent is served first among ready sessions.
    turn: u64,
}

impl<T> Session<T> {
    fn new(turn: u64) -> Self {
        Self {
            phase: Phase::Open,
            buffer: FifoIdeal::default(),
            pending: BTreeSet::new(),
            admissions: 0,
            turn,
        }
    }

    fn delivered(&self, id: SessionId) -> u64 {
        self.buffer.progress().get(id.station())
    }

    /// The next counter in sequence, when it is buffered.
    fn ready(&self, id: SessionId) -> Option<NonZeroU64> {
        let next = NonZeroU64::MIN.checked_add(self.delivered(id))?;
        self.pending.contains(&next.get()).then_some(next)
    }

    /// Buffered commands that release without a further admission: the
    /// gap-free run directly above the frontier.
    fn releasable(&self, id: SessionId) -> usize {
        let mut expected = self.delivered(id).checked_add(1);
        self.pending
            .iter()
            .take_while(|&&counter| {
                let next = expected == Some(counter);
                expected = expected.and_then(|value| value.checked_add(1));
                next
            })
            .count()
    }

    fn admit(
        &mut self,
        id: SessionId,
        counter: NonZeroU64,
        payload: T,
        limits: ControllerLimits,
    ) -> Result<Admission, SubmitRefusal<T>> {
        let delivered = self.delivered(id);
        let counter = counter.get();
        if counter <= delivered {
            return Ok(Admission::AlreadyReleased);
        }
        if self.pending.contains(&counter) {
            return Ok(Admission::AlreadyPending);
        }
        let beyond = SubmitError::BeyondWindow {
            window: limits.pending,
        };
        if counter - delivered > limits.window() {
            return Err(SubmitRefusal {
                reason: beyond,
                payload,
            });
        }
        let event = Event {
            stamp: Kairos::new(self.admissions, 0, id.station(), 0u16),
            deps: counter,
            payload,
        };
        // The window admits at most `max_pending` distinct counters, so the
        // bound cannot trip; a refusal would still hand the payload back.
        if let Err(full) = self.buffer.try_insert(event, limits.pending) {
            return Err(SubmitRefusal {
                reason: beyond,
                payload: full.event.payload,
            });
        }
        self.pending.insert(counter);
        // Only ties between simultaneously deliverable events read the stamp,
        // and a session has at most one, so saturation is harmless.
        self.admissions = self.admissions.saturating_add(1);
        Ok(Admission::Buffered)
    }

    fn status(&self, id: SessionId) -> SessionStatus {
        SessionStatus {
            id,
            phase: match self.phase {
                Phase::Open => SessionPhase::Open,
                Phase::Draining => SessionPhase::Draining,
            },
            pending: self.buffer.pending_len(),
            delivered: self.delivered(id),
        }
    }
}

/// Deterministic owner of concurrent sessions, their buffers, and the
/// exclusive seats.
///
/// Built only by [`scope`](Self::scope). Not [`Clone`]: a copy would share the
/// brand and double every grant.
pub struct SessionController<'brand, T> {
    limits: ControllerLimits,
    /// Open and draining sessions in identity order; retired ones are removed.
    sessions: BTreeMap<SessionId, Session<T>>,
    /// The next identity to mint; `None` once `u32::MAX` has been issued.
    next_id: Option<NonZeroU32>,
    /// The next service turn, handed out at open and at each release.
    next_turn: u64,
    seats: Seats,
    _brand: Brand<'brand>,
}

impl<T> SessionController<'_, T> {
    /// Runs `body` with a fresh controller whose grants and seats type-check
    /// only against it.
    pub fn scope<R>(
        limits: ControllerLimits,
        body: impl for<'brand> FnOnce(SessionController<'brand, T>) -> R,
    ) -> R {
        Self::scope_from(limits, Some(NonZeroU32::MIN), body)
    }

    /// `scope` with the identity mint positioned by the caller.
    fn scope_from<R>(
        limits: ControllerLimits,
        next_id: Option<NonZeroU32>,
        body: impl for<'brand> FnOnce(SessionController<'brand, T>) -> R,
    ) -> R {
        body(SessionController {
            limits,
            sessions: BTreeMap::new(),
            next_id,
            next_turn: 0,
            seats: Seats::default(),
            _brand: Brand::new(),
        })
    }
}

impl<'brand, T> SessionController<'brand, T> {
    /// The validated bounds.
    #[must_use]
    pub const fn limits(&self) -> ControllerLimits {
        self.limits
    }

    /// Sessions holding a population slot, open or draining.
    #[must_use]
    pub fn live_sessions(&self) -> usize {
        self.sessions.len()
    }

    /// Opens a session under a fresh identity.
    ///
    /// # Errors
    ///
    /// [`OpenError::IdentitiesExhausted`] once `u32::MAX` identities have been
    /// minted, checked first because it is permanent;
    /// [`OpenError::PopulationFull`] while every slot is held.
    pub fn open(&mut self) -> Result<SessionGrant<'brand>, OpenError> {
        let value = self.next_id.ok_or(OpenError::IdentitiesExhausted)?;
        if self.sessions.len() >= self.limits.sessions.get() {
            return Err(OpenError::PopulationFull {
                limit: self.limits.sessions,
            });
        }
        self.next_id = value.checked_add(1);
        let id = SessionId(value);
        let turn = self.take_turn();
        self.sessions.insert(id, Session::new(turn));
        Ok(SessionGrant {
            id,
            _brand: Brand::new(),
        })
    }

    /// Submits the command `(session, counter)` with an opaque payload.
    ///
    /// Out-of-order counters wait; release is strictly in counter order. The
    /// outcome depends only on this session's own history.
    ///
    /// # Errors
    ///
    /// [`SubmitError::BeyondWindow`] hands the payload back unchanged and
    /// leaves the controller unchanged.
    pub fn submit(
        &mut self,
        grant: &SessionGrant<'brand>,
        counter: NonZeroU64,
        payload: T,
    ) -> Result<Admission, SubmitRefusal<T>> {
        let limits = self.limits;
        match self.sessions.get_mut(&grant.id) {
            Some(session) if session.phase == Phase::Open => {
                session.admit(grant.id, counter, payload, limits)
            }
            _ => Err(SubmitRefusal {
                reason: SubmitError::NotOpen,
                payload,
            }),
        }
    }

    /// Releases the next command of the least recently served session that
    /// has one: round-robin, with a new session joining at the back.
    ///
    /// A served session moves behind every other, so while a session holds a
    /// deliverable command no other session is served twice before it, and it
    /// is served within N releases, N being the number of live sessions when
    /// it became deliverable, never more than
    /// [`max_sessions`](ControllerLimits::max_sessions). Returns `None` only
    /// when no session has a deliverable command. A draining session retires
    /// with the release of its last in-sequence command.
    #[must_use = "a released command is lost unless it is delivered"]
    pub fn release(&mut self) -> Option<Delivery<T>> {
        let id = self.next_ready()?;
        let turn = self.take_turn();
        let session = self.sessions.get_mut(&id)?;
        let counter = session.ready(id)?;
        let released = session.buffer.pop_ready_event()?;
        session.pending.remove(&counter.get());
        session.turn = turn;
        let retire = session.phase == Phase::Draining && session.ready(id).is_none();
        if retire {
            self.sessions.remove(&id);
        }
        Some(Delivery {
            session: id,
            counter,
            payload: released.into_payload(),
        })
    }

    /// Takes the seat of `kind` for this grant's session.
    ///
    /// # Errors
    ///
    /// [`SeatError::Held`] while any session, this one included, holds it.
    pub fn take_seat(
        &mut self,
        grant: &SessionGrant<'brand>,
        kind: SeatKind,
    ) -> Result<Seat<'brand>, SeatError> {
        if !self
            .sessions
            .get(&grant.id)
            .is_some_and(|session| session.phase == Phase::Open)
        {
            return Err(SeatError::NotOpen);
        }
        let slot = self.seats.slot_mut(kind);
        if slot.is_some() {
            return Err(SeatError::Held);
        }
        *slot = Some(grant.id);
        Ok(Seat {
            kind,
            holder: grant.id,
            _brand: Brand::new(),
        })
    }

    /// Returns a seat, consuming its token.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "the linear token is consumed on return"
    )]
    pub fn return_seat(&mut self, seat: Seat<'brand>) {
        let Seat { kind, holder, .. } = seat;
        let slot = self.seats.slot_mut(kind);
        if *slot == Some(holder) {
            *slot = None;
        }
    }

    /// Closes the session, consuming its grant. Admission stops at once and
    /// the identity is retired for good.
    ///
    /// The gap-free run of buffered commands above the delivered frontier
    /// still drains through [`release`](Self::release); commands stranded
    /// behind a gap can never become deliverable and are dropped when the
    /// session retires. At most `max_pending` commands outlive the close.
    ///
    /// # Errors
    ///
    /// [`CloseError::HoldsSeat`] hands the grant back and changes nothing.
    pub fn close(
        &mut self,
        grant: SessionGrant<'brand>,
    ) -> Result<CloseOutcome, CloseRefusal<'brand>> {
        if let Some(kind) = self.seats.held_by(grant.id) {
            return Err(CloseRefusal {
                reason: CloseError::HoldsSeat { kind },
                grant,
            });
        }
        let id = grant.id;
        let Some(session) = self.sessions.get_mut(&id) else {
            return Ok(CloseOutcome::Closed { discarded: 0 });
        };
        let releasable = session.releasable(id);
        let discarded = session.buffer.pending_len().saturating_sub(releasable);
        if releasable == 0 {
            self.sessions.remove(&id);
            return Ok(CloseOutcome::Closed { discarded });
        }
        session.phase = Phase::Draining;
        Ok(CloseOutcome::Draining {
            releasable,
            discarded,
        })
    }

    /// Counts for this grant's session.
    #[must_use]
    pub fn status(&self, grant: &SessionGrant<'brand>) -> SessionStatus {
        self.sessions.get(&grant.id).map_or(
            SessionStatus {
                id: grant.id,
                phase: SessionPhase::Closed,
                pending: 0,
                delivered: 0,
            },
            |session| session.status(grant.id),
        )
    }

    /// Counts for every live session, in identity order.
    pub fn sessions(&self) -> impl Iterator<Item = SessionStatus> {
        self.sessions
            .iter()
            .map(|(&id, session)| session.status(id))
    }

    /// The delivered frontier of the live sessions: each station's released
    /// count. Retired stations are omitted, so the vector stays bounded.
    #[must_use]
    pub fn delivered(&self) -> VersionVector {
        let mut frontier = VersionVector::new();
        for (&id, session) in &self.sessions {
            frontier.observe(id.station(), session.delivered(id));
        }
        frontier
    }

    /// The ready session with the earliest turn.
    fn next_ready(&self) -> Option<SessionId> {
        self.sessions
            .iter()
            .filter(|&(&id, session)| session.ready(id).is_some())
            .min_by_key(|&(&id, session)| (session.turn, id))
            .map(|(&id, _)| id)
    }

    /// Hands out the next turn, compacting live turns before `u64::MAX` so
    /// round-robin fairness never degrades into identity-order starvation.
    fn take_turn(&mut self) -> u64 {
        if self.next_turn == u64::MAX {
            self.compact_turns();
        }
        let turn = self.next_turn;
        self.next_turn += 1;
        turn
    }

    /// Renumbers live session turns densely (`0..live_count`) in their existing
    /// `(turn, id)` order. Bounded by [`ControllerLimits::MAX_SESSIONS`].
    fn compact_turns(&mut self) {
        let mut order: alloc::vec::Vec<(u64, SessionId)> = self
            .sessions
            .iter()
            .map(|(&id, session)| (session.turn, id))
            .collect();
        order.sort_unstable();
        for (dense, (_, id)) in order.into_iter().enumerate() {
            if let Some(session) = self.sessions.get_mut(&id) {
                session.turn = dense as u64;
            }
        }
        self.next_turn = self.sessions.len() as u64;
    }
}

impl<T> fmt::Debug for SessionController<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let draining = self
            .sessions
            .values()
            .filter(|session| session.phase == Phase::Draining)
            .count();
        formatter
            .debug_struct("SessionController")
            .field("limits", &self.limits)
            .field("open", &self.sessions.len().saturating_sub(draining))
            .field("draining", &draining)
            .field(
                "pending",
                &self
                    .sessions
                    .values()
                    .map(|session| session.buffer.pending_len())
                    .sum::<usize>(),
            )
            .field("seats_held", &self.seats.held())
            .field("next_id", &self.next_id)
            .finish_non_exhaustive()
    }
}
