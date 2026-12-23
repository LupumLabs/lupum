use super::*;
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use proptest::prelude::*;

const PASTEBOARD: SeatKind = SeatKind::Pasteboard;

fn limits(sessions: usize, pending: usize) -> ControllerLimits {
    ControllerLimits::new(
        NonZeroUsize::new(sessions).unwrap(),
        NonZeroUsize::new(pending).unwrap(),
    )
    .unwrap()
}

fn counter(value: u64) -> NonZeroU64 {
    NonZeroU64::new(value).unwrap()
}

fn drain<T>(controller: &mut SessionController<'_, T>) -> Vec<(SessionId, u64, T)> {
    core::iter::from_fn(|| controller.release())
        .map(|delivery| {
            let (session, counter) = (delivery.session(), delivery.dot().counter());
            (session, counter, delivery.into_payload())
        })
        .collect()
}

#[test]
fn limits_are_validated_against_their_ceilings() {
    let top = ControllerLimits::new(
        ControllerLimits::MAX_SESSIONS,
        ControllerLimits::MAX_PENDING,
    );
    assert!(top.is_ok());
    let above = ControllerLimits::MAX_SESSIONS.saturating_add(1);
    assert_eq!(
        ControllerLimits::new(above, NonZeroUsize::MIN),
        Err(LimitsError::SessionsAboveCeiling)
    );
    let above = ControllerLimits::MAX_PENDING.saturating_add(1);
    assert_eq!(
        ControllerLimits::new(NonZeroUsize::MIN, above),
        Err(LimitsError::PendingAboveCeiling)
    );
}

#[test]
fn out_of_order_submissions_release_in_counter_order() {
    SessionController::scope(limits(1, 4), |mut controller| {
        let grant = controller.open().unwrap();
        for value in [3, 4, 1, 2] {
            let admission = controller.submit(&grant, counter(value), value * 10);
            assert_eq!(admission.unwrap(), Admission::Buffered);
        }
        let id = grant.id();
        let released = drain(&mut controller);
        let expected: Vec<_> = (1..=4).map(|value| (id, value, value * 10)).collect();
        assert_eq!(released, expected);
        assert_eq!(controller.status(&grant).delivered(), 4);
        assert_eq!(controller.delivered().get(id.station()), 4);
    });
}

#[test]
fn a_waiting_command_is_not_released_across_a_gap() {
    SessionController::scope(limits(1, 3), |mut controller| {
        let grant = controller.open().unwrap();
        controller.submit(&grant, counter(2), 'b').unwrap();
        assert!(controller.release().is_none());
        controller.submit(&grant, counter(1), 'a').unwrap();
        let payloads: Vec<_> = drain(&mut controller)
            .into_iter()
            .map(|(.., p)| p)
            .collect();
        assert_eq!(payloads, ['a', 'b']);
    });
}

#[test]
fn retrying_a_pending_or_released_dot_changes_nothing() {
    SessionController::scope(limits(1, 2), |mut controller| {
        let grant = controller.open().unwrap();
        assert_eq!(
            controller.submit(&grant, counter(1), "first").unwrap(),
            Admission::Buffered
        );
        let before = controller.status(&grant);
        assert_eq!(
            controller.submit(&grant, counter(1), "retry").unwrap(),
            Admission::AlreadyPending
        );
        assert_eq!(controller.status(&grant), before);
        assert_eq!(controller.release().unwrap().into_payload(), "first");
        let before = controller.status(&grant);
        assert_eq!(
            controller.submit(&grant, counter(1), "replay").unwrap(),
            Admission::AlreadyReleased
        );
        assert_eq!(controller.status(&grant), before);
        assert!(controller.release().is_none());
    });
}

#[test]
fn a_refusal_beyond_the_window_hands_the_payload_back_and_changes_nothing() {
    SessionController::scope(limits(1, 2), |mut controller| {
        let grant = controller.open().unwrap();
        let window = SubmitError::BeyondWindow {
            window: NonZeroUsize::new(2).unwrap(),
        };
        let refusal = controller.submit(&grant, counter(3), 30).unwrap_err();
        assert_eq!(refusal.into_parts(), (window, 30));
        assert_eq!(controller.status(&grant).pending(), 0);
        controller.submit(&grant, counter(1), 10).unwrap();
        controller.submit(&grant, counter(2), 20).unwrap();
        let before = controller.status(&grant);
        let refusal = controller.submit(&grant, counter(3), 30).unwrap_err();
        assert_eq!(refusal.reason(), window);
        assert_eq!(refusal.into_payload(), 30);
        assert_eq!(controller.status(&grant), before);
        let far = controller.submit(&grant, NonZeroU64::MAX, 99).unwrap_err();
        assert_eq!(far.into_parts(), (window, 99));
        assert_eq!(controller.release().unwrap().into_payload(), 10);
        assert_eq!(
            controller.submit(&grant, counter(3), 30).unwrap(),
            Admission::Buffered
        );
    });
}

#[test]
fn population_is_bounded_and_identities_are_never_reissued() {
    SessionController::<()>::scope(limits(2, 1), |mut controller| {
        let first = controller.open().unwrap();
        let second = controller.open().unwrap();
        assert_eq!(
            controller.open().unwrap_err(),
            OpenError::PopulationFull {
                limit: NonZeroUsize::new(2).unwrap()
            }
        );
        let retired = first.id();
        assert_eq!(
            controller.close(first).unwrap(),
            CloseOutcome::Closed { discarded: 0 }
        );
        let third = controller.open().unwrap();
        assert!(third.id() > second.id());
        assert_ne!(third.id(), retired);
        assert_eq!(controller.live_sessions(), 2);
    });
}

#[test]
fn identity_exhaustion_is_a_refusal_not_a_wrap() {
    let last = NonZeroU32::new(u32::MAX);
    SessionController::<()>::scope_from(limits(4, 1), last, |mut controller| {
        let grant = controller.open().unwrap();
        assert_eq!(grant.id().station(), u32::MAX);
        let _ = controller.close(grant).unwrap();
        assert_eq!(
            controller.open().unwrap_err(),
            OpenError::IdentitiesExhausted
        );
        assert_eq!(controller.live_sessions(), 0);
    });
}

#[test]
fn the_seat_is_exclusive_undisclosed_and_blocks_its_holders_close() {
    SessionController::<()>::scope(limits(2, 1), |mut controller| {
        let holder = controller.open().unwrap();
        let other = controller.open().unwrap();
        let seat = controller.take_seat(&holder, PASTEBOARD).unwrap();
        assert_eq!((seat.kind(), seat.holder()), (PASTEBOARD, holder.id()));
        assert_eq!(
            controller.take_seat(&other, PASTEBOARD).unwrap_err(),
            SeatError::Held
        );
        assert_eq!(
            controller.take_seat(&holder, PASTEBOARD).unwrap_err(),
            SeatError::Held
        );
        let refusal = controller.close(holder).unwrap_err();
        assert_eq!(refusal.reason(), CloseError::HoldsSeat { kind: PASTEBOARD });
        let holder = refusal.into_grant();
        assert_eq!(controller.status(&holder).phase(), SessionPhase::Open);
        controller.return_seat(seat);
        let seat = controller.take_seat(&other, PASTEBOARD).unwrap();
        assert!(controller.close(holder).is_ok());
        controller.return_seat(seat);
        assert!(controller.close(other).is_ok());
    });
}

#[test]
fn a_dropped_seat_stays_held_fail_closed() {
    SessionController::<()>::scope(limits(2, 1), |mut controller| {
        let holder = controller.open().unwrap();
        let other = controller.open().unwrap();
        drop(controller.take_seat(&holder, PASTEBOARD).unwrap());
        assert_eq!(
            controller.take_seat(&other, PASTEBOARD).unwrap_err(),
            SeatError::Held
        );
        assert!(controller.close(holder).is_err());
        assert!(controller.close(other).is_ok());
    });
}

#[test]
fn close_drains_the_in_sequence_run_and_drops_what_is_stranded() {
    SessionController::scope(limits(2, 4), |mut controller| {
        let closing = controller.open().unwrap();
        for value in [1, 2, 4] {
            controller.submit(&closing, counter(value), value).unwrap();
        }
        let id = closing.id();
        assert_eq!(
            controller.close(closing).unwrap(),
            CloseOutcome::Draining {
                releasable: 2,
                discarded: 1
            }
        );
        let status = controller.sessions().next().unwrap();
        assert_eq!((status.id(), status.phase()), (id, SessionPhase::Draining));
        assert_eq!(controller.live_sessions(), 1);
        assert_eq!(drain(&mut controller), [(id, 1, 1), (id, 2, 2)]);
        assert_eq!(controller.live_sessions(), 0);
        assert_eq!(controller.delivered(), VersionVector::new());
    });
}

#[test]
fn close_with_nothing_releasable_retires_at_once() {
    SessionController::scope(limits(1, 2), |mut controller| {
        let grant = controller.open().unwrap();
        controller.submit(&grant, counter(2), ()).unwrap();
        assert_eq!(
            controller.close(grant).unwrap(),
            CloseOutcome::Closed { discarded: 1 }
        );
        assert_eq!(controller.live_sessions(), 0);
        assert!(controller.open().is_ok());
    });
}

#[test]
fn round_robin_fairness_survives_turn_counter_compaction() {
    SessionController::scope(limits(3, 4), |mut controller| {
        controller.next_turn = u64::MAX - 1;
        let a = controller.open().unwrap();
        let b = controller.open().unwrap();
        let c = controller.open().unwrap();

        for value in 1..=4 {
            controller.submit(&a, counter(value), ('a', value)).unwrap();
            controller.submit(&b, counter(value), ('b', value)).unwrap();
            controller.submit(&c, counter(value), ('c', value)).unwrap();
        }

        let order: Vec<_> = drain(&mut controller)
            .into_iter()
            .map(|(id, _, payload)| (id, payload))
            .collect();
        assert_eq!(
            order,
            vec![
                (a.id(), ('a', 1)),
                (b.id(), ('b', 1)),
                (c.id(), ('c', 1)),
                (a.id(), ('a', 2)),
                (b.id(), ('b', 2)),
                (c.id(), ('c', 2)),
                (a.id(), ('a', 3)),
                (b.id(), ('b', 3)),
                (c.id(), ('c', 3)),
                (a.id(), ('a', 4)),
                (b.id(), ('b', 4)),
                (c.id(), ('c', 4)),
            ]
        );
    });
}

#[test]
fn release_is_round_robin_across_ready_sessions() {
    SessionController::scope(limits(4, 3), |mut controller| {
        let grants: Vec<_> = (0..3).map(|_| controller.open().unwrap()).collect();
        for grant in &grants {
            for value in 1..=3 {
                controller.submit(grant, counter(value), ()).unwrap();
            }
        }
        let order: Vec<_> = drain(&mut controller)
            .into_iter()
            .map(|(id, counter, ())| (id.station(), counter))
            .collect();
        let expected: Vec<_> = (1..=3)
            .flat_map(|counter| (1..=3).map(move |station| (station, counter)))
            .collect();
        assert_eq!(order, expected);
    });
}

#[test]
fn unreachable_session_states_answer_instead_of_panicking() {
    SessionController::scope(limits(1, 1), |mut controller| {
        let grant = controller.open().unwrap();
        controller.sessions.remove(&grant.id());
        let refusal = controller.submit(&grant, counter(1), 7).unwrap_err();
        assert_eq!(refusal.into_parts(), (SubmitError::NotOpen, 7));
        assert_eq!(
            controller.take_seat(&grant, PASTEBOARD).unwrap_err(),
            SeatError::NotOpen
        );
        assert_eq!(controller.status(&grant).phase(), SessionPhase::Closed);
        assert_eq!(
            controller.close(grant).unwrap(),
            CloseOutcome::Closed { discarded: 0 }
        );
    });
}

#[test]
fn debug_output_never_prints_payloads() {
    const SECRET: &str = "hunter2-pasteboard-secret";
    SessionController::<String>::scope(limits(2, 1), |mut controller| {
        let grant = controller.open().unwrap();
        controller
            .submit(&grant, counter(1), SECRET.into())
            .unwrap();
        let refused = controller
            .submit(&grant, counter(2), SECRET.into())
            .unwrap_err();
        let seat = controller.take_seat(&grant, PASTEBOARD).unwrap();
        let refusal = controller.close(grant).unwrap_err();
        let mut rendered = vec![
            format!("{controller:?}"),
            format!("{refused:?}"),
            format!("{refused}"),
            format!("{seat:?}"),
            format!("{refusal:?} {refusal}"),
            format!("{:?}", controller.sessions().collect::<Vec<_>>()),
        ];
        let delivery = controller.release().unwrap();
        rendered.push(format!("{delivery:?}"));
        for text in &rendered {
            assert!(!text.contains("hunter2"), "{text}");
        }
        assert!(rendered[0].contains("pending: 1"), "{}", rendered[0]);
        assert_eq!(refused.into_payload(), SECRET);
        assert_eq!(delivery.into_payload(), SECRET);
    });
}

/// One step of the bounded model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Op {
    Open,
    Close(usize),
    Submit(usize, u64),
    Release,
    Take(usize),
    Return,
}

/// The reference view of one live session.
#[derive(Debug)]
struct Expected {
    phase: SessionPhase,
    delivered: u64,
    /// Buffered counter to its first admitted payload.
    pending: BTreeMap<u64, u64>,
}

impl Expected {
    fn ready(&self) -> bool {
        self.pending.contains_key(&(self.delivered + 1))
    }

    fn releasable(&self) -> usize {
        self.pending
            .keys()
            .zip(self.delivered + 1..)
            .take_while(|&(&buffered, next)| buffered == next)
            .count()
    }
}

/// Releases a ready session has waited through, who was served meanwhile, and
/// the live population when its wait began.
struct Wait {
    releases: usize,
    served: BTreeSet<SessionId>,
    bound: usize,
}

/// Drives a controller and checks every step against a reference observer.
struct Harness<'brand> {
    controller: SessionController<'brand, u64>,
    slots: usize,
    counters: u64,
    grants: Vec<Option<SessionGrant<'brand>>>,
    seat: Option<Seat<'brand>>,
    expected: BTreeMap<SessionId, Expected>,
    minted: Vec<SessionId>,
    /// Service order as a queue: served sessions and new sessions go last.
    rotation: Vec<SessionId>,
    waits: BTreeMap<SessionId, Wait>,
    step: u64,
}

impl<'brand> Harness<'brand> {
    fn new(controller: SessionController<'brand, u64>, slots: usize, counters: u64) -> Self {
        Self {
            controller,
            slots,
            counters,
            grants: Vec::new(),
            seat: None,
            expected: BTreeMap::new(),
            minted: Vec::new(),
            rotation: Vec::new(),
            waits: BTreeMap::new(),
            step: 0,
        }
    }

    fn enabled(&self) -> Vec<Op> {
        let mut ops = Vec::new();
        if self.grants.len() < self.slots {
            ops.push(Op::Open);
        }
        for (slot, grant) in self.grants.iter().enumerate() {
            if grant.is_some() {
                ops.push(Op::Close(slot));
                ops.extend((1..=self.counters).map(|value| Op::Submit(slot, value)));
                ops.push(Op::Take(slot));
            }
        }
        ops.push(Op::Release);
        if self.seat.is_some() {
            ops.push(Op::Return);
        }
        ops
    }

    fn apply(&mut self, op: Op) {
        self.step += 1;
        match op {
            Op::Open => self.open(),
            Op::Close(slot) => self.close(slot),
            Op::Submit(slot, value) => self.submit(slot, value),
            Op::Release => self.release(),
            Op::Take(slot) => self.take(slot),
            Op::Return => self.controller.return_seat(self.seat.take().unwrap()),
        }
        self.check();
    }

    fn open(&mut self) {
        let live = self.expected.len();
        match self.controller.open() {
            Ok(grant) => {
                assert!(live < self.controller.limits().max_sessions().get());
                let id = grant.id();
                assert!(self.minted.last().is_none_or(|&last| id > last));
                self.minted.push(id);
                self.rotation.push(id);
                self.expected.insert(
                    id,
                    Expected {
                        phase: SessionPhase::Open,
                        delivered: 0,
                        pending: BTreeMap::new(),
                    },
                );
                self.grants.push(Some(grant));
            }
            Err(error) => {
                let limit = self.controller.limits().max_sessions();
                assert_eq!(error, OpenError::PopulationFull { limit });
                assert_eq!(live, limit.get());
                self.grants.push(None);
            }
        }
    }

    fn close(&mut self, slot: usize) {
        let grant = self.grants[slot].take().unwrap();
        let id = grant.id();
        let before = self.controller.status(&grant);
        let holds = self.seat.as_ref().is_some_and(|seat| seat.holder() == id);
        match self.controller.close(grant) {
            Err(refusal) => {
                assert!(holds);
                assert_eq!(refusal.reason(), CloseError::HoldsSeat { kind: PASTEBOARD });
                let grant = refusal.into_grant();
                assert_eq!(self.controller.status(&grant), before);
                self.grants[slot] = Some(grant);
            }
            Ok(outcome) => {
                assert!(!holds);
                let expected = self.expected.get_mut(&id).unwrap();
                let releasable = expected.releasable();
                let discarded = expected.pending.len() - releasable;
                if releasable == 0 {
                    assert_eq!(outcome, CloseOutcome::Closed { discarded });
                    self.expected.remove(&id);
                    self.rotation.retain(|&live| live != id);
                } else {
                    let draining = CloseOutcome::Draining {
                        releasable,
                        discarded,
                    };
                    assert_eq!(outcome, draining);
                    expected.phase = SessionPhase::Draining;
                }
            }
        }
    }

    fn submit(&mut self, slot: usize, value: u64) {
        let grant = self.grants[slot].as_ref().unwrap();
        let window = self.controller.limits().max_pending();
        let expected = self.expected.get_mut(&grant.id()).unwrap();
        let outcome = self
            .controller
            .submit(grant, counter(value), self.step)
            .map_err(SubmitRefusal::into_parts);
        let predicted = if value <= expected.delivered {
            Ok(Admission::AlreadyReleased)
        } else if expected.pending.contains_key(&value) {
            Ok(Admission::AlreadyPending)
        } else if value - expected.delivered > window.get() as u64 {
            Err((SubmitError::BeyondWindow { window }, self.step))
        } else {
            expected.pending.insert(value, self.step);
            Ok(Admission::Buffered)
        };
        assert_eq!(outcome, predicted);
    }

    fn release(&mut self) {
        let ready: Vec<SessionId> = self
            .rotation
            .iter()
            .copied()
            .filter(|id| self.expected[id].ready())
            .collect();
        let live = self.expected.len();
        self.waits.retain(|waiting, _| ready.contains(waiting));
        for &waiting in &ready {
            self.waits.entry(waiting).or_insert_with(|| Wait {
                releases: 0,
                served: BTreeSet::new(),
                bound: live,
            });
        }
        let Some(delivery) = self.controller.release() else {
            assert_eq!(ready, []);
            return;
        };
        let id = delivery.session();
        assert_eq!(Some(&id), ready.first());
        let expected = self.expected.get_mut(&id).unwrap();
        let next = expected.delivered + 1;
        assert_eq!(delivery.dot(), Dot::new(id.station(), counter(next)));
        assert_eq!(expected.pending.remove(&next), Some(*delivery.payload()));
        expected.delivered = next;
        self.rotation.retain(|&live| live != id);
        if expected.phase == SessionPhase::Draining && !expected.ready() {
            self.expected.remove(&id);
        } else {
            self.rotation.push(id);
        }
        self.waits.remove(&id);
        for (waiting, wait) in &mut self.waits {
            wait.releases += 1;
            assert!(
                wait.served.insert(id),
                "served twice while {waiting:?} waited"
            );
            assert!(wait.releases < wait.bound, "fairness bound broken");
        }
    }

    fn take(&mut self, slot: usize) {
        let grant = self.grants[slot].as_ref().unwrap();
        match self.controller.take_seat(grant, PASTEBOARD) {
            Ok(seat) => {
                assert!(self.seat.is_none());
                assert_eq!((seat.kind(), seat.holder()), (PASTEBOARD, grant.id()));
                self.seat = Some(seat);
            }
            Err(error) => {
                assert_eq!(error, SeatError::Held);
                assert!(self.seat.is_some());
            }
        }
    }

    fn check(&self) {
        let limits = self.controller.limits();
        let live = &self.controller.sessions;
        assert!(live.len() <= limits.max_sessions().get());
        assert_eq!(live.len(), self.expected.len());
        let statuses: Vec<_> = self.controller.sessions().collect();
        let frontier = self.controller.delivered();
        assert_eq!(
            frontier.iter().count(),
            self.expected.values().filter(|e| e.delivered > 0).count()
        );
        for (status, (&id, expected)) in statuses.iter().zip(&self.expected) {
            let session = &live[&id];
            assert_eq!(status.id(), id);
            assert_eq!(status.phase(), expected.phase);
            assert_eq!(status.delivered(), expected.delivered);
            assert_eq!(frontier.get(id.station()), expected.delivered);
            assert_eq!(status.pending(), expected.pending.len());
            assert!(status.pending() <= limits.max_pending().get());
            assert!(session.pending.iter().eq(expected.pending.keys()));
            assert_eq!(session.pending.len(), session.buffer.pending_len());
            if status.pending() == limits.max_pending().get() {
                assert!(
                    expected.ready(),
                    "a full session must hold its next command"
                );
            }
            if expected.phase == SessionPhase::Draining {
                assert!(
                    expected.ready(),
                    "a draining session retires when it runs dry"
                );
            }
        }
        for grant in self.grants.iter().flatten() {
            let status = self.controller.status(grant);
            assert_eq!(status.phase(), SessionPhase::Open);
            assert!(statuses.contains(&status));
        }
        let holder = self.seat.as_ref().map(Seat::holder);
        assert_eq!(self.controller.seats.pasteboard, holder);
        assert!(holder.is_none_or(|id| self.expected.contains_key(&id)));
        assert!(live.keys().all(|id| self.minted.contains(id)));
        let mut turns: Vec<_> = live
            .iter()
            .map(|(&id, session)| (session.turn, id))
            .collect();
        turns.sort_unstable();
        assert!(
            turns
                .iter()
                .map(|&(_, id)| id)
                .eq(self.rotation.iter().copied())
        );
    }
}

fn replay(limits: ControllerLimits, slots: usize, counters: u64, ops: &[Op]) -> Vec<Op> {
    SessionController::scope(limits, |controller| {
        let mut harness = Harness::new(controller, slots, counters);
        for &op in ops {
            harness.apply(op);
        }
        harness.enabled()
    })
}

fn explore(limits: ControllerLimits, counters: u64, prefix: &mut Vec<Op>, depth: usize) -> usize {
    let enabled = replay(limits, 3, counters, prefix);
    if depth == 0 {
        return 1;
    }
    let mut visited = 1;
    for op in enabled {
        prefix.push(op);
        visited += explore(limits, counters, prefix, depth - 1);
        prefix.pop();
    }
    visited
}

#[test]
fn every_bounded_operation_sequence_keeps_the_invariants() {
    // Three opens against two or three slots reach population refusal,
    // identity retirement, window refusal, retry, drain, seat contention, and
    // contended release. Random walks below go deeper.
    let visited = explore(limits(2, 2), 3, &mut Vec::new(), 6);
    assert!(visited > 40_000, "{visited}");
    let visited = explore(limits(3, 1), 2, &mut Vec::new(), 6);
    assert!(visited > 20_000, "{visited}");
}

/// One interleaved step over three session slots; slot 0 is the observed session.
#[derive(Clone, Copy, Debug)]
enum Step {
    Submit(usize, u64),
    Close(usize),
    Reopen(usize),
    Release,
}

fn step() -> impl Strategy<Value = Step> {
    prop_oneof![
        4 => (0..3usize, 1..=6u64).prop_map(|(slot, value)| Step::Submit(slot, value)),
        1 => (0..3usize).prop_map(Step::Close),
        1 => (1..3usize).prop_map(Step::Reopen),
        3 => Just(Step::Release),
    ]
}

/// What the observed session sees, identity aside.
#[derive(Debug, Eq, PartialEq)]
enum Seen {
    Submitted {
        value: u64,
        payload: u64,
        outcome: Result<Admission, (SubmitError, u64)>,
    },
    Closed(CloseOutcome),
    Released {
        value: u64,
        payload: u64,
    },
    Nothing,
    State(Option<(SessionPhase, usize, u64)>),
}

fn observe(controller: &SessionController<'_, u64>, id: SessionId) -> Seen {
    Seen::State(
        controller
            .sessions()
            .find(|status| status.id() == id)
            .map(|status| (status.phase(), status.pending(), status.delivered())),
    )
}

fn release_into(
    controller: &mut SessionController<'_, u64>,
    id: SessionId,
    trace: &mut Vec<Seen>,
) -> bool {
    let Some(delivery) = controller.release() else {
        return false;
    };
    if delivery.session() == id {
        let value = delivery.dot().counter();
        trace.push(Seen::Released {
            value,
            payload: delivery.into_payload(),
        });
        trace.push(observe(controller, id));
    }
    true
}

const OBSERVED: ControllerLimits = match ControllerLimits::new(
    NonZeroUsize::new(64).unwrap(),
    NonZeroUsize::new(3).unwrap(),
) {
    Ok(limits) => limits,
    Err(_) => panic!("fixture limits are valid"),
};

fn interleaved(steps: &[Step]) -> Vec<Seen> {
    SessionController::scope(OBSERVED, |mut controller| {
        let observed = controller.open().unwrap();
        let id = observed.id();
        let mut grants = [Some(observed), None, None];
        let mut trace = Vec::new();
        for (payload, &step) in (0..).zip(steps) {
            match step {
                Step::Submit(slot, value) => {
                    let Some(grant) = &grants[slot] else { continue };
                    let outcome = controller
                        .submit(grant, counter(value), payload)
                        .map_err(SubmitRefusal::into_parts);
                    if slot == 0 {
                        trace.push(Seen::Submitted {
                            value,
                            payload,
                            outcome,
                        });
                        trace.push(observe(&controller, id));
                    }
                }
                Step::Close(slot) => {
                    let Some(grant) = grants[slot].take() else {
                        continue;
                    };
                    let outcome = controller.close(grant).unwrap();
                    if slot == 0 {
                        trace.push(Seen::Closed(outcome));
                        trace.push(observe(&controller, id));
                    }
                }
                Step::Reopen(slot) => {
                    if grants[slot].is_none() {
                        grants[slot] = Some(controller.open().unwrap());
                    }
                }
                Step::Release => {
                    release_into(&mut controller, id, &mut trace);
                }
            }
        }
        while release_into(&mut controller, id, &mut trace) {}
        trace
    })
}

fn alone(trace: &[Seen]) -> Vec<Seen> {
    SessionController::scope(OBSERVED, |mut controller| {
        let mut grant = Some(controller.open().unwrap());
        let id = grant.as_ref().unwrap().id();
        let mut replayed = Vec::new();
        for seen in trace {
            let seen = match *seen {
                Seen::Submitted { value, payload, .. } => Seen::Submitted {
                    value,
                    payload,
                    outcome: controller
                        .submit(grant.as_ref().unwrap(), counter(value), payload)
                        .map_err(SubmitRefusal::into_parts),
                },
                Seen::Closed(_) => Seen::Closed(controller.close(grant.take().unwrap()).unwrap()),
                Seen::Released { .. } => match controller.release() {
                    Some(delivery) if delivery.session() == id => Seen::Released {
                        value: delivery.dot().counter(),
                        payload: delivery.into_payload(),
                    },
                    _ => Seen::Nothing,
                },
                Seen::Nothing | Seen::State(_) => observe(&controller, id),
            };
            replayed.push(seen);
        }
        assert!(controller.release().is_none());
        replayed
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn a_session_observes_only_its_own_history(steps in prop::collection::vec(step(), 0..48)) {
        let trace = interleaved(&steps);
        prop_assert_eq!(alone(&trace), trace);
    }

    #[test]
    fn random_walks_keep_the_invariants(choices in prop::collection::vec(any::<u16>(), 0..80)) {
        SessionController::scope(limits(4, 3), |controller| {
            let mut harness = Harness::new(controller, 8, 5);
            for choice in choices {
                let enabled = harness.enabled();
                harness.apply(enabled[usize::from(choice) % enabled.len()]);
            }
        });
    }
}

#[test]
fn a_refused_open_mints_no_identity() {
    SessionController::<()>::scope(limits(1, 1), |mut controller| {
        let first = controller.open().unwrap();
        let minted = first.id().station();
        assert_eq!(
            controller.open().unwrap_err(),
            OpenError::PopulationFull {
                limit: NonZeroUsize::MIN
            }
        );
        let _ = controller.close(first).unwrap();
        let next = controller.open().unwrap();
        assert_eq!(next.id().station(), minted + 1);
    });
}
