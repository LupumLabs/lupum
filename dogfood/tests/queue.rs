//! All three modules at once. A bounded queue answers over a link that refuses calls and
//! repeats them, and a tasting holds it to a plain model at every step. A suite plants
//! bugs, to see that the tasting catches them. And the queue earns the place of the one
//! before it: the same answers for less work.
#![cfg(feature = "alloc")]

use dogfood::inspect::{Fault, Probe, Suite};
use dogfood::service::{Failure, Service, explore};
use dogfood::tasting::{Claim, Evidence, Tasting};
use dogfood::{Seed, Verdict};
use std::collections::VecDeque;
use std::num::{NonZeroU32, NonZeroU64};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bug {
    /// A repeated call is done again.
    DoneTwice,
    /// The queue takes one value more than it has room for.
    NoLimit,
    /// The first slot is not used again after the last.
    NeverWraps,
    /// A take moves all that is left, as the queue before did, and clears the rest.
    TidiesUp,
}

#[derive(Clone, Copy)]
enum Call {
    Put(u8),
    Take,
}

#[derive(Clone, Copy, PartialEq)]
enum Reply {
    /// Whether there was room.
    Put(bool),
    Taken(Option<u8>),
}

const ROOM: usize = 4;

/// What a queue is.
fn model(values: &mut VecDeque<u8>, call: Call) -> Reply {
    match call {
        Call::Put(value) => {
            let has_room = values.len() < ROOM;
            values.extend(has_room.then_some(value));
            Reply::Put(has_room)
        }
        Call::Take => Reply::Taken(values.pop_front()),
    }
}

/// The queue before: a take moves all that is left.
#[derive(Default)]
struct Shift {
    slots: [u8; ROOM],
    len: usize,
    moves: usize,
}

impl Shift {
    fn act(&mut self, call: Call) -> Reply {
        match call {
            Call::Put(value) => {
                let slot = self.slots.get_mut(self.len);
                let has_room = slot.map(|slot| *slot = value).is_some();
                self.len += usize::from(has_room);
                self.moves += usize::from(has_room);
                Reply::Put(has_room)
            }
            Call::Take if self.len == 0 => Reply::Taken(None),
            Call::Take => {
                let value = self.slots[0];
                let left = 1..self.len;
                self.moves += 1 + left.len();
                self.slots.copy_within(left, 0);
                self.len -= 1;
                Reply::Taken(Some(value))
            }
        }
    }
}

/// The new queue: a take moves one value, and the mark of the first slot.
struct Ring<'a> {
    probe: Option<&'a Probe<Bug>>,
    slots: [u8; ROOM],
    first: usize,
    len: usize,
    moves: usize,
    /// The number of the last call, and its reply.
    last: Option<(u32, Reply)>,
}

impl<'a> Ring<'a> {
    fn new(probe: Option<&'a Probe<Bug>>) -> Self {
        Self {
            probe,
            slots: [0; ROOM],
            first: 0,
            len: 0,
            moves: 0,
            last: None,
        }
    }

    fn is(&self, bug: Bug) -> bool {
        self.probe.is_some_and(|probe| probe.is(bug))
    }

    fn act(&mut self, call: Call) -> Reply {
        match call {
            Call::Put(_) if self.len >= ROOM && !self.is(Bug::NoLimit) => Reply::Put(false),
            Call::Put(value) => {
                self.slots[(self.first + self.len) % ROOM] = value;
                self.len += 1;
                self.moves += 1;
                Reply::Put(true)
            }
            Call::Take if self.len == 0 => Reply::Taken(None),
            Call::Take => {
                let value = self.slots[self.first];
                if self.first + 1 < ROOM {
                    self.first += 1;
                } else if !self.is(Bug::NeverWraps) {
                    self.first = 0;
                }
                self.len -= 1;
                self.moves += 2;
                if self.is(Bug::TidiesUp) {
                    self.moves += ROOM;
                }
                Reply::Taken(Some(value))
            }
        }
    }

    /// Answers a call that comes again from memory.
    fn answer(&mut self, number: u32, call: Call) -> Reply {
        match self.last {
            Some((last, reply)) if last == number && !self.is(Bug::DoneTwice) => reply,
            _ => {
                let reply = self.act(call);
                self.last = Some((number, reply));
                reply
            }
        }
    }
}

const CALLS: u32 = 24;

/// A put or a take, each as likely.
fn call(world: &mut Service, number: u32) -> Call {
    match world.pick(2) {
        0 => Call::Put(number as u8),
        _ => Call::Take,
    }
}

const WIRED: (&str, &str) = ("model", "ring");
const AS_WIRED: Claim = Claim::Same {
    pairs: NonZeroU64::new(10_000).unwrap(),
    skips: 2000,
};

/// The ring over the link, held to the model.
fn wired(probe: &Probe<Bug>) -> Verdict {
    let mut tasting = Tasting::new(WIRED);
    let survey: Result<_, Failure<u64>> = explore(Seed::new(1), 500, |world| {
        let (mut values, mut ring) = (VecDeque::new(), Ring::new(Some(probe)));
        for number in 0..CALLS {
            let call = call(world, number);
            match world.fault(2) {
                None => {}
                Some(0) => {
                    // Refused: no reply, and nothing to compare.
                    tasting.record(None);
                    continue;
                }
                // The reply is lost, so the call comes again.
                Some(_) => drop(ring.answer(number, call)),
            }
            tasting.agree(&model(&mut values, call), &ring.answer(number, call))?;
        }
        Ok(())
    });
    match survey {
        Ok(_) => tasting.finish().evaluate(&WIRED, AS_WIRED),
        failed => failed.into(),
    }
}

type Pair = (&'static str, &'static str);
const PAIR: Pair = ("shift", "ring");

/// Set before any run was seen, as were the seed and the claim.
const RUNS: u64 = 2000;

/// Both queues on the same calls: whether they answer alike, and which moves less.
fn side_by_side(runs: u64, probe: Option<&Probe<Bug>>) -> (Evidence<Pair>, Evidence<Pair>) {
    let (mut answers, mut costs) = (Tasting::new(PAIR), Tasting::new(PAIR));
    // A break is on the record of the answers.
    let _ = explore(Seed::new(3), runs, |world| {
        let (mut shift, mut ring) = (Shift::default(), Ring::new(probe));
        for number in 0..CALLS {
            let call = call(world, number);
            answers.agree(&shift.act(call), &ring.act(call))?;
        }
        costs.record(Some(shift.moves.cmp(&ring.moves)));
        Ok::<_, u64>(())
    });
    (answers.finish(), costs.finish())
}

const ALIKE: Claim = Claim::Same {
    pairs: NonZeroU64::new(RUNS * CALLS as u64).unwrap(),
    skips: 0,
};
/// Luck gets there once in 1024 times at most.
const CHEAPER: Claim = Claim::Better {
    bits: NonZeroU32::new(10).unwrap(),
};

/// The ring takes the place of the shift where it answers alike and costs less.
fn promoted(probe: &Probe<Bug>) -> Verdict {
    let (answers, costs) = side_by_side(RUNS, Some(probe));
    match answers.evaluate(&PAIR, ALIKE) {
        Verdict::Held => costs.evaluate(&PAIR, CHEAPER),
        verdict => verdict,
    }
}

/// Of three values a take moves all three, and the ring one and its mark.
#[test]
fn a_take_costs_what_it_moves() {
    let (mut shift, mut ring) = (Shift::default(), Ring::new(None));
    for value in 1..=3 {
        let _ = (shift.act(Call::Put(value)), ring.act(Call::Put(value)));
    }
    let _ = (shift.act(Call::Take), ring.act(Call::Take));
    assert_eq!((shift.moves, ring.moves), (3 + 3, 3 + 2));
    // The slots past the end are left alone.
    assert_eq!((shift.slots, shift.len), ([2, 3, 3, 0], 2));
}

#[test]
fn the_ring_is_a_queue_and_earns_its_place_and_no_bug_does() {
    let report = Suite::new()
        .check("the ring is a queue", wired)
        .check("the ring earns its place", promoted)
        .run(&[
            Fault::new(Bug::DoneTwice, "the ring is a queue"),
            Fault::new(Bug::NoLimit, "the ring is a queue"),
            Fault::new(Bug::NeverWraps, "the ring is a queue"),
            Fault::new(Bug::TidiesUp, "the ring earns its place"),
        ]);
    assert_eq!(report.verdict(), Verdict::Held, "{report}");
}

/// An empty queue has little to move, so on an even mix of calls the ring wins only about 65
/// of 100 runs that differ. 18 runs cannot make 10 bits, whatever comes of them.
#[test]
fn a_small_gain_earns_its_place_in_time() {
    for (runs, verdict) in [(18, Verdict::Undecided), (RUNS, Verdict::Held)] {
        let (answers, costs) = side_by_side(runs, None);
        let calls = runs * u64::from(CALLS);
        assert_eq!((answers.same(), answers.first_worse()), (calls, None));
        assert_eq!(costs.evaluate(&PAIR, CHEAPER), verdict, "{costs:?}");
        let later = ("shift", "ring 2");
        assert_eq!(costs.evaluate(&later, CHEAPER), Verdict::Undecided);
    }
}
