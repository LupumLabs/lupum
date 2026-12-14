//! Schedule interpretation over modeled fleet state.

use core::array;

use proptest::test_runner::TestCaseError;

use crate::metis::VersionVector;

use super::{Fleet, MEMBERS, Message, Op, Payload};

impl Fleet {
    /// Runs the generated law and directed cases through identical semantics.
    pub(super) fn run(&mut self, ops: &[Op]) -> Result<(), TestCaseError> {
        for &op in ops {
            match op {
                Op::Grow { member, station } => {
                    // Own-station growth mints; foreign growth cannot outrun its owner.
                    let owner = usize::try_from(station).expect("stations index members");
                    if owner == member {
                        if self.emitted[member] == u64::MAX {
                            continue;
                        }
                        self.emitted[member] += 1;
                        self.floors[member].observe(station, self.emitted[member]);
                    } else if self.generations[member] == self.generations[owner] {
                        let next = (self.floors[member].get(station) + 1).min(self.emitted[owner]);
                        self.floors[member].observe(station, next);
                    }
                }
                Op::Gossip { member, of } => {
                    if member != of && self.generations[member] == self.generations[of] {
                        self.views[member][of] = self.views[member][of].merge(&self.floors[of]);
                    }
                }
                Op::Advertise { member } => {
                    let counter = self.emitted[member];
                    let advertised = self.watermark(member);
                    let message = Message {
                        generation: self.generations[member],
                        counter,
                        position: self.history[member].len(),
                        payload: Payload::Advertisement(advertised.clone()),
                    };
                    let position = message.position;
                    self.advertised_floor[member] =
                        self.advertised_floor[member].merge(&advertised);
                    self.history[member].push(message.clone());
                    self.hold(member, member, &advertised, counter);
                    let held = &mut self.absorbed[member][member];
                    *held = Some(held.map_or(position, |prior| prior.max(position)));
                    for to in (0..MEMBERS).filter(|&to| to != member) {
                        self.channels[member][to].push_back(message.clone());
                    }
                }
                Op::Declare { member } => self.declare(member)?,
                Op::Crash { member } => {
                    // Durable sender state survives; receiver-derived state and staging do not.
                    self.views[member] = array::from_fn(|_| VersionVector::new());
                    self.held[member] = array::from_fn(|_| None);
                    self.absorbed[member] = array::from_fn(|_| None);
                    for sender in &mut self.eligible[member] {
                        for verdict in sender.values_mut() {
                            *verdict = false;
                        }
                    }
                }
                Op::Deliver { to, from } => {
                    if let Some(message) = self.channels[from][to].pop_front() {
                        self.absorb(to, from, message)?;
                    }
                }
                Op::DeliverSkewed { to, from } => {
                    if let Some(message) = self.channels[from][to].remove(1) {
                        self.absorb(to, from, message)?;
                    }
                }
                Op::Seal { member } => {
                    // Lockstep skew and the generation ceiling guard coordinate rebirth.
                    let minimum = self.generations.iter().copied().min().unwrap_or(0);
                    if self.window[member]
                        && self.generations[member] == minimum
                        && self.generations[member] < u64::MAX
                    {
                        self.window[member] = false;
                        self.generations[member] += 1;
                        self.floors[member] = VersionVector::new();
                        self.views[member] = array::from_fn(|_| VersionVector::new());
                        self.emitted[member] = 0;
                        self.advertised_floor[member] = VersionVector::new();
                        self.held[member] = array::from_fn(|_| None);
                        self.absorbed[member] = array::from_fn(|_| None);
                        for from in 0..MEMBERS {
                            while let Some(message) = self.parked[member][from].pop_front() {
                                self.absorb(member, from, message)?;
                            }
                        }
                    }
                }
                Op::Replay { to, from, index } => {
                    // Historical redelivery is arbitrary; the absorb door must classify it.
                    if !self.history[from].is_empty() {
                        let message = self.history[from][index % self.history[from].len()].clone();
                        self.absorb(to, from, message)?;
                    }
                }
            }
        }
        Ok(())
    }
}
