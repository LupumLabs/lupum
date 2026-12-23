//! A small fleet driven by generated operations, beside a plain model of what it should hold.
#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU32;

use fora::{
    Address, Board, Delta, Draft, Frame, Journal, Label, Limit, Limits, Message, MessageId, Query,
    Refusal, Reply, RestoreError, Station, Subject, ThreadId, Topic,
};
use proptest::prelude::*;

pub const NOW: u64 = 1_000;

pub fn station(id: u32, limits: Limits) -> Station {
    Station::new(NonZeroU32::new(id).unwrap(), limits).unwrap()
}

pub fn address(raw: &str) -> Address {
    Address::new(raw).unwrap()
}

pub fn label(raw: &str) -> Label {
    Label::new(raw).unwrap()
}

pub fn topic(raw: &str) -> Topic {
    Topic::new(raw).unwrap()
}

pub fn draft(to: &str, body: &[u8]) -> Draft {
    Draft {
        to: address(to),
        from: address("tester"),
        topic: topic("t"),
        reply: None,
        body: body.to_vec(),
    }
}

pub fn decode(bytes: &[u8], limits: &Limits) -> Delta {
    let Frame::Delta(delta) = Frame::decode(bytes, limits).unwrap() else {
        panic!("expected a delta");
    };
    delta
}

/// These bytes as a journal frames them, written out apart from the crate.
pub fn framed(frame: &[u8]) -> Vec<u8> {
    let sum = frame.iter().fold(0xcbf2_9ce4_8422_2325_u64, |sum, &byte| {
        (sum ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    let length = frame.len() as u64;
    let head = [length, !length, sum].map(u64::to_be_bytes);
    [head.as_flattened(), frame].concat()
}

/// Recovers from `snapshot` and the journal these entries make.
pub fn replay(
    id: NonZeroU32,
    limits: Limits,
    snapshot: &[u8],
    entries: &[impl AsRef<[u8]>],
) -> Result<Station, RestoreError> {
    let bytes: Vec<u8> = entries.iter().flat_map(AsRef::as_ref).copied().collect();
    Station::recover(id, limits, snapshot, &Journal::read(&bytes)?)
}

/// `to` beacons, `from` answers, `to` absorbs every frame.
pub fn repair(to: &mut Station, from: &Station) {
    let limits = *to.board().limits();
    let bytes = to.board().beacon().encode();
    assert!(bytes.len() <= limits.max_frame_bytes);
    let Frame::Beacon(beacon) = Frame::decode(&bytes, &limits).unwrap() else {
        panic!("expected a beacon");
    };
    for frame in from.board().owed(&beacon).frames(&limits) {
        assert!(frame.len() <= limits.max_frame_bytes);
        let _ = to.absorb(NOW, &decode(&frame, &limits)).unwrap();
    }
}

/// Everything replicas must agree on. The horizon is local: a replica may never see the stamp
/// of a message its peers retired first. So is the print, which covers the horizon.
pub fn shared(board: &Board) -> Vec<u8> {
    const HORIZON: std::ops::Range<usize> = 6..6 + 17;
    let mut bytes = board.snapshot();
    bytes.truncate(bytes.len() - SEAL);
    let _ = bytes.drain(HORIZON);
    bytes
}

pub fn ids(board: &Board, query: &Query) -> Vec<MessageId> {
    board.query(query).entries.iter().map(|e| e.id).collect()
}

/// Every label in force, by name.
pub fn tags(board: &Board) -> Vec<(Address, Subject, Label)> {
    board
        .tagged_subjects()
        .map(|(owner, subject, label)| (owner.clone(), subject.clone(), label.clone()))
        .collect()
}

pub fn covers_nothing(board: &Board, subject: &Subject) -> bool {
    let covered = match subject {
        Subject::Message(id) => return board.message(*id).is_none(),
        Subject::Thread(id) => Query::all().thread(*id),
        Subject::Topic(topic) => Query::all().topic(topic.clone()),
        // It may cover something, so a sweep must leave it.
        _ => return false,
    };
    board.query(&covered).entries.is_empty()
}

#[derive(Clone, Debug)]
pub enum Op {
    Send {
        to: u8,
        topic: u8,
        reply: Option<prop::sample::Index>,
        body: u8,
    },
    Retire(prop::sample::Index),
    Label {
        owner: u8,
        subject: u8,
        label: u8,
        pick: prop::sample::Index,
    },
    Unlabel {
        owner: u8,
        subject: u8,
        label: u8,
        pick: prop::sample::Index,
    },
    Read {
        reader: u8,
        pick: prop::sample::Index,
    },
    ReadAll {
        reader: u8,
        mailbox: u8,
    },
    /// Drop every label that covers nothing here, as one delta.
    Sweep,
    /// Deliver one past frame, however stale.
    Deliver(prop::sample::Index),
}

pub fn op() -> impl Strategy<Value = Op> {
    let pick = any::<prop::sample::Index>;
    prop_oneof![
        5 => (0..3u8, 0..2u8, prop::option::of(pick()), 0..40u8)
            .prop_map(|(to, topic, reply, body)| Op::Send { to, topic, reply, body }),
        2 => pick().prop_map(Op::Retire),
        2 => (0..2u8, 0..3u8, 0..2u8, pick())
            .prop_map(|(owner, subject, label, pick)| Op::Label { owner, subject, label, pick }),
        1 => (0..2u8, 0..3u8, 0..2u8, pick())
            .prop_map(|(owner, subject, label, pick)| Op::Unlabel { owner, subject, label, pick }),
        1 => (0..2u8, pick()).prop_map(|(reader, pick)| Op::Read { reader, pick }),
        1 => (0..2u8, 0..3u8).prop_map(|(reader, mailbox)| Op::ReadAll { reader, mailbox }),
        1 => Just(Op::Sweep),
        6 => pick().prop_map(Op::Deliver),
    ]
}

/// One operation at one of three stations.
pub fn script(len: usize) -> impl Strategy<Value = Vec<(usize, Op)>> {
    prop::collection::vec((0..3usize, op()), 0..len)
}

pub struct Fleet {
    pub limits: Limits,
    pub stations: Vec<Station>,
    /// Every frame ever shipped.
    pub log: Vec<Vec<u8>>,
    pub sent: BTreeMap<MessageId, Message>,
    pub retired: BTreeSet<MessageId>,
    /// `(reader, message)` for everything ever marked read.
    pub read: BTreeSet<(Address, MessageId)>,
}

pub fn mailbox(index: u8) -> Address {
    address(["astra", "owner", "forum:general"][usize::from(index)])
}

pub fn reader(index: u8) -> Address {
    address(["astra", "owner"][usize::from(index)])
}

fn topic_of(index: u8) -> Topic {
    topic(["thread:1", "thread:2"][usize::from(index)])
}

fn label_of(index: u8) -> Label {
    label([Label::PIN, Label::MUTE][usize::from(index)])
}

impl Fleet {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            stations: (1..=3).map(|id| station(id, limits)).collect(),
            log: Vec::new(),
            sent: BTreeMap::new(),
            retired: BTreeSet::new(),
            read: BTreeSet::new(),
        }
    }

    fn live(&self, at: usize) -> Vec<MessageId> {
        let all = Query::all().limit(std::num::NonZeroUsize::MAX);
        ids(self.stations[at].board(), &all)
    }

    fn subject(&self, at: usize, kind: u8, pick: prop::sample::Index) -> Option<Subject> {
        let live = self.live(at);
        if kind == 2 {
            return Some(Subject::Topic(topic_of(pick.index(2) as u8)));
        }
        let id = *live.get(pick.index(live.len().max(1)))?;
        Some(if kind == 0 {
            Subject::Message(id)
        } else {
            let root = self.sent[&id].reply.map_or(ThreadId::new(id), |r| r.thread);
            Subject::Thread(root)
        })
    }

    /// Runs one operation, updating the model only when it is admitted.
    pub fn step(&mut self, at: usize, op: &Op) -> Result<(), Refusal> {
        let live = self.live(at);
        let choose = |pick: &prop::sample::Index| live.get(pick.index(live.len().max(1))).copied();
        let delta = match op {
            Op::Send {
                to,
                topic,
                reply,
                body,
            } => {
                let seen = self.stations[at].board().seen().clone();
                let seen = |id: MessageId| seen.contains(id.dot());
                // Anything seen can be answered, retired or not, its thread root seen or not.
                let answerable: Vec<_> = self
                    .sent
                    .iter()
                    .map(|(&parent, message)| Reply {
                        thread: message.reply.map_or(ThreadId::new(parent), |r| r.thread),
                        parent,
                    })
                    .filter(|reply| seen(reply.parent))
                    .collect();
                let reply = reply
                    .as_ref()
                    .and_then(|pick| answerable.get(pick.index(answerable.len().max(1))).copied());
                let sent = self.stations[at].send(
                    NOW,
                    Draft {
                        to: mailbox(*to),
                        from: reader(0),
                        topic: topic_of(*topic),
                        reply,
                        body: vec![*body; usize::from(*body)],
                    },
                )?;
                let message = self.stations[at].board().message(sent.id).unwrap().clone();
                // Causal order: past everything its author had seen, however it was seen.
                assert!(
                    self.sent
                        .iter()
                        .all(|(&id, earlier)| !seen(id) || earlier.stamp < sent.stamp)
                );
                assert!(
                    self.sent.insert(sent.id, message).is_none(),
                    "identity reused"
                );
                sent.delta
            }
            Op::Retire(pick) => {
                let picked = choose(pick);
                let delta = self.stations[at].retire(picked)?;
                self.retired.extend(picked);
                delta
            }
            Op::Label {
                owner,
                subject,
                label,
                pick,
            } => {
                let Some(subject) = self.subject(at, *subject, *pick) else {
                    return Ok(());
                };
                self.stations[at].label(&reader(*owner), &subject, &label_of(*label))?
            }
            Op::Unlabel {
                owner,
                subject,
                label,
                pick,
            } => {
                let Some(subject) = self.subject(at, *subject, *pick) else {
                    return Ok(());
                };
                self.stations[at].unlabel(&reader(*owner), &subject, &label_of(*label))?
            }
            Op::Read { reader: by, pick } => {
                let Some(id) = choose(pick) else {
                    return Ok(());
                };
                let to = self.sent[&id].to.clone();
                let delta = self.stations[at].mark_read(&reader(*by), &to, [id])?;
                let _ = self.read.insert((reader(*by), id));
                delta
            }
            Op::ReadAll {
                reader: by,
                mailbox: to,
            } => {
                let to = mailbox(*to);
                let delta = self.stations[at].mark_all_read(&reader(*by), &to)?;
                let covered = live.iter().filter(|id| self.sent[id].to == to);
                self.read.extend(covered.map(|&id| (reader(*by), id)));
                delta
            }
            Op::Sweep => {
                let station = &mut self.stations[at];
                let mut stale = tags(station.board());
                stale.retain(|(_, subject, _)| covers_nothing(station.board(), subject));
                let mut dropped = Vec::new();
                for (owner, subject, label) in &stale {
                    dropped.push(station.unlabel(owner, subject, label)?);
                }
                Delta::join(dropped)?
            }
            Op::Deliver(pick) => {
                if !self.log.is_empty() {
                    let bytes = pick.get(&self.log);
                    let _ = self.stations[at].absorb(NOW, &decode(bytes, &self.limits))?;
                }
                return Ok(());
            }
        };
        self.log.extend(delta.frames(&self.limits));
        Ok(())
    }

    pub fn run(limits: Limits, script: &[(usize, Op)]) -> Self {
        let mut fleet = Self::new(limits);
        for (at, op) in script {
            fleet.step(*at, op).unwrap();
        }
        fleet
    }
}

/// A frame of the given kind around a raw body.
pub fn raw(kind: u8, body: &[&[u8]]) -> Vec<u8> {
    [b"fora\x01".as_slice(), &[kind], &body.concat()].concat()
}

/// Raw spans under a horizon past every stamp here.
pub fn told(kind: u8, spans: &[u8]) -> Vec<u8> {
    raw(kind, &[&[1], &[0xff; 8], &[0; 8], spans])
}

pub fn var(mut value: u64) -> Vec<u8> {
    let mut out = Vec::new();
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
    out
}

pub const fn full(limit: Limit, max: usize) -> Refusal {
    Refusal::Limit { limit, max }
}

/// A draft to the inbox that answers something.
pub fn reply(to: Reply, body: &[u8]) -> Draft {
    Draft {
        reply: Some(to),
        ..draft("inbox", body)
    }
}

/// Bytes that end a snapshot: a zero and a print.
pub const SEAL: usize = 1 + 8;

/// The header, horizon, and spans of a snapshot, and what ends it.
pub fn sealed(written: &[u8]) -> Vec<u8> {
    printed(&[written, &[0]].concat())
}

/// `written` and its print, worked out here from the grammar alone.
pub fn printed(written: &[u8]) -> Vec<u8> {
    let mut words = written.to_vec();
    words.resize(written.len().div_ceil(8) * 8, 0);
    if written.len().is_multiple_of(8) {
        words.extend([0; 8]);
    }
    let print = words.chunks(8).fold(written.len() as u64, |hash, word| {
        let word = u64::from_le_bytes(word.try_into().unwrap());
        let mixed = (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    });
    [written, &print.to_be_bytes()].concat()
}
