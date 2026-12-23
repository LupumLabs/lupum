//! Derived postings. A function of the live records, so replicas agree on them too.

use alloc::collections::{BTreeMap, BTreeSet};

use minerva::metis::Dot;

use crate::causal::{Change, Records};
use crate::id::{MessageId, Position, ThreadId};
use crate::limits::{Limit, Limits, Refusal};
use crate::name::{Address, Label, Topic};
use crate::record::{Message, Record, Sealed, Subject};

/// Messages in canonical order.
pub(crate) type Posting = BTreeSet<Position>;
/// Subjects bearing one label, each with the dots that support it.
pub(crate) type Bearers = BTreeMap<Subject, BTreeSet<Dot>>;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Index {
    pub(crate) timeline: Posting,
    pub(crate) mailboxes: BTreeMap<Address, Posting>,
    pub(crate) senders: BTreeMap<Address, Posting>,
    pub(crate) topics: BTreeMap<Topic, Posting>,
    pub(crate) threads: BTreeMap<ThreadId, Posting>,
    pub(crate) replies: BTreeMap<MessageId, Posting>,
    /// Labels, by owner and spelling.
    pub(crate) labels: BTreeMap<(Address, Label), Bearers>,
    /// Labels attached to one message, whether or not it has arrived.
    pub(crate) attached: BTreeMap<Dot, BTreeSet<Dot>>,
    /// Read marks, by reader and mailbox. Several only while concurrent.
    pub(crate) reads: BTreeMap<(Address, Address), BTreeSet<Dot>>,
    /// Label records, siblings included.
    pub(crate) label_count: usize,
    /// Read marks, siblings included.
    pub(crate) read_count: usize,
}

fn enter<K: Ord + Clone, T: Ord>(map: &mut BTreeMap<K, BTreeSet<T>>, key: &K, item: T) {
    if let Some(set) = map.get_mut(key) {
        let _ = set.insert(item);
    } else {
        let _ = map.insert(key.clone(), BTreeSet::from([item]));
    }
}

/// Removes `item`, and `key` with its last item.
fn leave<K: Ord, T: Ord>(map: &mut BTreeMap<K, BTreeSet<T>>, key: &K, item: &T) {
    if let Some(set) = map.get_mut(key) {
        let _ = set.remove(item);
        if set.is_empty() {
            let _ = map.remove(key);
        }
    }
}

/// A record goes in and comes out by the same steps, so one exactly undoes the other.
#[derive(Clone, Copy)]
enum Step {
    Enter,
    Leave,
}

impl Step {
    fn file<K: Ord + Clone, T: Ord>(self, map: &mut BTreeMap<K, BTreeSet<T>>, key: &K, item: T) {
        match self {
            Self::Enter => enter(map, key, item),
            Self::Leave => leave(map, key, &item),
        }
    }

    const fn count(self, count: &mut usize) {
        match self {
            Self::Enter => *count += 1,
            Self::Leave => *count -= 1,
        }
    }
}

pub(crate) fn thread_of(id: MessageId, message: &Message) -> ThreadId {
    message.reply.map_or(ThreadId(id), |reply| reply.thread)
}

impl Index {
    fn file(&mut self, step: Step, dot: Dot, sealed: &Sealed) {
        match sealed.record() {
            Record::Message(message) => {
                let id = MessageId(dot);
                let at = Position {
                    stamp: message.stamp,
                    id,
                };
                let _ = match step {
                    Step::Enter => self.timeline.insert(at),
                    Step::Leave => self.timeline.remove(&at),
                };
                step.file(&mut self.mailboxes, &message.to, at);
                step.file(&mut self.senders, &message.from, at);
                step.file(&mut self.topics, &message.topic, at);
                step.file(&mut self.threads, &thread_of(id, message), at);
                if let Some(reply) = &message.reply {
                    step.file(&mut self.replies, &reply.parent, at);
                }
            }
            Record::Tag(tag) => {
                let key = (tag.owner.clone(), tag.label.clone());
                let bearers = self.labels.entry(key.clone()).or_default();
                step.file(bearers, &tag.subject, dot);
                if bearers.is_empty() {
                    let _ = self.labels.remove(&key);
                }
                if let Subject::Message(id) = &tag.subject {
                    step.file(&mut self.attached, &id.dot(), dot);
                }
                step.count(&mut self.label_count);
            }
            Record::Read(mark) => {
                let key = (mark.reader.clone(), mark.mailbox.clone());
                step.file(&mut self.reads, &key, dot);
                step.count(&mut self.read_count);
            }
        }
    }

    fn swap(&mut self, old: &Records, new: &Records) {
        for (&dot, sealed) in old {
            self.file(Step::Leave, dot, sealed);
        }
        for (&dot, sealed) in new {
            self.file(Step::Enter, dot, sealed);
        }
    }

    /// Applies `change`, or refuses and leaves the index as it was.
    pub(crate) fn apply(&mut self, change: &Change, limits: &Limits) -> Result<(), Refusal> {
        self.swap(&change.drop, &change.add);
        self.within(change, limits)
            .inspect_err(|_| self.swap(&change.add, &change.drop))
    }

    /// Checks the ceilings `change` could have crossed. Only additions cross one.
    fn within(&self, change: &Change, limits: &Limits) -> Result<(), Refusal> {
        for sealed in change.add.values() {
            match sealed.record() {
                Record::Message(message) => {
                    let boxed = self.mailboxes.get(&message.to).map_or(0, BTreeSet::len);
                    Refusal::unless(Limit::MessagesPerBox, boxed, limits.max_messages_per_box)?;
                    let total = self.timeline.len();
                    Refusal::unless(Limit::TotalMessages, total, limits.max_total_messages)?;
                    Refusal::unless(Limit::Boxes, self.mailboxes.len(), limits.max_boxes)?;
                }
                Record::Tag(tag) => {
                    if let Subject::Message(id) = &tag.subject {
                        let on = self.attached.get(&id.dot()).map_or(0, BTreeSet::len);
                        let max = limits.max_labels_per_message;
                        Refusal::unless(Limit::LabelsPerMessage, on, max)?;
                    }
                    Refusal::unless(
                        Limit::TotalLabels,
                        self.label_count,
                        limits.max_total_labels,
                    )?;
                }
                Record::Read(_) => {
                    Refusal::unless(Limit::ReadMarks, self.read_count, limits.max_read_marks)?;
                }
            }
        }
        Ok(())
    }
}
