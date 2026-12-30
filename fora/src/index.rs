//! Derived postings and counts. A function of the live records and of what was seen, so replicas agree
//! on them too.

use alloc::collections::btree_set;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::mem;
use core::num::NonZeroU64;
use core::ops::{Bound, RangeBounds};
use core::slice;

use minerva::metis::Dot;

use crate::causal::Preview;
use crate::id::{MessageId, Position, ThreadId};
use crate::limits::{Limit, Limits, Refusal};
use crate::name::{Address, Label, Topic};
use crate::record::{Message, Record, Sealed, Subject};

/// Maximum items stored in the sorted contiguous slice tier before promoting to a `BTreeSet`.
const SMALL_CAP: usize = 8;

/// Messages in canonical order.
pub(crate) type Posting = Set<Position>;
/// Subjects bearing one label, once for each dot that supports it.
pub(crate) type Bearers = Set<(Subject, Dot)>;

/// An ordered set that avoids tree-node overhead for empty, single-item, and small (up to
/// [`SMALL_CAP`]) sets while maintaining one canonical representation per cardinality.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) enum Set<T> {
    #[default]
    Empty,
    One(T),
    /// Strictly ascending, `2 <= len <= SMALL_CAP`.
    Small(Vec<T>),
    /// Strictly more than `SMALL_CAP` items, so equal sets always have identical form.
    Many(BTreeSet<T>),
}

/// Iterator over a [`Set`] or a sub-range of it.
pub(crate) enum SetIter<'a, T> {
    Slice(slice::Iter<'a, T>),
    Tree(btree_set::Range<'a, T>),
}

impl<'a, T> Iterator for SetIter<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Slice(it) => it.next(),
            Self::Tree(it) => it.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Slice(it) => it.size_hint(),
            Self::Tree(it) => it.size_hint(),
        }
    }
}

impl<T> DoubleEndedIterator for SetIter<'_, T> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            Self::Slice(it) => it.next_back(),
            Self::Tree(it) => it.next_back(),
        }
    }
}

impl<T: Ord> Set<T> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Small(items) => items.len(),
            Self::Many(items) => items.len(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    fn as_slice(&self) -> Option<&[T]> {
        match self {
            Self::Empty => Some(&[]),
            Self::One(item) => Some(slice::from_ref(item)),
            Self::Small(items) => Some(items.as_slice()),
            Self::Many(_) => None,
        }
    }

    pub(crate) fn iter(&self) -> SetIter<'_, T> {
        match self.as_slice() {
            Some(slice) => SetIter::Slice(slice.iter()),
            None => self.range((Bound::Unbounded, Bound::Unbounded)),
        }
    }

    /// As [`BTreeSet::range`], which panics on a reversed one.
    pub(crate) fn range(&self, bounds: (Bound<T>, Bound<T>)) -> SetIter<'_, T> {
        match self {
            Self::Empty => SetIter::Slice([].iter()),
            Self::One(item) => {
                let slice = if bounds.contains(item) {
                    slice::from_ref(item)
                } else {
                    &[]
                };
                SetIter::Slice(slice.iter())
            }
            Self::Small(items) => {
                let start = match &bounds.0 {
                    Bound::Unbounded => 0,
                    Bound::Included(lo) => items.partition_point(|x| x < lo),
                    Bound::Excluded(lo) => items.partition_point(|x| x <= lo),
                };
                let end = match &bounds.1 {
                    Bound::Unbounded => items.len(),
                    Bound::Included(hi) => items.partition_point(|x| x <= hi),
                    Bound::Excluded(hi) => items.partition_point(|x| x < hi),
                };
                let slice = items.get(start..end).unwrap_or(&[]);
                SetIter::Slice(slice.iter())
            }
            Self::Many(items) => SetIter::Tree(items.range(bounds)),
        }
    }

    fn insert(&mut self, item: T) {
        match self {
            Self::Empty => *self = Self::One(item),
            Self::One(held) => match item.cmp(held) {
                Ordering::Equal => {}
                Ordering::Less => {
                    let Self::One(held) = mem::take(self) else {
                        unreachable!()
                    };
                    *self = Self::Small(vec![item, held]);
                }
                Ordering::Greater => {
                    let Self::One(held) = mem::take(self) else {
                        unreachable!()
                    };
                    *self = Self::Small(vec![held, item]);
                }
            },
            Self::Small(items) => {
                let Err(pos) = items.binary_search(&item) else {
                    return;
                };
                if items.len() < SMALL_CAP {
                    items.insert(pos, item);
                } else {
                    let mut tree: BTreeSet<T> = mem::take(items).into_iter().collect();
                    let _ = tree.insert(item);
                    *self = Self::Many(tree);
                }
            }
            Self::Many(items) => {
                let _ = items.insert(item);
            }
        }
    }

    fn remove(&mut self, item: &T) {
        match self {
            Self::Empty => {}
            Self::One(held) if held == item => *self = Self::Empty,
            Self::One(_) => {}
            Self::Small(items) => {
                if let Ok(pos) = items.binary_search(item) {
                    let _ = items.remove(pos);
                    if items.len() == 1 {
                        *self = items.pop().map_or(Self::Empty, Self::One);
                    }
                }
            }
            Self::Many(items) => {
                let _ = items.remove(item);
                if items.len() <= SMALL_CAP {
                    let small: Vec<T> = mem::take(items).into_iter().collect();
                    *self = match small.len() {
                        0 => Self::Empty,
                        1 => small.into_iter().next().map_or(Self::Empty, Self::One),
                        _ => Self::Small(small),
                    };
                }
            }
        }
    }
}

impl Bearers {
    /// The dots that support the label on `subject`.
    pub(crate) fn on(&self, subject: &Subject) -> impl Iterator<Item = Dot> {
        let iter = if let Some(slice) = self.as_slice() {
            let start = slice.partition_point(|(on, _)| on < subject);
            SetIter::Slice(slice[start..].iter())
        } else {
            let least = (subject.clone(), Dot::new(0, NonZeroU64::MIN));
            self.range((Bound::Included(least), Bound::Unbounded))
        };
        iter.take_while(move |(on, _)| on == subject)
            .map(|(_, dot)| *dot)
    }

    /// Whether any dot supports the label on `subject`.
    pub(crate) fn has(&self, subject: &Subject) -> bool {
        self.on(subject).next().is_some()
    }

    /// Whether any dot supports the label on `Subject::Topic(topic)`, avoiding a `Topic` clone for
    /// small bearer sets.
    pub(crate) fn has_topic(&self, topic: &Topic) -> bool {
        if let Some(slice) = self.as_slice() {
            let start = slice.partition_point(|(on, _)| match on {
                Subject::Message(_) | Subject::Thread(_) => true,
                Subject::Topic(held) => held < topic,
            });
            matches!(slice.get(start), Some((Subject::Topic(held), _)) if held == topic)
        } else {
            self.has(&Subject::Topic(topic.clone()))
        }
    }

    pub(crate) fn subjects(&self) -> impl Iterator<Item = &Subject> {
        let mut last = None;
        let subjects = self.iter().map(|(subject, _)| subject);
        subjects.filter(move |subject| last.replace(*subject) != Some(*subject))
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Index {
    pub(crate) timeline: Posting,
    pub(crate) mailboxes: BTreeMap<Address, Posting>,
    pub(crate) senders: BTreeMap<Address, Posting>,
    pub(crate) topics: BTreeMap<Topic, Posting>,
    pub(crate) threads: BTreeMap<ThreadId, Posting>,
    pub(crate) replies: BTreeMap<MessageId, Posting>,
    /// Labels, grouped by owner then spelling so lookups require no tuple cloning.
    pub(crate) labels: BTreeMap<Address, BTreeMap<Label, Bearers>>,
    /// Labels attached to one message, whether or not it has arrived.
    pub(crate) attached: BTreeMap<Dot, Set<Dot>>,
    /// Read marks, grouped by reader then mailbox. Several dots only while concurrent.
    pub(crate) reads: BTreeMap<Address, BTreeMap<Address, Set<Dot>>>,
    /// Label records, siblings included.
    pub(crate) label_count: usize,
    /// Read marks, siblings included.
    pub(crate) read_count: usize,
    /// Gaps in what was seen.
    gaps: usize,
}

fn enter<K: Ord + Clone, T: Ord>(map: &mut BTreeMap<K, Set<T>>, key: &K, item: T) {
    if let Some(set) = map.get_mut(key) {
        set.insert(item);
    } else {
        let _ = map.insert(key.clone(), Set::One(item));
    }
}

/// Removes `item`, and `key` with its last item.
fn leave<K: Ord, T: Ord>(map: &mut BTreeMap<K, Set<T>>, key: &K, item: &T) {
    if let Some(set) = map.get_mut(key) {
        set.remove(item);
        if set.is_empty() {
            let _ = map.remove(key);
        }
    }
}

fn enter_nested<K1: Ord + Clone, K2: Ord + Clone, T: Ord>(
    map: &mut BTreeMap<K1, BTreeMap<K2, Set<T>>>,
    k1: &K1,
    k2: &K2,
    item: T,
) {
    if let Some(inner) = map.get_mut(k1) {
        enter(inner, k2, item);
    } else {
        let mut inner = BTreeMap::new();
        let _ = inner.insert(k2.clone(), Set::One(item));
        let _ = map.insert(k1.clone(), inner);
    }
}

/// Removes `item`, pruning empty inner and outer maps so `Index` keeps one canonical form.
fn leave_nested<K1: Ord, K2: Ord, T: Ord>(
    map: &mut BTreeMap<K1, BTreeMap<K2, Set<T>>>,
    k1: &K1,
    k2: &K2,
    item: &T,
) {
    if let Some(inner) = map.get_mut(k1) {
        leave(inner, k2, item);
        if inner.is_empty() {
            let _ = map.remove(k1);
        }
    }
}

/// A record goes in and comes out by the same steps, here and in what [`Counts`] foresees.
#[derive(Clone, Copy)]
enum Step {
    Enter,
    Leave,
}

impl Step {
    fn file<K: Ord + Clone, T: Ord>(self, map: &mut BTreeMap<K, Set<T>>, key: &K, item: T) {
        match self {
            Self::Enter => enter(map, key, item),
            Self::Leave => leave(map, key, &item),
        }
    }

    fn file_nested<K1: Ord + Clone, K2: Ord + Clone, T: Ord>(
        self,
        map: &mut BTreeMap<K1, BTreeMap<K2, Set<T>>>,
        k1: &K1,
        k2: &K2,
        item: T,
    ) {
        match self {
            Self::Enter => enter_nested(map, k1, k2, item),
            Self::Leave => leave_nested(map, k1, k2, &item),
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
                match step {
                    Step::Enter => self.timeline.insert(at),
                    Step::Leave => self.timeline.remove(&at),
                }
                step.file(&mut self.mailboxes, &message.to, at);
                step.file(&mut self.senders, &message.from, at);
                step.file(&mut self.topics, &message.topic, at);
                step.file(&mut self.threads, &thread_of(id, message), at);
                if let Some(reply) = &message.reply {
                    step.file(&mut self.replies, &reply.parent, at);
                }
            }
            Record::Tag(tag) => {
                step.file_nested(
                    &mut self.labels,
                    &tag.owner,
                    &tag.label,
                    (tag.subject.clone(), dot),
                );
                if let Subject::Message(id) = &tag.subject {
                    step.file(&mut self.attached, &id.dot(), dot);
                }
                step.count(&mut self.label_count);
            }
            Record::Read(mark) => {
                step.file_nested(&mut self.reads, &mark.reader, &mark.mailbox, dot);
                step.count(&mut self.read_count);
            }
        }
    }

    /// Applies `change`, or refuses and leaves the index as it was.
    ///
    /// It counts before it files anything. A refused change can be sent again at once, and filing costs
    /// far more than counting.
    pub(crate) fn apply(&mut self, change: &Preview<'_>, limits: &Limits) -> Result<(), Refusal> {
        let gaps = self.gaps_after(change);
        Refusal::unless(Limit::Gaps, gaps, limits.max_gaps)?;
        // Only additions cross a ceiling.
        let counts = change.added().next().map(|_| Counts::after(self, change));
        if let Some(counts) = &counts {
            counts.within(change, limits)?;
        }
        for (dot, sealed) in change.removed() {
            self.file(Step::Leave, dot, sealed);
        }
        for (dot, sealed) in change.added() {
            self.file(Step::Enter, dot, sealed);
        }
        self.gaps = gaps;
        debug_assert!(counts.is_none_or(|counts| counts.agree_with(self)));
        Ok(())
    }

    /// The gaps in what was seen once `change` is made: runs that do not begin at the first write of
    /// their station.
    ///
    /// A run that does begin there costs nothing. Otherwise a board at its ceiling would refuse the
    /// first frames of a repair until the last of them had closed the gap, and hear them all again each
    /// round.
    fn gaps_after(&self, change: &Preview<'_>) -> usize {
        let is_seen = |station, counter| {
            let dot = Dot::from_parts(station, counter);
            dot.is_ok_and(|dot| change.before().seen().contains(dot))
        };
        // No two runs close the same gap, so the count cannot fall below zero.
        change.learned().runs().fold(self.gaps, |gaps, run| {
            let (station, first) = (run.station(), run.first().counter());
            let opens = first > 1 && !is_seen(station, first - 1);
            let next = run.last().counter().checked_add(1);
            let closes = next.is_some_and(|next| is_seen(station, next));
            gaps + usize::from(opens) - usize::from(closes)
        })
    }
}

/// What the ceilings on live records count, as the index will have it once a change is filed.
struct Counts<'a> {
    messages: usize,
    boxes: usize,
    labels: usize,
    reads: usize,
    /// Messages in each mailbox that the change touches.
    boxed: BTreeMap<&'a Address, usize>,
    /// Labels on each message whose labels it touches.
    attached: BTreeMap<Dot, usize>,
}

impl<'a> Counts<'a> {
    fn after(index: &Index, change: &'a Preview<'_>) -> Self {
        let mut counts = Self {
            messages: index.timeline.len(),
            boxes: index.mailboxes.len(),
            labels: index.label_count,
            reads: index.read_count,
            boxed: BTreeMap::new(),
            attached: BTreeMap::new(),
        };
        // First what leaves, which the index holds, so no count falls below zero.
        for (_, sealed) in change.removed() {
            counts.take(index, Step::Leave, sealed);
        }
        for (_, sealed) in change.added() {
            counts.take(index, Step::Enter, sealed);
        }
        counts
    }

    fn take(&mut self, index: &Index, step: Step, sealed: &'a Sealed) {
        match sealed.record() {
            Record::Message(message) => {
                let held = || index.mailboxes.get(&message.to).map_or(0, Set::len);
                let boxed = self.boxed.entry(&message.to).or_insert_with(held);
                let was_empty = *boxed == 0;
                step.count(boxed);
                if was_empty || *boxed == 0 {
                    step.count(&mut self.boxes);
                }
                step.count(&mut self.messages);
            }
            Record::Tag(tag) => {
                if let Subject::Message(id) = &tag.subject {
                    let held = || index.attached.get(&id.dot()).map_or(0, Set::len);
                    step.count(self.attached.entry(id.dot()).or_insert_with(held));
                }
                step.count(&mut self.labels);
            }
            Record::Read(_) => step.count(&mut self.reads),
        }
    }

    /// Whether they foresaw what `index` now holds.
    fn agree_with(&self, index: &Index) -> bool {
        let mut boxed = self.boxed.iter();
        let mut attached = self.attached.iter();
        self.messages == index.timeline.len()
            && self.boxes == index.mailboxes.len()
            && self.labels == index.label_count
            && self.reads == index.read_count
            && boxed.all(|(to, n)| *n == index.mailboxes.get(*to).map_or(0, Set::len))
            && attached.all(|(on, n)| *n == index.attached.get(on).map_or(0, Set::len))
    }

    /// Refuses at the first record of `change` that has no room.
    fn within(&self, change: &Preview<'_>, limits: &Limits) -> Result<(), Refusal> {
        for (_, sealed) in change.added() {
            match sealed.record() {
                Record::Message(message) => {
                    let boxed = self.boxed[&message.to];
                    Refusal::unless(Limit::MessagesPerBox, boxed, limits.max_messages_per_box)?;
                    let max = limits.max_total_messages;
                    Refusal::unless(Limit::TotalMessages, self.messages, max)?;
                    Refusal::unless(Limit::Boxes, self.boxes, limits.max_boxes)?;
                }
                Record::Tag(tag) => {
                    if let Subject::Message(id) = &tag.subject {
                        let max = limits.max_labels_per_message;
                        Refusal::unless(Limit::LabelsPerMessage, self.attached[&id.dot()], max)?;
                    }
                    Refusal::unless(Limit::TotalLabels, self.labels, limits.max_total_labels)?;
                }
                Record::Read(_) => {
                    Refusal::unless(Limit::ReadMarks, self.reads, limits.max_read_marks)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::ops::Bound::{Excluded, Included};

    use proptest::prelude::*;

    use super::*;

    proptest! {
        /// Equal sets are equal only if each cardinality has one canonical form.
        #[test]
        fn a_set_matches_btree_set_across_all_tiers(
            steps in prop::collection::vec((any::<bool>(), 0..16_u8), 0..80),
        ) {
            let (mut set, mut model) = (Set::default(), BTreeSet::new());
            for (enters, item) in steps {
                if enters {
                    set.insert(item);
                    let _ = model.insert(item);
                } else {
                    set.remove(&item);
                    let _ = model.remove(&item);
                }
                prop_assert_eq!(matches!(set, Set::Empty), model.is_empty());
                prop_assert_eq!(matches!(set, Set::One(_)), model.len() == 1);
                prop_assert_eq!(
                    matches!(set, Set::Small(_)),
                    (2..=SMALL_CAP).contains(&model.len())
                );
                prop_assert_eq!(matches!(set, Set::Many(_)), model.len() > SMALL_CAP);
                prop_assert_eq!((set.len(), set.is_empty()), (model.len(), model.is_empty()));
                prop_assert!(set.iter().eq(model.iter()));
                prop_assert!(set.iter().rev().eq(model.iter().rev()));
                prop_assert!(set.range((Excluded(0), Included(6))).eq(model.range(1..=6)));
                prop_assert!(set.range((Included(3), Excluded(12))).rev().eq(model.range(3..12).rev()));
                prop_assert!(set.range((Excluded(5), Excluded(6))).next().is_none());
            }
        }
    }
}
