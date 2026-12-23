//! The unit of exchange.

use alloc::collections::BTreeMap;
use alloc::collections::btree_map::Entry;
use alloc::vec::Vec;
use core::iter;

use minerva::metis::Dot;

use super::{DotRuns, Error, Print, Record, Run};

/// What a change says of a dot that is live.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Told<V> {
    /// The dot is live and carries this record.
    Live(V),
    /// The dot is live, and the peer claimed to have its record. A receiver
    /// that has not seen the dot learns nothing from this.
    Withheld(Print),
}

impl<V: Record> Told<V> {
    // Whether both can speak of one record.
    fn agrees_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Live(one), Self::Live(two)) => one == two,
            _ => self.print() == other.print(),
        }
    }

    fn print(&self) -> Print {
        match self {
            Self::Live(record) => record.print(),
            Self::Withheld(print) => *print,
        }
    }
}

/// Causal statements about dots: entries in `told` carry either a live record (`Told::Live`) or a
/// fingerprint of a live record the peer claimed to hold (`Told::Withheld`), and all other dots in
/// `spans` are retired.
///
/// Admitted deliveries may repeat, overlap, or arrive in any order; each dot settles at the
/// furthest state (`unseen < live < gone`) reported for it, except that a [`Told::Withheld`]
/// fingerprint only validates an existing live record and leaves an unseen dot
/// [`Standing::Unseen`](super::Standing::Unseen) until a later exchange delivers its record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change<V> {
    pub(super) spans: DotRuns,
    // Every key lies within the spans.
    pub(super) told: BTreeMap<Dot, Told<V>>,
}

/// A change tells of a dot outside its spans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("{dot:?} is told outside the spans of its change")]
pub struct Uncovered {
    /// The first such dot.
    pub dot: Dot,
}

impl<V> Default for Change<V> {
    fn default() -> Self {
        Self {
            spans: DotRuns::new(),
            told: BTreeMap::new(),
        }
    }
}

impl<V> Change<V> {
    /// Assembles decoded parts. Every dot of `spans` that is not told is gone.
    ///
    /// # Errors
    ///
    /// [`Uncovered`] for a told dot outside the spans.
    pub fn try_from_parts(spans: DotRuns, told: BTreeMap<Dot, Told<V>>) -> Result<Self, Uncovered> {
        match told.keys().find(|&&dot| !spans.contains(dot)) {
            Some(&dot) => Err(Uncovered { dot }),
            None => Ok(Self { spans, told }),
        }
    }

    /// Takes the spans and the told dots back.
    #[must_use]
    pub fn into_parts(self) -> (DotRuns, BTreeMap<Dot, Told<V>>) {
        (self.spans, self.told)
    }

    /// Every dot the change speaks of.
    #[must_use]
    pub const fn spans(&self) -> &DotRuns {
        &self.spans
    }

    /// The live dots among them.
    #[must_use]
    pub const fn told(&self) -> &BTreeMap<Dot, Told<V>> {
        &self.told
    }

    /// The gone dots among them.
    #[must_use]
    pub fn removed(&self) -> DotRuns {
        self.spans.difference(&self.told.keys().copied().collect())
    }

    /// Whether the change says nothing.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// The smallest statements the change consists of, in ascending dot order.
    pub fn atoms(&self) -> impl Iterator<Item = Atom<'_, V>> {
        let mut told = self.told.iter().peekable();
        let mut runs = self.spans.runs();
        let mut rest: Option<Run> = None;
        iter::from_fn(move || {
            let run = rest.take().or_else(|| runs.next())?;
            let Some(&(&dot, said)) = told.peek().filter(|(dot, _)| **dot <= run.last()) else {
                return Some(Atom::Gone(run));
            };
            if let Some(gone) = run.before(dot) {
                rest = Run::new(dot, run.last());
                return Some(Atom::Gone(gone));
            }
            told.next();
            rest = run.after(dot);
            Some(match said {
                Told::Live(record) => Atom::Live(dot, record),
                Told::Withheld(print) => Atom::Withheld(dot, *print),
            })
        })
    }

    /// Splits the change into independent parts whose cost under `cost` is at most `max` each.
    ///
    /// Parts can be admitted in any order within the receiver's limits, and a subsequent claim
    /// repairs any lost part. An individual part may temporarily exceed `Limits` that the full
    /// change satisfies (for example, when one part adds a new record while another part retires a
    /// different existing record so their combined effect stays within `max_live`);
    /// [join](Self::join) refused parts with later parts and preview them together.
    ///
    /// Any single atom whose own cost exceeds `max` is placed in its own part.
    #[must_use]
    pub fn split(&self, max: usize, mut cost: impl FnMut(&Atom<'_, V>) -> usize) -> Vec<Self>
    where
        V: Clone,
    {
        let mut parts = Vec::new();
        let (mut part, mut spent) = (Self::default(), 0_usize);
        for atom in self.atoms() {
            let price = cost(&atom);
            let sum = spent.checked_add(price).filter(|&sum| sum <= max);
            if sum.is_none() && !part.is_empty() {
                parts.push(core::mem::take(&mut part));
            }
            spent = sum.unwrap_or(price);
            part.add(atom);
        }
        if !part.is_empty() {
            parts.push(part);
        }
        parts
    }

    /// Joins multiple changes into one change combining their effects regardless of order.
    ///
    /// Each dot advances to the furthest state across all inputs (`withheld < live < gone`).
    /// No [`Limits`](super::Limits) are enforced here, so callers must bound collected inputs.
    ///
    /// Pass all parts in one call: joining incrementally can report a conflict on a dot that a
    /// later part retires.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Conflict`] for the first live dot carrying conflicting records or prints.
    pub fn join(changes: impl IntoIterator<Item = Self>) -> Result<Self, Error>
    where
        V: Record,
    {
        let (mut gone, mut clashes) = (DotRuns::new(), DotRuns::new());
        let mut told = BTreeMap::new();
        for change in changes {
            gone.extend(&change.removed());
            for (dot, said) in change.told {
                match told.entry(dot) {
                    Entry::Vacant(free) => {
                        free.insert(said);
                    }
                    Entry::Occupied(held) if !said.agrees_with(held.get()) => {
                        clashes.insert(dot.into());
                    }
                    Entry::Occupied(mut held) => {
                        if matches!(said, Told::Live(_)) {
                            held.insert(said);
                        }
                    }
                }
            }
        }
        if let Some(run) = clashes.difference(&gone).runs().next() {
            return Err(Error::Conflict { dot: run.first() });
        }
        told.retain(|&dot, _| !gone.contains(dot));
        let mut spans = gone;
        spans.extend(&told.keys().copied().collect());
        Ok(Self { spans, told })
    }

    fn add(&mut self, atom: Atom<'_, V>)
    where
        V: Clone,
    {
        let (dot, told) = match atom {
            Atom::Gone(run) => return self.spans.insert(run),
            Atom::Live(dot, record) => (dot, Told::Live(record.clone())),
            Atom::Withheld(dot, print) => (dot, Told::Withheld(print)),
        };
        self.spans.insert(dot.into());
        self.told.insert(dot, told);
    }
}

/// One indivisible statement of a [`Change`].
#[derive(Debug, PartialEq, Eq)]
pub enum Atom<'a, V> {
    /// These dots are gone.
    Gone(Run),
    /// This dot is live and carries this record.
    Live(Dot, &'a V),
    /// This dot is live. See [`Told::Withheld`].
    Withheld(Dot, Print),
}

impl<V> Copy for Atom<'_, V> {}

impl<V> Clone for Atom<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}
