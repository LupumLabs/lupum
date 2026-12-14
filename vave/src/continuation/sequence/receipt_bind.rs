//! A bounded two-world bind over a successful sequence receipt.

use super::Residual;
use crate::desc::{self, prepared::Receipt};
use vav::record::Record;

/// The two result kinds at the gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Two entries, in capture then complement order.
    Short,
    /// Three entries, with the complement followed by two copies of the capture.
    Long,
}

/// Producer support at the early world. Left and right coalesce at the gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Producer {
    /// Include the early left alternative.
    pub left: bool,
    /// Include the early right alternative.
    pub right: bool,
    /// Include the early alternative that transports to the other gate label.
    pub other: bool,
}

/// Supported result kinds in one continuation cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    /// Include the short result.
    pub short: bool,
    /// Include the long result.
    pub long: bool,
}

impl Row {
    fn thin(self) -> bool {
        !(self.short & self.long)
    }

    fn agrees(self, other: Self) -> bool {
        (self.short == other.short) & (self.long == other.long)
    }
}

/// Early cells seed their results at the gate. Gate cells return them there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Continuation {
    /// Early left input.
    pub left: Row,
    /// Early right input.
    pub right: Row,
    /// Early other input.
    pub other: Row,
    /// Gate input reached from left or right.
    pub short: Row,
    /// Gate input reached from other.
    pub long: Row,
}

/// The complete submitted producer and continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Source {
    /// Early producer support.
    pub producer: Producer,
    /// All continuation cells, including cells outside the producer's support.
    pub continuation: Continuation,
}

/// Refusal during source formation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    /// A continuation cell is ambiguous or disagrees across the world map.
    Continuation,
    /// The producer still has two distinct alternatives at the gate.
    Producer,
}

/// Refusal when applying a formed source to one observed cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    /// The selected display is absent from the bound result at the gate.
    Display,
    /// The tail lacks a successful record with a singleton snapshot.
    Receipt,
    /// The actual record length differs from the displayed kind's length.
    Length,
    /// An ordered entry differs from the expected entry.
    Entry,
}

/// A formed source retaining its complete producer and continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Admitted {
    source: Source,
}

/// The exact checked source, display, tail index and original borrowed record.
pub struct Bound<'r> {
    source: Admitted,
    display: Kind,
    tail: usize,
    record: Record<'r, Receipt>,
}

/// Check every cell and producer support before a sequence is executed.
///
/// # Errors
/// A malformed continuation takes precedence over ambiguous gate support.
pub fn admit(source: Source) -> Result<Admitted, AdmissionError> {
    let rows = source.continuation;
    if !(rows.left.thin()
        & rows.right.thin()
        & rows.other.thin()
        & rows.short.thin()
        & rows.long.thin()
        & rows.left.agrees(rows.short)
        & rows.right.agrees(rows.short)
        & rows.other.agrees(rows.long))
    {
        return Err(AdmissionError::Continuation);
    }
    let short = source.producer.left | source.producer.right;
    if short & source.producer.other {
        return Err(AdmissionError::Producer);
    }
    Ok(Admitted { source })
}

impl Admitted {
    /// The exact source submitted to admission.
    pub fn source(&self) -> Source {
        self.source
    }

    fn displays(self, display: Kind) -> bool {
        let short_parent = self.source.producer.left | self.source.producer.right;
        let long_parent = self.source.producer.other;
        let rows = self.source.continuation;
        let short = (short_parent & rows.short.short) | (long_parent & rows.long.short);
        let long = (short_parent & rows.short.long) | (long_parent & rows.long.long);
        match display {
            Kind::Short => short & !long,
            Kind::Long => long & !short,
        }
    }

    /// Apply the formed source to the successful receipt at this exact tail.
    ///
    /// The record's own retained singleton snapshot supplies the capture bit.
    /// The application only reads the cut.
    ///
    /// # Errors
    /// The cut supplies the observed record independently of the checked source.
    ///
    /// Checks the display, receipt, length and ordered entries in that order.
    pub fn bind_at_cut<'r>(
        self,
        residual: &'r Residual<'_>,
        tail: usize,
        display: Kind,
    ) -> Result<Bound<'r>, BindError> {
        if !self.displays(display) {
            return Err(BindError::Display);
        }
        let Some(record) = residual.record_for_tail(tail) else {
            return Err(BindError::Receipt);
        };
        let Some(bit) = retained_bit(record.witness()) else {
            return Err(BindError::Receipt);
        };
        check_entries(&record, display, bit)?;
        Ok(Bound {
            source: self,
            display,
            tail,
            record,
        })
    }
}

impl<'r> Bound<'r> {
    /// The checked source and complete continuation.
    pub fn source(&self) -> Admitted {
        self.source
    }

    /// The observed kind with its dependent length.
    pub fn display(&self) -> Kind {
        self.display
    }

    /// The index of this record's producer occurrence in the paused sequence.
    pub fn tail(&self) -> usize {
        self.tail
    }

    /// The original record, including its exact native receipt witness.
    pub fn record(&self) -> &Record<'r, Receipt> {
        &self.record
    }
}

fn retained_bit(receipt: &Receipt) -> Option<bool> {
    let outcome = receipt.outcome();
    let desc::Tag::Ok = outcome.tag else {
        return None;
    };
    let Some(snapshot) = &outcome.resource else {
        return None;
    };
    if snapshot.prefix.len() != 1 {
        return None;
    }
    Some(snapshot.prefix[0])
}

fn entry_matches(entry: Option<bool>, expected: bool) -> bool {
    match entry {
        Some(value) => value == expected,
        None => false,
    }
}

fn check_entries(record: &Record<'_, Receipt>, display: Kind, bit: bool) -> Result<(), BindError> {
    match display {
        Kind::Short => {
            if record.len() != 2 {
                return Err(BindError::Length);
            }
            if !(entry_matches(record.get(0), bit) && entry_matches(record.get(1), !bit)) {
                return Err(BindError::Entry);
            }
        }
        Kind::Long => {
            if record.len() != 3 {
                return Err(BindError::Length);
            }
            if !(entry_matches(record.get(0), !bit)
                && entry_matches(record.get(1), bit)
                && entry_matches(record.get(2), bit))
            {
                return Err(BindError::Entry);
            }
        }
    }
    Ok(())
}
