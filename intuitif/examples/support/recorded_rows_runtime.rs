//! A finite immutable row source and the affine owner of its inspection record.
//!
//! Inspecting a slot grows knowledge of a fixed source. It does not execute an
//! edge or change a vertex valuation. Only an actual `End` seals a recorded row.

/// The fixed carrier of this concrete consumer.
pub const WORLDS: usize = 3;
/// Maximum non-end slots in each source row.
pub const SLOTS_PER_ROW: usize = 2;
/// Maximum non-end slots in the source.
pub const SLOTS: usize = WORLDS * SLOTS_PER_ROW;

/// A malformed finite source, before any inspection owner exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceError {
    RowLength {
        source: usize,
        length: usize,
    },
    Target {
        source: usize,
        slot: usize,
        target: usize,
    },
    NonPersistent {
        source: usize,
        slot: usize,
        target: usize,
    },
}

/// Complete immutable rows, admitted target ranges and a persistent atom `p`.
///
/// Each row occupies two storage cells. Its length selects the active prefix;
/// inactive tails have no enumeration meaning. `None` is a disabled slot, and
/// the first slot at the row's length is `End`.
#[derive(Clone, Copy, Debug)]
pub struct Source {
    lengths: [usize; WORLDS],
    slots: [Option<usize>; SLOTS],
    values: [bool; WORLDS],
}

impl Source {
    /// Admit every active slot and persistence along every actual source edge.
    #[allow(
        clippy::question_mark,
        reason = "Explicit admission outcomes preserve the pinned loop translation."
    )]
    pub fn new(
        lengths: [usize; WORLDS],
        slots: [Option<usize>; SLOTS],
        values: [bool; WORLDS],
    ) -> Result<Self, SourceError> {
        let candidate = Self {
            lengths,
            slots,
            values,
        };
        let mut source = 0;
        while source < WORLDS {
            if let Err(error) = candidate.check_row(source) {
                return Err(error);
            }
            source += 1;
        }
        Ok(candidate)
    }

    // Separate scans keep the pinned translator's loop continuations local.
    fn check_row(self, source: usize) -> Result<(), SourceError> {
        if self.lengths[source] > SLOTS_PER_ROW {
            return Err(SourceError::RowLength {
                source,
                length: self.lengths[source],
            });
        }
        let mut slot = 0;
        while slot < self.lengths[source] {
            let entry = self.slots[source * SLOTS_PER_ROW + slot];
            if let Some(target) = entry {
                if target >= WORLDS {
                    return Err(SourceError::Target {
                        source,
                        slot,
                        target,
                    });
                }
                if self.values[source] && !self.values[target] {
                    return Err(SourceError::NonPersistent {
                        source,
                        slot,
                        target,
                    });
                }
            }
            slot += 1;
        }
        Ok(())
    }

    pub const fn lengths(self) -> [usize; WORLDS] {
        self.lengths
    }
    pub const fn slots(self) -> [Option<usize>; SLOTS] {
        self.slots
    }
    pub const fn values(self) -> [bool; WORLDS] {
        self.values
    }

    /// Extensional agreement of all source inputs, including inactive tails.
    /// This compares data; it does not authenticate a physical owner.
    pub fn agrees(self, other: Self) -> bool {
        self.headers_agree(other) && self.slots_agree(other)
    }

    fn headers_agree(self, other: Self) -> bool {
        let mut source = 0;
        while source < WORLDS {
            if self.lengths[source] != other.lengths[source]
                || self.values[source] != other.values[source]
            {
                return false;
            }
            source += 1;
        }
        true
    }

    fn slots_agree(self, other: Self) -> bool {
        let mut slot = 0;
        while slot < SLOTS {
            if !same_target(self.slots[slot], other.slots[slot]) {
                return false;
            }
            slot += 1;
        }
        true
    }
}

pub(crate) fn same_target(left: Option<usize>, right: Option<usize>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    }
}

/// Complete current inspection record, preserving prefix length and actual End.
#[derive(Clone, Copy, Debug)]
pub struct Record {
    cursors: [usize; WORLDS],
    exhausted: [bool; WORLDS],
}

impl Record {
    pub const fn cursors(self) -> [usize; WORLDS] {
        self.cursors
    }
    pub const fn exhausted(self) -> [bool; WORLDS] {
        self.exhausted
    }

    pub fn agrees(self, other: Self) -> bool {
        let mut source = 0;
        while source < WORLDS {
            if self.cursors[source] != other.cursors[source]
                || self.exhausted[source] != other.exhausted[source]
            {
                return false;
            }
            source += 1;
        }
        true
    }
}

/// An untrusted request for one exact next source-row slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inspect {
    pub source: usize,
    pub next_slot: usize,
}

/// The value actually returned by the immutable source enumeration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    Disabled,
    Step { target: usize },
    End,
}

/// A stale or invalid inspection request, distinct from insufficient resources.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InspectionRejection {
    Source {
        source: usize,
    },
    Ended {
        source: usize,
    },
    Cursor {
        source: usize,
        expected: usize,
        supplied: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeRefusal {
    Work,
    Storage { required: usize, available: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InspectionError {
    Rejected(InspectionRejection),
    Refused(RuntimeRefusal),
}

/// The sole live owner of one admitted source and its growing inspection record.
/// Consuming inspection prevents replay; private fields prevent forged cursors
/// or exhaustion. Compile controls exercise both boundaries in this example.
#[derive(Debug)]
pub struct Owner {
    source: Source,
    record: Record,
}

impl Owner {
    pub const fn new(source: Source) -> Self {
        Self {
            source,
            record: Record {
                cursors: [0; WORLDS],
                exhausted: [false; WORLDS],
            },
        }
    }

    pub const fn source(&self) -> Source {
        self.source
    }
    pub const fn record(&self) -> Record {
        self.record
    }

    /// A productive rank: unread non-end slots plus one End per unsealed row.
    /// Successful inspection decreases this by one. Refusals leave it unchanged.
    /// It does not bound arbitrary caller retries or count checker reservations.
    pub fn remaining_inspections(&self) -> usize {
        let mut remaining = 0;
        let mut source = 0;
        while source < WORLDS {
            remaining += self.source.lengths[source] - self.record.cursors[source];
            if !self.record.exhausted[source] {
                remaining += 1;
            }
            source += 1;
        }
        remaining
    }

    /// Consume the owner and inspect exactly one eligible slot.
    ///
    /// Request, work and output capacity checks precede writes. A successful call
    /// writes only `output[0]`, returns a receipt, and consumes one work unit.
    /// Disabled and Step advance the prefix; End alone seals the row. The source
    /// and vertex valuations remain immutable on every outcome.
    pub fn inspect(
        mut self,
        action: Inspect,
        output: &mut [Observation],
        work: usize,
    ) -> Transition {
        if action.source >= WORLDS {
            return Transition::Failed {
                owner: self,
                error: InspectionError::Rejected(InspectionRejection::Source {
                    source: action.source,
                }),
            };
        }
        if self.record.exhausted[action.source] {
            return Transition::Failed {
                owner: self,
                error: InspectionError::Rejected(InspectionRejection::Ended {
                    source: action.source,
                }),
            };
        }
        let expected = self.record.cursors[action.source];
        if action.next_slot != expected {
            return Transition::Failed {
                owner: self,
                error: InspectionError::Rejected(InspectionRejection::Cursor {
                    source: action.source,
                    expected,
                    supplied: action.next_slot,
                }),
            };
        }
        if work == 0 {
            return Transition::Failed {
                owner: self,
                error: InspectionError::Refused(RuntimeRefusal::Work),
            };
        }
        if output.is_empty() {
            return Transition::Failed {
                owner: self,
                error: InspectionError::Refused(RuntimeRefusal::Storage {
                    required: 1,
                    available: output.len(),
                }),
            };
        }
        let before = self.record;
        let observation = if expected == self.source.lengths[action.source] {
            self.record.exhausted[action.source] = true;
            Observation::End
        } else {
            self.record.cursors[action.source] = expected + 1;
            let entry = self.source.slots[action.source * SLOTS_PER_ROW + expected];
            match entry {
                Some(target) => Observation::Step { target },
                None => Observation::Disabled,
            }
        };
        output[0] = observation;
        let receipt = Receipt {
            source: self.source,
            action,
            observation,
            before,
            after: self.record,
        };
        Transition::Observed {
            owner: self,
            receipt,
        }
    }
}

/// Historical source contact. It carries no owner or execution authority.
#[derive(Clone, Copy, Debug)]
pub struct Receipt {
    source: Source,
    action: Inspect,
    observation: Observation,
    before: Record,
    after: Record,
}

impl Receipt {
    pub const fn action(self) -> Inspect {
        self.action
    }
    pub const fn observation(self) -> Observation {
        self.observation
    }
    pub const fn before(self) -> Record {
        self.before
    }
    pub const fn after(self) -> Record {
        self.after
    }
    pub const fn source(self) -> Source {
        self.source
    }
    pub const fn work(self) -> usize {
        1
    }

    /// Compare this receipt with the full actual returned endpoint.
    /// Agreement does not authenticate an owner or unrelated external state.
    pub fn validates(self, owner: &Owner) -> bool {
        self.source.agrees(owner.source) && self.after.agrees(owner.record)
    }
}

/// Every outcome returns the live owner, including every preflight failure.
#[derive(Debug)]
pub enum Transition {
    Observed {
        owner: Owner,
        receipt: Receipt,
    },
    Failed {
        owner: Owner,
        error: InspectionError,
    },
}
