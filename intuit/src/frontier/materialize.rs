//! Candidate tables derived from one checked frontier profile.

use crate::{LimitKind, Limits, Refusal, RowPrefix, Rows, bound, product};

use super::FrontierWitness;

/// Exact caller storage and charged work for materializing a frontier witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrontierLayout {
    worlds: usize,
    entries: usize,
    valuation: usize,
    embedding: usize,
    work: usize,
}

/// The output whose supplied storage is insufficient.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrontierBuffer {
    /// Candidate row headers, including the optional sink.
    Prefixes,
    /// Recorded slots and the optional edge to the sink.
    Entries,
    /// Complete candidate world-by-atom values.
    Valuation,
    /// One identity image for each known world.
    Embedding,
}

/// Materialization failed before modifying any output buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum MaterializationError {
    /// A dimension, arithmetic, or work limit prevents construction.
    #[error("candidate materialization refused: {0}")]
    Refused(Refusal),
    /// A specific caller-owned output is too short.
    #[error("{buffer:?} storage requires {required} cells; {available} supplied")]
    Storage {
        /// Insufficient output.
        buffer: FrontierBuffer,
        /// Required prefix length.
        required: usize,
        /// Supplied slice length.
        available: usize,
    },
}

impl From<Refusal> for MaterializationError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

/// Immutable candidate tables retaining their checked frontier origin.
///
/// Known identities and values are unchanged. Pending witnesses append one
/// fresh sink and one edge from their source; sealed witnesses add neither.
/// Candidate rows are synthetically closed. Observation exhaustion declarations
/// and their external provenance are unchanged.
///
/// Construct accessibility and validate the completion through the existing
/// [`Rows::reachability`] and [`crate::Completion::new`] operations. Each call
/// has its own explicit budget; this value covers table materialization only.
#[derive(Clone, Copy, Debug)]
pub struct FrontierTables<'r, 'm, 'f, 'v, 'b> {
    witness: FrontierWitness<'r, 'm, 'f, 'v>,
    rows: Rows<'b>,
    valuation: &'b [bool],
    embedding: &'b [usize],
    work: usize,
}

impl FrontierLayout {
    /// Required row headers and candidate world count.
    #[must_use]
    pub const fn worlds(self) -> usize {
        self.worlds
    }

    /// Required flat slots, preserving disabled and duplicate entries.
    #[must_use]
    pub const fn entries(self) -> usize {
        self.entries
    }

    /// Required world-by-atom valuation cells.
    #[must_use]
    pub const fn valuation(self) -> usize {
        self.valuation
    }

    /// Required embedding cells, one per known world.
    #[must_use]
    pub const fn embedding(self) -> usize {
        self.embedding
    }

    /// Exact construction work: one unit per written cell in all four outputs.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

impl<'r, 'm, 'f, 'v> FrontierWitness<'r, 'm, 'f, 'v> {
    /// Compute exact output lengths and work without allocating or scanning.
    ///
    /// Accessibility storage and subsequent validation work are separate.
    ///
    /// # Errors
    /// Refuses any size or total work count that does not fit in `usize`.
    pub fn layout(self) -> Result<FrontierLayout, Refusal> {
        let observation = self.subject.observation;
        let recorded = observation.reachability().rows();
        dimensions(
            recorded.worlds(),
            recorded.entries().len(),
            observation.model().atoms(),
            !recorded.prefixes()[self.source].exhausted,
        )
    }

    /// Write the canonical finite candidate into caller-owned output prefixes.
    ///
    /// Admission checks dimensions, then each output length in argument order,
    /// then the complete work allowance. Any error preserves all four buffers.
    /// Successful construction writes exactly [`Self::layout`]'s prefixes;
    /// excess storage is untouched. Split excess storage before this call if
    /// it must remain separately usable while the returned tables are borrowed.
    ///
    /// `limits.worlds` bounds headers and embedding; `limits.atoms` bounds the
    /// vocabulary; `limits.cells` bounds slots and valuation separately.
    /// `limits.nodes` is unused. Work is admitted once for all four copy loops.
    /// The returned work excludes prior witness checking and later validation.
    ///
    /// # Errors
    /// Refuses overflow, exceeded limits, or insufficient output storage.
    pub fn materialize<'b>(
        self,
        prefixes: &'b mut [RowPrefix],
        entries: &'b mut [Option<usize>],
        valuation: &'b mut [bool],
        embedding: &'b mut [usize],
        limits: Limits,
    ) -> Result<FrontierTables<'r, 'm, 'f, 'v, 'b>, MaterializationError> {
        let layout = self.layout()?;
        self.admit(layout, prefixes, entries, valuation, embedding, limits)?;
        write_prefixes(self, layout, prefixes);
        write_entries(self, layout, entries);
        write_valuation(self, layout, valuation);
        write_embedding(layout, embedding);
        Ok(FrontierTables {
            witness: self,
            rows: Rows {
                prefixes: &prefixes[..layout.worlds],
                entries: &entries[..layout.entries],
            },
            valuation: &valuation[..layout.valuation],
            embedding: &embedding[..layout.embedding],
            work: layout.work,
        })
    }

    fn admit(
        self,
        layout: FrontierLayout,
        prefixes: &[RowPrefix],
        entries: &[Option<usize>],
        valuation: &[bool],
        embedding: &[usize],
        limits: Limits,
    ) -> Result<(), MaterializationError> {
        bound(layout.worlds, limits.worlds, LimitKind::Worlds)?;
        bound(
            self.subject.observation.model().atoms(),
            limits.atoms,
            LimitKind::Atoms,
        )?;
        bound(layout.entries, limits.cells, LimitKind::Cells)?;
        bound(layout.valuation, limits.cells, LimitKind::Cells)?;
        storage(FrontierBuffer::Prefixes, layout.worlds, prefixes.len())?;
        storage(FrontierBuffer::Entries, layout.entries, entries.len())?;
        storage(FrontierBuffer::Valuation, layout.valuation, valuation.len())?;
        storage(FrontierBuffer::Embedding, layout.embedding, embedding.len())?;
        bound(layout.work, limits.work, LimitKind::Work)?;
        Ok(())
    }
}

const fn add(left: usize, right: usize) -> Result<usize, Refusal> {
    let Some(sum) = left.checked_add(right) else {
        return Err(Refusal::Overflow);
    };
    Ok(sum)
}

fn dimensions(
    known: usize,
    slots: usize,
    atoms: usize,
    pending: bool,
) -> Result<FrontierLayout, Refusal> {
    let extra = usize::from(pending);
    let worlds = add(known, extra)?;
    let entries = add(slots, extra)?;
    let valuation = product(worlds, atoms, usize::MAX)?;
    let work = add(add(add(worlds, entries)?, valuation)?, known)?;
    Ok(FrontierLayout {
        worlds,
        entries,
        valuation,
        embedding: known,
        work,
    })
}

const fn storage(
    buffer: FrontierBuffer,
    required: usize,
    available: usize,
) -> Result<(), MaterializationError> {
    if available < required {
        return Err(MaterializationError::Storage {
            buffer,
            required,
            available,
        });
    }
    Ok(())
}

fn write_prefixes(
    witness: FrontierWitness<'_, '_, '_, '_>,
    layout: FrontierLayout,
    output: &mut [RowPrefix],
) {
    let recorded = witness.subject.observation.reachability().rows();
    let pending = !recorded.prefixes()[witness.source].exhausted;
    let mut world = 0;
    while world < layout.worlds {
        let end = if world < recorded.worlds() {
            recorded.prefixes()[world].end + usize::from(pending && world >= witness.source)
        } else {
            layout.entries
        };
        output[world] = RowPrefix {
            end,
            exhausted: true,
        };
        world += 1;
    }
}

const fn write_entries(
    witness: FrontierWitness<'_, '_, '_, '_>,
    layout: FrontierLayout,
    output: &mut [Option<usize>],
) {
    let recorded = witness.subject.observation.reachability().rows();
    let prefix = recorded.prefixes()[witness.source];
    let mut slot = 0;
    while slot < layout.entries {
        output[slot] = if prefix.exhausted || slot < prefix.end {
            recorded.entries()[slot]
        } else if slot == prefix.end {
            Some(recorded.worlds())
        } else {
            recorded.entries()[slot - 1]
        };
        slot += 1;
    }
}

const fn write_valuation(
    witness: FrontierWitness<'_, '_, '_, '_>,
    layout: FrontierLayout,
    output: &mut [bool],
) {
    let known = witness.subject.observation.model().valuation();
    let mut cell = 0;
    while cell < layout.valuation {
        output[cell] = if cell < known.len() {
            known[cell]
        } else {
            witness.values[cell - known.len()]
        };
        cell += 1;
    }
}

const fn write_embedding(layout: FrontierLayout, output: &mut [usize]) {
    let mut world = 0;
    while world < layout.embedding {
        output[world] = world;
        world += 1;
    }
}

impl<'r, 'm, 'f, 'v, 'b> FrontierTables<'r, 'm, 'f, 'v, 'b> {
    /// The exact witness whose canonical candidate was written.
    #[must_use]
    pub const fn witness(self) -> FrontierWitness<'r, 'm, 'f, 'v> {
        self.witness
    }

    /// Structurally valid candidate rows, preserving all recorded slot order.
    #[must_use]
    pub const fn rows(self) -> Rows<'b> {
        self.rows
    }

    /// Known valuations followed by the optional sink profile.
    #[must_use]
    pub const fn valuation(self) -> &'b [bool] {
        self.valuation
    }

    /// The identity embedding of the original known worlds.
    #[must_use]
    pub const fn embedding(self) -> &'b [usize] {
        self.embedding
    }

    /// Exact charged work for writing these tables.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

#[cfg(test)]
mod tests;
