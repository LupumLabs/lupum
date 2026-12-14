//! Oath watermark reads and held-advertisement folding.

use core::array;

use crate::metis::VersionVector;

use super::{Fleet, MEMBERS};

impl Fleet {
    /// Meets the local floor with every lagged remote view.
    pub(super) fn watermark(&self, member: usize) -> VersionVector {
        (0..MEMBERS)
            .map(|of| {
                if of == member {
                    &self.floors[member]
                } else {
                    &self.views[member][of]
                }
            })
            .fold(None, |meet: Option<VersionVector>, view| {
                Some(meet.map_or_else(|| view.clone(), |held| held.meet(view)))
            })
            .unwrap_or_default()
    }

    /// Reads the full-roster meet only after every member has advertised.
    pub(super) fn oath_meet(&self, member: usize) -> Option<VersionVector> {
        let roster: [usize; MEMBERS] = array::from_fn(|index| index);
        self.scoped_oath_meet(member, &roster)
    }

    /// Reads a caller-selected roster, with empty or incomplete scopes closed.
    pub(super) fn scoped_oath_meet(&self, member: usize, scope: &[usize]) -> Option<VersionVector> {
        scope
            .iter()
            .try_fold(None, |meet: Option<VersionVector>, &of| {
                let (held, _) = self.held[member][of].as_ref()?;
                Some(Some(
                    meet.map_or_else(|| held.clone(), |folded| folded.meet(held)),
                ))
            })?
    }

    /// Joins same-generation advertisements and retains their greatest stamp.
    pub(super) fn hold(
        &mut self,
        member: usize,
        of: usize,
        advertised: &VersionVector,
        counter: u64,
    ) {
        let slot = &mut self.held[member][of];
        *slot = Some(slot.take().map_or_else(
            || (advertised.clone(), counter),
            |(folded, held)| (folded.merge(advertised), held.max(counter)),
        ));
    }
}
