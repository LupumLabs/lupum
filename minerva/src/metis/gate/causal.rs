use super::{Gate, ReleaseDrivenGate};
use crate::metis::VersionVector;

/// The causal happens-before gate, the canonical [`Gate`].
///
/// Releases an event once its full dependency [`VersionVector`] is delivered
/// (Birman-Schiper-Stephenson causal broadcast). The rule the buffer hard-wired before
/// PRD 0009; [`CausalIdeal`](crate::metis::CausalIdeal) is the buffer over it.
#[derive(Debug, Clone, Copy, Default)]
pub struct Causal;

impl Gate for Causal {
    type Dep = VersionVector;
    type Progress = VersionVector;

    /// Contiguity (`deps[sender] == D[sender] + 1`, the very next event from the sender)
    /// and causal completeness (`deps[k] <= D[k]` for every other `k`,
    /// everything the sender had seen is already released here). No successor
    /// exists once the sender's delivered counter reaches the ceiling.
    fn deliverable(delivered: &VersionVector, sender: u32, deps: &VersionVector) -> bool {
        let Some(next) = delivered.get(sender).checked_add(1) else {
            return false;
        };
        if deps.get(sender) != next {
            return false;
        }
        deps.iter()
            .all(|(station, count)| station == sender || count <= delivered.get(station))
    }

    /// The lattice join `D := D.merge(&deps)`. Given the two `deliverable` conditions the
    /// merge bumps only the sender's entry by one.
    fn advance(delivered: &mut VersionVector, _sender: u32, deps: &VersionVector) {
        *delivered = delivered.merge(deps);
    }

    /// The event's own dot is not ahead of what the sender has had released here: a
    /// duplicate or stale replay, including a malformed self-dot of `0`.
    fn stale(delivered: &VersionVector, sender: u32, deps: &VersionVector) -> bool {
        deps.get(sender) <= delivered.get(sender)
    }
}

impl ReleaseDrivenGate for Causal {}

// Select the shipped mutation at its caller boundary, including the returned
// mutable state. This root does not restate the merge implementation.
#[allow(dead_code)]
pub(super) fn causal_advance_extraction_root(
    delivered: &mut VersionVector,
    sender: u32,
    deps: &VersionVector,
) {
    Causal::advance(delivered, sender, deps);
}
