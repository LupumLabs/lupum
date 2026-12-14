// Fuzzing exposes only the shipped fleet recipe. Its property tests stay gated.
#[cfg(test)]
mod arrival;
#[cfg(test)]
mod attest;
#[cfg(test)]
mod boundary_schedule;
#[cfg(test)]
mod causal_store;
#[cfg(test)]
mod composer;
#[cfg(test)]
mod departure;
#[cfg(test)]
mod dot_fun;
#[cfg(test)]
mod dot_set;
#[cfg(test)]
mod epoch;
#[cfg(test)]
mod epoch_bootstrap;
#[cfg(test)]
mod epoch_preparation;
#[cfg(test)]
mod epoch_refound;
#[cfg(test)]
mod epoch_shadow;
#[cfg(test)]
mod epoch_snapshot;
pub(in crate::metis) mod fleet;
#[cfg(test)]
mod gate;
#[cfg(test)]
pub mod history;
#[cfg(test)]
mod ideal;
#[cfg(test)]
mod ideal_properties;
#[cfg(test)]
mod membership;
#[cfg(test)]
mod metathesis;
#[cfg(test)]
mod petri;
#[cfg(test)]
mod producer;
#[cfg(test)]
mod purview;
#[cfg(test)]
mod ranked;
#[cfg(test)]
mod refound;
#[cfg(test)]
mod refound_lineage;
#[cfg(test)]
mod retirement;
#[cfg(test)]
mod rhapsody;
#[cfg(test)]
mod rhapsody_convergence;
#[cfg(test)]
mod scholia;
#[cfg(test)]
mod scope;
#[cfg(test)]
mod spot;
#[cfg(test)]
mod stability;
#[cfg(test)]
mod strong_list;
#[cfg(test)]
mod studio;
#[cfg(test)]
mod support;
#[cfg(test)]
mod version_vector;
#[cfg(test)]
mod wire;

use crate::metis::{
    EpochAddress, LineageNode, LineageProofRecord, RetainedBoundary, RetainedGroundClaim,
    RetainedGroundVerifier, RetainedMembership, VerifiedRetainedGround,
};

struct AcceptGround;

impl RetainedGroundVerifier for AcceptGround {
    type Error = core::convert::Infallible;

    fn verify(&self, _: &RetainedGroundClaim) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// Models the harness's authenticated checkpoint boundary.
///
/// Test lineage nodes are opaque sentinels, so the harness asserts authority
/// after constructing the same exact ground/proof object a carrier verifies.
pub(in crate::metis::tests) fn verified_ground(
    roster: &[u32],
    family: &[u32],
    proof: LineageProofRecord,
) -> VerifiedRetainedGround {
    let oldest = proof
        .entries()
        .first()
        .expect("bootstrap proof is nonempty");
    let generation = oldest.seal().declaration().generation();
    let node = LineageNode::new([0; 32]);
    let boundary = if generation == 1 {
        RetainedBoundary::origin(node)
    } else {
        let record = oldest.seal().admission().map_or_else(
            || {
                let dot = oldest.seal().declaration().declaration();
                EpochAddress::try_from_parts(generation - 1, (dot.station(), dot.counter()))
                    .expect("the retained predecessor address is valid")
            },
            crate::metis::Admission::base,
        );
        RetainedBoundary::predecessor(record, node)
    };
    let membership = RetainedMembership::try_new(
        roster.iter().copied(),
        family.iter().copied(),
        roster
            .iter()
            .copied()
            .filter(|station| !family.contains(station))
            .map(|station| (station, 0)),
    )
    .expect("the harness membership is structurally valid");
    let claim = RetainedGroundClaim::try_new(membership, boundary, proof)
        .expect("the harness ground is structurally valid");
    claim
        .verify(&AcceptGround)
        .expect("the harness accepts its sentinel ground")
}
