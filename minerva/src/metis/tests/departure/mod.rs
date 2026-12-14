//! The departure round: the agreed, enforced abandonment bound (S339).
//!
//! S336 shipped the family narrowing and measured where it stops: the epoch
//! rounds keep ranging over the whole roster, because a locally computed
//! bound is one honest survivors disagree about, and a round narrowed on one
//! seals a record the consignment door rejects one door after the lineage
//! advanced. R-84 named what closes it --- a bound both *carried*, so every
//! survivor's record agrees, and *enforced*, so nothing can arrive above it
//! --- and chartered it as a second protocol object with its own round.
//!
//! This is that object. The suite follows three responsibilities: the
//! round's own doors, the tracker door that consumes its attestation, and the
//! epoch rounds the attestation completes. The end-to-end companion is
//! `fleet::byzantine::attesting_the_silent_members_departure_carries_the_fleet_through_the_seal`;
//! the argument is `docs/metis-membership-departure.adoc`.

extern crate alloc;

use core::num::NonZeroUsize;

use crate::kairos::Kairos;
use crate::metis::{
    AbandonRefusal, Cut, Departed, Departure, DepartureRefusal, Dot, DotSet, EpochRefusal, Epochs,
    SealedEpoch, Stability, VersionVector, Vouched,
};

/// Builds an identity literal. Panics on the non-dot counter zero (R-91).
#[track_caller]
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

const ROSTER: [u32; 3] = [1, 2, 3];
const SURVIVORS: [u32; 2] = [1, 2];
/// The member that departs.
const GONE: u32 = 3;
/// The declaring station's dot, one above the base cut's ceiling for it.
const DECLARATION: Dot = match Dot::from_parts(1, 2) {
    Ok(dot) => dot,
    Err(_) => unreachable!(),
};

fn horizon() -> NonZeroUsize {
    NonZeroUsize::new(2).expect("positive")
}

fn vector(pairs: &[(u32, u64)]) -> VersionVector {
    let mut vector = VersionVector::new();
    for &(station, counter) in pairs {
        vector.observe(station, counter);
    }
    vector
}

/// A have-set holding exactly `dots` of `station`.
fn holding(station: u32, dots: &[u64]) -> DotSet {
    let mut held = DotSet::new();
    for &dot in dots {
        let _ = held.insert(d(station, dot));
    }
    held
}

/// A have-set holding the gap-free prefix `1..=counter` of `station`.
fn prefix(station: u32, counter: u64) -> DotSet {
    holding(station, &(1..=counter).collect::<alloc::vec::Vec<_>>())
}

/// The round every survivor runs, driven to its seal from proposals the
/// caller supplies: `(station, prefix)` pairs, the first of which is this
/// replica's own.
fn attested(proposals: &[(u32, u64)]) -> Departed {
    let mut round = Departure::opened(
        GONE,
        proposals[0].0,
        proposals.iter().map(|&(station, _)| station),
    )
    .expect("a surviving family");
    let (_, own_prefix) = proposals[0];
    let _ = round
        .propose(&prefix(GONE, own_prefix), &DotSet::new())
        .expect("a gap-free holding");
    for &(station, counter) in &proposals[1..] {
        round
            .fold(&Vouched::trust(station, counter))
            .expect("a survivor's proposal");
    }
    round.try_seal().expect("every survivor proposed").clone()
}

/// A settled tracker over `roster`, every member vouching for `cut`.
fn settled(roster: &[u32], cut: &Cut) -> Stability {
    let mut stability = Stability::new(roster.iter().copied());
    for &station in roster {
        stability
            .report_cut(crate::metis::Vouched::trust(station, cut))
            .expect("on roster");
    }
    stability
}

fn base() -> Cut {
    Cut::from_witnessed(vector(&[(1, 1), (2, 1), (3, 1)]))
}

/// The cut the survivors reach once the declaration is delivered.
fn delivered() -> Cut {
    Cut::from_witnessed(vector(&[(1, 2), (2, 1), (3, 1)]))
}

fn rank() -> Kairos {
    Kairos::new(2, 0, 1, 0u16)
}

mod epoch;
mod recorded;
mod round;
mod tracker;
