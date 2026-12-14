//! The exposure table: where the crash-only guarantees stop.
//!
//! # What this module is, and is not
//!
//! It is **not** a claim that Minerva tolerates Byzantine faults. The
//! charter's model is crash-only honest peers and this module does not move
//! it. Every other arm of the fleet runs an honest fabric, and every law
//! stated elsewhere is still proven under the model the charter states.
//!
//! It is a *boundary map*. Alma's `mod byzantium` is about to stand its
//! walls on this foundation, and a foundation whose failure surface is
//! unmeasured is sandstone however solid it happens to be. This module
//! measures it: one voice says two things, and the table below records which
//! laws survive, which fail closed, and which diverge.
//!
//! # The adversary
//!
//! The weakest one that reaches anything. A seated [`Voice`](super::fabric::Voice)
//! may only reshape traffic its own station genuinely emitted; it cannot
//! forge another station's identity, invent traffic from silence, or reach
//! inside a peer. A finding here is therefore a finding under every stronger
//! adversary, and a law that survives here has survived *only* equivocation,
//! which is the only claim this table is allowed to make.
//!
//! # The table
//!
//! The epoch protocol has exactly **three** peer-report channels, and the
//! sharp result is that only one of them is a safety surface. Each row is
//! measured, not argued; the argument beside it is why the measurement came
//! out that way.
//!
//! *The stability report* (`Stability::report_cut`, the channel the
//! watermark is a meet over) is a **liveness** lever only. Understating
//! freezes the fleet. Overstating reaches the victim's *latch* --- a liar
//! that is genuinely behind can make its peers fix a winner on stability
//! that does not exist --- and dies there, because sealing needs an adoption
//! report from every roster member and a member adopts only under its **own**
//! watermark. A liar cannot profit from a lie it must itself believe
//! ([`a_forked_report_cannot_force_a_seal_the_liar_has_not_licensed`]).
//!
//! *The confirmation cut* (`Epochs::confirm`, the channel the winner latch
//! reads) cannot fork the winner, which would be the worst outcome
//! available: a split in the seal record's `declaration` rather than its
//! join. Understating at a declaration's own coordinate is **refused at the
//! door** ([`EpochRefusal::ConfirmationDoesNotCover`]), so a declaration's
//! minter always confirms with a cut covering its own dot and every
//! declaration dot reaches every member's confirmation join
//! ([`a_forked_confirmation_cannot_hide_its_own_declaration`]). At the
//! coordinates that check does not reach, overstating freezes and
//! understating changes nothing
//! ([`a_forked_confirmation_either_freezes_the_fleet_or_changes_nothing`]).
//!
//! *The adoption counter* (`Epochs::adopt_report`) is the one that reaches
//! the record, and it is worth seeing why: it is the only one of the three
//! that is a **bare self-report with no second source**. A confirmation is
//! re-proven against the declaration it names; a stability report is
//! re-proven against the liar's own latch; an adoption counter is a station's
//! unchecked claim about its own output. The direction of the lie decides
//! the rest:
//!
//! * *Overstating* to one peer is **fail-closed**. The victim never seals:
//!   `try_seal`'s `join <= watermark` gate refuses, because the inflated
//!   join outruns the watermark that the liar's own honest stability reports
//!   hold down. The window wedges open exactly as it does for a silent
//!   member, and repair cures it. The lie defeats itself.
//! * *Understating* to one peer **diverges the record, and is caught one
//!   door later**. A smaller join trivially passes the watermark gate, so
//!   the victim seals a `SealedEpoch` whose `sealed_join` differs from its
//!   peers'. The two honest members then answer `recognize` differently for
//!   the same dot, one granting the duplicate verdict and the other refusing
//!   `AddressMiss`. The document plane is still protected: the next door,
//!   `EpochShadow::consign`, refuses the shrunken join on its
//!   no-less-and-no-more coverage check, so an honest consumer halts rather
//!   than folding a divergent base.
//!
//! The halt is *asymmetric*, and that is part of the result rather than a
//! harness artifact. `Epochs::try_seal` has already advanced the lineage by
//! the time the consignment door refuses, and a seal does not roll back, so
//! the wedged replica's epoch ledger stands one generation ahead of its
//! document plane and stays there. The window itself survives, because the
//! door hands the shadow back instead of consuming it on refusal:
//! recoverable at the shadow, not at the seal. And the wedge is **durable**:
//! restart replays the fenced report and re-derives the same divergent seal,
//! while the bootstrap door cannot start because a wedged replica has no
//! sealed checkpoint to offer. No shipped door recovers it
//! ([`the_wedge_is_durable_and_no_shipped_door_recovers_it`]); recovery
//! would need a door that adopts a peer's agreed plane while keeping one's
//! own identity, and no such door exists here.
//!
//! # What this means for the crossing
//!
//! Two readings, and the second is the actionable one.
//!
//! *The document plane is defended in depth.* Both directions fail closed
//! before any divergent state is folded. No BFT retrofit of the commit path
//! is implied by this table: the seal's own gates and the consignment door
//! catch what one voice can do.
//!
//! *The seal record was not, and now is.* `Epochs::try_seal` hands back a
//! divergent `SealedEpoch` **before** the consignment door refuses, and
//! `recognize` answers from it immediately. That record is exactly what
//! Alma's B5 certificate binds over, so a certificate assembled between the
//! two doors could certify a record its own peers do not hold and stay
//! internally valid while doing it: the quorum argument quietly weakening
//! from "`Q` members signed *the* digest" to "*a* digest".
//!
//! S335 closed that window by typing the duty. The full reasoning is at
//! [`Consigned`](crate::metis::Consigned); the short form is that
//! [`EpochShadow::consign`](crate::metis::EpochShadow::consign) is the only
//! mint of the certifiable grade, so a record its own document plane refuses
//! can no longer reach a certificate through this crate's types
//! ([`a_divergent_seal_record_never_reaches_the_certifiable_grade`]).
//!
//! # What the typed doors do and do not close
//!
//! S333 gave both peer-report doors a [`Vouched`](crate::metis::Vouched)
//! grade, so a claim now arrives bound to the station that made it and a
//! caller's verification has an unavoidable place to sit. That closes
//! *misattribution* and it is worth having. **It does not close what this
//! module measures, and these tests still pass because of that.**
//!
//! The reason is structural rather than incidental. A Byzantine station may
//! validly vouch two different claims to two peers. Each recipient's vouch
//! is then genuine, both fold, and the records still diverge. The local
//! machine sees one voice saying one thing and has no basis to suspect
//! otherwise: **detecting a contradiction requires comparing what different
//! members were told**, which is cross-member evidence Minerva structurally
//! cannot hold. That is precisely why Alma's B7 exists, and no amount of
//! typing at a report door substitutes for it.
//!
//! S335's [`Consigned`](crate::metis::Consigned) does not close it either,
//! and claims less than it might appear to. It does not detect the lie, does
//! not recover the wedged member, and is not a quorum. It removes exactly
//! one failure --- a locally-refused record reaching a certificate --- and
//! it can, because the consignment door is the only one in the protocol that
//! reads a *second, independent* source: the sealed join comes from peer
//! **reports**, the coverage check from the deltas actually **delivered**.
//!
//! That raises the sufficiency question, and it is answered:
//! [`withholding_the_covering_delta_freezes_instead_of_hiding_the_lie`]
//! shows the obvious escalation --- silence the second source too ---
//! degenerates, because the delta channel is also what the watermark is made
//! of. An understated adoption report therefore either meets a victim
//! holding the covering delta and is refused at the consignment door, or
//! meets one that does not and freezes the fleet. There is no third case
//! under one voice.
//!
//! # The lie family
//!
//! [`Voice`](super::fabric::Voice) has five implementors, and they compose
//! through [`Then`](super::fabric::Then) because B8's adversary is named as
//! simultaneous rather than sequential: `ForkedAdoption` (equivocation on
//! the adoption counter), `ForkedCut` (equivocation on either cut-carrying
//! channel, which is what let the two quiet rows above be measured at all),
//! `Withholding` (per-peer, per-kind silence, which no severance models
//! because a severance is symmetric and curable), `Replaying` (the first
//! stateful lie, and the reason `Voice` is a trait), and their composition.
//! Reordering is deliberately absent: the fabric's scheduler already reaches
//! every interleaving, so a reordering voice would duplicate transport the
//! harness owns rather than add adversary power.
//! Two exhibits, because the lies are not peers.
//! [`withholding_from_one_peer_freezes_the_whole_fleet`] shows that
//! withholding *dominates*: one station declining to report to one peer
//! freezes the roster-wide meet and nothing anywhere seals, so composed with
//! anything it wins first and masks the rest. The composition that reaches
//! the seal is therefore replay plus equivocation
//! ([`a_composed_adversary_still_cannot_fold_divergent_state`]), which holds
//! the line that matters: members either agree or refuse, and none folds a
//! base its peers reject. Liveness is expressly not claimed in either.
//!
//! # A note to whoever hardens this further
//!
//! The rows are of two kinds and they age differently. The *positive* rows
//! (the report and confirmation channels, and the sufficiency bound) are
//! laws: if one of them ever fails, the protocol lost a defense. The
//! *characterization* rows on the adoption channel pin the divergence as
//! something that happens, not as something guaranteed, and
//! [`an_understated_adoption_diverges_the_seal_record`] asserts the split it
//! describes. If a future change ever makes a local door able to refuse an
//! equivocated report, this module is **expected to fail**, and that failure
//! is the hardening landing rather than a regression. Rewrite the table
//! then; do not restore the assertions.

use crate::metis::dot::RawDot;
extern crate alloc;

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::num::NonZeroUsize;

use crate::kairos::Kairos;
use crate::metis::tests::support::dot as d;
use crate::metis::{
    Cut, Dot, EpochAddress, EpochRefusal, Epochs, SealedEpoch, Stability, VersionVector, Vouched,
};

use super::fabric::{
    Equivocator, Fabric, ForkedAdoption, ForkedCut, Note, Replaying, Then, Withholding,
};
use super::replica::Replica;
use super::{act, crash, fleet_of, resync};

const ROSTER: [u32; 3] = [1, 2, 3];
/// The declaring station's dot, one above the base cut's ceiling for it.
/// Kept in its raw spelling because [`EpochAddress::try_from_parts`] reads
/// a raw pair; [`declaration_dot`] is the identity form (ruling R-91).
const DECLARATION: (u32, u64) = (1, 2);
/// The liar, and the adoption counter it truthfully holds.
const LIAR: u32 = 3;
/// The roster minus the liar.
const SURVIVING: [u32; 2] = [1, 2];
const LIAR_TRUTH: u64 = 1;

/// The declaration's identity spelling.
fn declaration_dot() -> Dot {
    d(DECLARATION.0, DECLARATION.1)
}

/// The liar's own dot, at the counter it truthfully holds.
fn liar_dot(counter: u64) -> Dot {
    d(LIAR, counter)
}

fn vector(pairs: &[(u32, u64)]) -> VersionVector {
    let mut vector = VersionVector::new();
    for &(station, counter) in pairs {
        vector.observe(station, counter);
    }
    vector
}

fn base() -> Cut {
    Cut::from_witnessed(vector(&[(1, 1), (2, 1), (3, 1)]))
}

fn delivered() -> Cut {
    Cut::from_witnessed(vector(&[(1, 2), (2, 1), (3, 1)]))
}

fn address() -> EpochAddress {
    EpochAddress::try_from_parts(1, DECLARATION).expect("a well-formed address")
}

/// Drives one honest machine through a whole round, folding `liar_says` as
/// the liar's adoption counter, and returns the machine with whatever it
/// sealed.
///
/// Every input but that one counter is identical across calls, so any
/// difference in outcome is attributable to the lie alone.
fn round(own: u32, own_counter: u64, liar_says: u64) -> (Epochs, Option<SealedEpoch>) {
    let mut stability = Stability::new(ROSTER);
    for &station in &ROSTER {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &base()))
            .expect("on roster");
    }
    let mut epochs = Epochs::new(ROSTER, NonZeroUsize::new(2).expect("positive"));

    let declaration = epochs
        .declare(
            declaration_dot(),
            Kairos::new(2, 0, 1, 0u16),
            &stability,
            &Cut::bottom(),
        )
        .expect("the settled watermark licenses the declaration");
    let epoch = declaration.address();

    for &station in &ROSTER {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &delivered()))
            .expect("on roster");
        epochs
            .confirm(epoch, &Vouched::trust(station, delivered()))
            .expect("a confirmation for the delivered declaration");
    }
    let _ = epochs
        .adopt(own, own_counter, &stability)
        .expect("the confirmation round is complete under the watermark");

    for &station in &ROSTER {
        if station == own {
            continue;
        }
        let counter = if station == LIAR {
            liar_says
        } else {
            delivered().as_vector().get(station)
        };
        epochs
            .adopt_report(epoch, &Vouched::trust(station, counter))
            .expect("an adoption report for a delivered candidate");
    }

    let sealed = epochs.try_seal(&stability).cloned();
    (epochs, sealed)
}

mod adoption;
mod confirmation;
mod departure;
mod recorded;
mod stability;
