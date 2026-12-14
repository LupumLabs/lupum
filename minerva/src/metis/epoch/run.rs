extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::vec::Vec;
use core::num::{NonZeroU64, NonZeroUsize};

use crate::kairos::Kairos;
use crate::metis::stability::UnknownStation;
use crate::metis::{
    CandidateContentCommitment, CandidateReference, Cut, Dot, RawDot, Stability, VersionVector,
};

use super::eviction::{DeclaredMembership, SealedMembership};
use super::{
    Adopted, Candidates, Declaration, EpochAddress, EpochRefusal, Epochs, Round, SealedEpoch,
    Vouched, Window,
};

impl Epochs {
    /// Creates a crash-only record over the founding roster, retaining the last
    /// `horizon` sealed recognizers. Duplicate roster ids collapse. The
    /// roster then widens only at an admission-bearing seal (PRD 0028 R1).
    ///
    /// The bound is mechanism; its value is the caller's transport fact.
    #[must_use]
    pub fn new(roster: impl IntoIterator<Item = u32>, horizon: NonZeroUsize) -> Self {
        let roster: BTreeSet<u32> = roster.into_iter().collect();
        Self {
            profile: super::ProfileState::CrashOnly,
            family: roster.clone(),
            roster,
            horizon,
            generation: NonZeroU64::MIN,
            window: None,
            lineage: VecDeque::new(),
            arrival: None,
            departure: None,
        }
    }

    /// Creates a recorded-profile machine over the founding roster.
    ///
    /// The profile is immutable. Every candidate is content-bound and every
    /// completed departure must ride its declaration and seal.
    #[must_use]
    pub fn recorded(roster: impl IntoIterator<Item = u32>, horizon: NonZeroUsize) -> Self {
        let mut epochs = Self::new(roster, horizon);
        epochs.profile = super::ProfileState::Recorded {
            candidates: BTreeMap::new(),
        };
        epochs
    }

    /// The immutable protocol profile selected for this machine.
    #[must_use]
    pub const fn profile(&self) -> super::EpochProfile {
        self.profile.kind()
    }

    /// Mints a declaration over the tracker's witnessed watermark and opens
    /// the window with it as the provisional candidate.
    ///
    /// `dot` is minted off the causal context exactly as any write's dot is;
    /// `rank` is the winner rule's leading component. `basis` is the
    /// generation's base frontier, bottom for a first epoch born empty and
    /// the seal annex's gap-free floor thereafter. The watermark must have
    /// risen to it or the declaration is vacuous. The returned
    /// declaration is the caller's to replicate; this replica has trivially
    /// delivered its own.
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::WindowOpen`] while a delivered declaration is
    /// unsealed; [`EpochRefusal::Unwitnessed`] when the tracker has no
    /// witnessed cut; [`EpochRefusal::Unrisen`] when that cut does not cover
    /// `basis`; [`EpochRefusal::InactiveDeclarationStation`] for a minter
    /// outside the active family; [`EpochRefusal::StaleDeclaration`] for a dot the
    /// cut already covers.
    pub fn declare(
        &mut self,
        dot: Dot,
        rank: Kairos,
        stability: &Stability,
        basis: &Cut,
    ) -> Result<Declaration, EpochRefusal> {
        self.require_profile(super::EpochProfile::CrashOnly)?;
        let declaration =
            self.build_declaration(dot, rank, stability, basis, &VersionVector::new())?;
        self.install_local_declaration(declaration.clone());
        Ok(declaration)
    }

    /// Mints and content-binds a declaration in the recorded profile.
    ///
    /// `basis` must bind the exact newest seal and its current opening frontier.
    /// Retired departure coordinates come from this frontier, never from the
    /// preceding plane's sealed join.
    ///
    /// `bind` runs after all declaration validation and before any machine
    /// mutation. It computes the carrier-owned commitment over the exact
    /// immutable declaration plus the carrier scope outside this crate.
    ///
    /// # Errors
    ///
    /// Returns the declaration refusals documented by [`Self::declare`].
    /// [`EpochRefusal::ProfileMismatch`] selects the wrong profile door;
    /// [`EpochRefusal::BasisMismatch`] rejects a different predecessor record.
    /// [`EpochRefusal::DepartureVoiceMismatch`] prevents one station from
    /// spending another's departure fence. [`EpochRefusal::DepartureIncomplete`]
    /// and [`EpochRefusal::DepartureNotActivated`] require a completed round
    /// installed into stability. [`EpochRefusal::DepartureSubstitutionMismatch`],
    /// [`EpochRefusal::DepartureRosterMismatch`],
    /// [`EpochRefusal::DepartureFamilyMismatch`], and
    /// [`EpochRefusal::DepartureFamilySizeMismatch`] reject tracker state that
    /// differs from the declaration's exact survivor family.
    pub fn declare_recorded(
        &mut self,
        dot: Dot,
        rank: Kairos,
        stability: &Stability,
        basis: &super::EpochBasis,
        bind: impl FnOnce(&Declaration) -> CandidateContentCommitment,
    ) -> Result<(Declaration, CandidateReference), EpochRefusal> {
        self.require_profile(super::EpochProfile::Recorded)?;
        let opening = self.recorded_basis(basis)?;
        let carried = self.departure_join(opening);
        let declaration = self.build_declaration(dot, rank, stability, opening, &carried)?;
        let content = bind(&declaration);
        let reference = CandidateReference::new(declaration.address(), content);
        self.profile.bind(declaration.address(), content);
        self.install_local_declaration(declaration.clone());
        Ok((declaration, reference))
    }

    fn build_declaration(
        &self,
        dot: Dot,
        rank: Kairos,
        stability: &Stability,
        basis: &Cut,
        carried: &VersionVector,
    ) -> Result<Declaration, EpochRefusal> {
        if !self.family.contains(&dot.station()) {
            return Err(EpochRefusal::InactiveDeclarationStation {
                station: dot.station(),
            });
        }
        if let Some(window) = &self.window {
            return Err(EpochRefusal::WindowOpen {
                open: window
                    .fixed
                    .as_ref()
                    .map(super::LatchedWinner::address)
                    .or_else(|| window.candidates.keys().next().copied())
                    .unwrap_or_else(|| EpochAddress::new(self.generation, dot)),
            });
        }
        let cut = stability.watermark_cut().ok_or(EpochRefusal::Unwitnessed)?;
        if let Some(refusal) = Self::unrisen(basis, &cut) {
            return Err(refusal);
        }
        let ceiling = cut.as_vector().get(dot.station());
        let address = EpochAddress::new(self.generation, dot);
        if dot.counter() <= ceiling {
            return Err(EpochRefusal::StaleDeclaration { dot, ceiling });
        }
        // The tagging license (PRD 0028 R2): the boundary rides exactly
        // when this machine holds its round complete and no member of the
        // round's family is attested-departed: a precondition evaluated
        // on own state, never a duty a drive loop can break by working
        // normally. An open round's base is this machine's newest seal by
        // invariant (every seal ends the round), so no base or roster
        // re-check exists to disagree with `deliver`'s. The attestation
        // half is the freeze, enforced at both doors: a departed
        // identity's word cannot arrive (`fold_endorsement`), and a word
        // it left behind cannot be spent (`declare`): the arrival
        // re-agrees over a later base with the surviving family.
        let membership = if self.profile.kind() == super::EpochProfile::Recorded {
            match self.departure.as_ref() {
                Some(round) => {
                    if round.own() != dot.station() {
                        return Err(EpochRefusal::DepartureVoiceMismatch {
                            held: round.own(),
                            station: dot.station(),
                        });
                    }
                    let departed =
                        round
                            .sealed()
                            .ok_or_else(|| EpochRefusal::DepartureIncomplete {
                                station: round.station(),
                            })?;
                    let held = super::RecordedEviction::from_departed(departed);
                    let attested = stability.attested(held.station());
                    if attested != Some(held.bound()) {
                        return Err(EpochRefusal::DepartureNotActivated { held, attested });
                    }
                    Some(DeclaredMembership::Eviction(held))
                }
                None => self.arrival_tag(stability),
            }
        } else {
            self.arrival_tag(stability)
        };
        if self.profile.kind() == super::EpochProfile::Recorded {
            let substitution = membership.as_ref().and_then(|membership| match membership {
                DeclaredMembership::Eviction(eviction) => Some(*eviction),
                DeclaredMembership::Admission { .. } => None,
            });
            self.require_recorded_substitution(stability, substitution, carried)?;
        }
        Ok(Declaration {
            address,
            rank,
            cut,
            membership,
        })
    }

    fn arrival_tag(&self, stability: &Stability) -> Option<DeclaredMembership> {
        self.arrival
            .as_ref()
            .filter(|round| {
                round.complete()
                    && round
                        .family()
                        .all(|station| stability.attested(station).is_none())
            })
            .map(|round| DeclaredMembership::Admission {
                admission: round.admission().clone(),
                commitment: round.commitment(),
            })
    }

    fn install_local_declaration(&mut self, declaration: Declaration) {
        let dot = declaration.dot();
        let substitution = declaration.eviction();
        self.window = Some(Window {
            candidates: Candidates::one(declaration, Round::over(&self.family)),
            protocol: BTreeSet::from([dot]),
            confirmations: Round::over(&self.family),
            substitution,
            fixed: None,
            adopted: false,
        });
    }

    /// Folds a peer's declaration: a new candidate while the round is open,
    /// an absorbed duplicate once it is known or sealed.
    ///
    /// Opens the window if none is open. A redelivered declaration of an
    /// epoch still inside the horizon absorbs as a duplicate; older than
    /// that is outside the contract the caller declared. `basis` is the
    /// same deterministic value an honest declarer holds, so the risen
    /// refusal is identical at every member.
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::WindowOpen`] for an unknown candidate arriving after
    /// this replica saw the confirmation round complete: that round proves
    /// no lawful concurrent declaration remains undelivered, so the arrival
    /// is a violation rather than something to absorb.
    /// [`EpochRefusal::Unrisen`] for a candidate whose cut does not cover
    /// `basis`, which would open a window no replica can adopt.
    /// [`EpochRefusal::InactiveDeclarationStation`] for a minter outside the
    /// active family. [`EpochRefusal::StaleDeclaration`] for a dot the delivered
    /// cut already covers. [`EpochRefusal::AddressMiss`] and
    /// [`EpochRefusal::BeyondHorizon`] locating the address against the
    /// retained lineage. [`EpochRefusal::AdmissionBaseDiscord`] and
    /// [`EpochRefusal::AdmissionAlreadyPresent`] validating a carried
    /// membership boundary against the agreed inputs.
    pub fn deliver(
        &mut self,
        declaration: Declaration,
        stability: &Stability,
        basis: &Cut,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::CrashOnly)?;
        self.deliver_inner(declaration, None, stability, basis, &VersionVector::new())
    }

    /// Folds a content-bound declaration into a recorded-profile window.
    ///
    /// `basis` must come from the current plane's consignment or trusted restore.
    ///
    /// The commitment is fixed before the declaration can influence either
    /// report round. An eviction must exactly match this machine's completed
    /// durable departure; omission and disagreement are typed refusals.
    ///
    /// # Errors
    ///
    /// Returns the declaration-entry refusals documented by [`Self::deliver`].
    /// [`EpochRefusal::ProfileMismatch`] selects the wrong profile door, and
    /// [`EpochRefusal::CandidateContentMismatch`] rejects a duplicate whose
    /// commitment differs from the candidate already held.
    /// [`EpochRefusal::DepartureIncomplete`],
    /// [`EpochRefusal::UnassentedEviction`],
    /// [`EpochRefusal::EvictionRequired`], and
    /// [`EpochRefusal::EvictionMismatch`] require the declaration to match a
    /// completed machine-held round exactly.
    /// [`EpochRefusal::DepartureNotActivated`],
    /// [`EpochRefusal::DepartureSubstitutionMismatch`],
    /// [`EpochRefusal::DepartureRosterMismatch`],
    /// [`EpochRefusal::DepartureFamilyMismatch`], and
    /// [`EpochRefusal::DepartureFamilySizeMismatch`] reject stability state
    /// inconsistent with that exact substitution.
    pub fn deliver_recorded(
        &mut self,
        declaration: Declaration,
        content: CandidateContentCommitment,
        stability: &Stability,
        basis: &super::EpochBasis,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::Recorded)?;
        let opening = self.recorded_basis(basis)?;
        let carried = self.departure_join(opening);
        self.deliver_inner(declaration, Some(content), stability, opening, &carried)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "candidate entry preserves the established validation and ordering surface"
    )]
    fn deliver_inner(
        &mut self,
        declaration: Declaration,
        content: Option<CandidateContentCommitment>,
        stability: &Stability,
        basis: &Cut,
        carried: &VersionVector,
    ) -> Result<(), EpochRefusal> {
        let profile = self.profile.kind();
        if profile == super::EpochProfile::CrashOnly && declaration.eviction().is_some() {
            return Err(EpochRefusal::ProfileMismatch {
                configured: super::EpochProfile::CrashOnly,
                required: super::EpochProfile::Recorded,
            });
        }
        let dot = declaration.dot();
        if !self.family.contains(&dot.station()) {
            return Err(EpochRefusal::InactiveDeclarationStation {
                station: dot.station(),
            });
        }
        let address = declaration.address();
        if self.lineage.iter().any(|sealed| sealed.contains(address)) {
            return Ok(());
        }
        // The named epoch is this address by the guard: a retained seal at
        // the same generation whose join already covers this very dot.
        if self.lineage.iter().any(|sealed| {
            sealed.declaration.generation() == address.generation()
                && sealed.sealed_join.get(dot.station()) >= dot.counter()
        }) {
            return Err(EpochRefusal::AddressMiss {
                epoch: address,
                dot: dot.into(),
            });
        }
        if address.generation() < self.generation.get() {
            return Err(EpochRefusal::BeyondHorizon { epoch: address });
        }
        if address.generation() > self.generation.get() {
            return Err(EpochRefusal::AddressMiss {
                epoch: address,
                dot: dot.into(),
            });
        }
        if profile == super::EpochProfile::Recorded {
            self.validate_recorded_eviction(&declaration, stability, carried)?;
        }
        if let Some(refusal) = Self::unrisen(basis, &declaration.cut) {
            return Err(refusal);
        }
        let ceiling = declaration.cut.as_vector().get(dot.station());
        if dot.counter() <= ceiling {
            return Err(EpochRefusal::StaleDeclaration { dot, ceiling });
        }
        // A carried boundary is validated on agreed inputs only: the
        // predecessor record's address and the roster, both derived from
        // the lineage: so every honest replica refuses an invalid
        // tagged candidate identically, at this door, before it can enter
        // any candidate set (PRD 0028 R2). Honest machines cannot mint
        // one: `declare` tags from a round whose base and joiners passed
        // the same checks, so these refusals price a liar, not a race.
        if let Some(admission) = declaration.admission() {
            let sealed = self.lineage.back().map(SealedEpoch::declaration);
            if sealed != Some(admission.base()) {
                return Err(EpochRefusal::AdmissionBaseDiscord {
                    offered: admission.base(),
                    sealed,
                });
            }
            if let Some(station) = admission
                .joiners()
                .find(|station| self.roster.contains(station))
            {
                return Err(EpochRefusal::AdmissionAlreadyPresent { station });
            }
        }
        match &mut self.window {
            None => {
                if let Some(content) = content {
                    self.profile.bind(address, content);
                }
                let substitution = declaration.eviction();
                self.window = Some(Window {
                    candidates: Candidates::one(declaration, Round::over(&self.family)),
                    protocol: BTreeSet::from([dot]),
                    confirmations: Round::over(&self.family),
                    substitution,
                    fixed: None,
                    adopted: false,
                });
            }
            Some(window) => {
                if window.candidates.contains(&declaration.address()) {
                    if let Some(offered) = content {
                        self.require_candidate_content(address, offered, dot.into())?;
                    }
                    return Ok(());
                }
                // Receipt recording is verdict-independent: a causally
                // later declaration is refused here in one arrival order
                // and displaced in the other, but its dot reached this
                // replica either way, and the seal's ledger must read the
                // same whichever order the fabric chose.
                let _ = window.protocol.insert(dot);
                if let Some(&open) = window
                    .candidates
                    .keys()
                    .find(|&&candidate| declaration.covers(candidate.declaration()))
                {
                    return Err(EpochRefusal::WindowOpen { open });
                }
                Self::latch_winner(window, stability, profile, carried);
                if let Some(open) = &window.fixed {
                    return Err(EpochRefusal::WindowOpen {
                        open: open.address(),
                    });
                }
                let later: Vec<EpochAddress> = window
                    .candidates
                    .values()
                    .filter_map(|held| held.covers(dot).then_some(held.address()))
                    .collect();
                for displaced in later {
                    window.candidates.remove(&displaced);
                    self.profile.remove(displaced);
                }
                if let Some(content) = content {
                    self.profile.bind(address, content);
                }
                window
                    .candidates
                    .insert(declaration, Round::over(&self.family));
            }
        }
        Ok(())
    }

    fn validate_recorded_eviction(
        &self,
        declaration: &Declaration,
        stability: &Stability,
        carried: &VersionVector,
    ) -> Result<(), EpochRefusal> {
        let offered = declaration.eviction();
        let held = match self.departure.as_ref() {
            None => None,
            Some(round) => {
                let departed = round
                    .sealed()
                    .ok_or_else(|| EpochRefusal::DepartureIncomplete {
                        station: round.station(),
                    })?;
                Some(super::RecordedEviction::from_departed(departed))
            }
        };
        match (offered, held) {
            (None, None) => Ok(()),
            (Some(offered), None) => Err(EpochRefusal::UnassentedEviction { offered }),
            (None, Some(held)) => Err(EpochRefusal::EvictionRequired { held }),
            (Some(offered), Some(held)) if offered == held => {
                let attested = stability.attested(held.station());
                if attested != Some(held.bound()) {
                    return Err(EpochRefusal::DepartureNotActivated { held, attested });
                }
                if let Some(window) = &self.window
                    && window.substitution != Some(offered)
                {
                    return Err(EpochRefusal::EvictionMismatch {
                        offered,
                        held: window.substitution.unwrap_or(held),
                    });
                }
                Ok(())
            }
            (Some(offered), Some(held)) => Err(EpochRefusal::EvictionMismatch { offered, held }),
        }?;
        self.require_recorded_substitution(stability, offered, carried)
    }

    /// Folds a member's confirmation report: its delivered cut when the
    /// window's declaration reached it, addressed by the candidate it
    /// confirmed.
    ///
    /// The station is read out of the [`Vouched`] evidence rather than
    /// passed beside it. Repeated reports fold by join, and reports for a
    /// sealed epoch or a latched winner absorb.
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::AddressMiss`] for a report addressed to a
    /// declaration this replica has not delivered: the report outran its
    /// record, and redelivery cures it: or from outside the captured family.
    /// [`EpochRefusal::ConfirmationDoesNotCover`] when the reported cut
    /// omits the declaration it claims to confirm, which is what stops a
    /// minter hiding its own declaration.
    pub fn confirm(
        &mut self,
        epoch: EpochAddress,
        report: &Vouched<Cut>,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::CrashOnly)?;
        self.confirm_inner(epoch, report)
    }

    /// Folds a content-bound confirmation in the recorded profile.
    ///
    /// # Errors
    ///
    /// Refuses a profile or content mismatch and the same report defects as
    /// [`Self::confirm`].
    pub fn confirm_recorded(
        &mut self,
        candidate: CandidateReference,
        report: &Vouched<Cut>,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::Recorded)?;
        if self
            .lineage
            .iter()
            .any(|sealed| sealed.contains(candidate.address()))
        {
            return Ok(());
        }
        self.require_candidate_content(
            candidate.address(),
            candidate.content(),
            RawDot::new(report.by(), 0),
        )?;
        self.confirm_inner(candidate.address(), report)
    }

    fn confirm_inner(
        &mut self,
        epoch: EpochAddress,
        report: &Vouched<Cut>,
    ) -> Result<(), EpochRefusal> {
        let station = report.by();
        let delivered = report.claim();
        if self.lineage.iter().any(|sealed| sealed.contains(epoch)) {
            return Ok(());
        }
        let Some(window) = &mut self.window else {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, 0),
            });
        };
        if !window.candidates.contains(&epoch) {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, 0),
            });
        }
        if window.fixed.is_some() {
            return Ok(());
        }
        let declaration = epoch.declaration();
        let covered = delivered.as_vector().get(declaration.station());
        if covered < declaration.counter() {
            return Err(EpochRefusal::ConfirmationDoesNotCover {
                epoch,
                station,
                covered,
            });
        }
        window
            .confirmations
            .fold(station, delivered.as_vector())
            .map_err(|UnknownStation { station }| EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, 0),
            })
    }

    /// Adopts the fixed winner: the local half of the adoption round.
    ///
    /// Succeeds exactly when the confirmation round is complete under the
    /// witnessed watermark. Latches the winner, irrevocably from here on,
    /// and folds this replica's own report; the caller replicates the same
    /// report to its peers. Idempotent.
    ///
    /// `own_counter` is this station's high water at adoption: a measure,
    /// not an identity, and zero is lawful (a member that has minted
    /// nothing reports `0`). The pair is deliberately not a [`Dot`]
    /// (ruling R-91).
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::Unconfirmed`] while there is no complete winner state
    /// or the watermark has not covered the round's join, so nothing may mint
    /// natively yet.
    /// [`EpochRefusal::UnassentedAdmission`] for a tagged winner whose
    /// membership boundary this machine has not endorsed.
    /// [`EpochRefusal::AddressMiss`] for an adopter outside the round's family.
    pub fn adopt(
        &mut self,
        station: u32,
        own_counter: u64,
        stability: &Stability,
    ) -> Result<Adopted, EpochRefusal> {
        self.require_profile(super::EpochProfile::CrashOnly)?;
        self.adopt_inner(station, own_counter, stability, &VersionVector::new())
    }

    /// Adopts the fixed recorded-profile winner against its current basis and
    /// returns the content identity for the caller's report.
    ///
    /// # Errors
    ///
    /// Returns the adoption refusals documented by [`Self::adopt`].
    /// [`EpochRefusal::ProfileMismatch`] selects the wrong profile door;
    /// [`EpochRefusal::BasisMismatch`] rejects a different predecessor record.
    /// [`EpochRefusal::DepartureVoiceMismatch`] and
    /// [`EpochRefusal::UnassentedEviction`] prevent spending a foreign or
    /// absent departure round. [`EpochRefusal::DepartureSubstitutionMismatch`],
    /// [`EpochRefusal::DepartureRosterMismatch`],
    /// [`EpochRefusal::DepartureFamilyMismatch`], and
    /// [`EpochRefusal::DepartureFamilySizeMismatch`] reject stability state
    /// that differs from the window's frozen substitution. An
    /// [`EpochRefusal::AddressMiss`] also reports missing recorded candidate
    /// content after adoption.
    pub fn adopt_recorded(
        &mut self,
        station: u32,
        own_counter: u64,
        stability: &Stability,
        basis: &super::EpochBasis,
    ) -> Result<(Adopted, CandidateReference), EpochRefusal> {
        self.require_profile(super::EpochProfile::Recorded)?;
        let opening = self.recorded_basis(basis)?;
        let carried = self.departure_join(opening);
        let Some(substitution) = self.window.as_ref().map(|window| window.substitution) else {
            return Err(EpochRefusal::Unconfirmed);
        };
        self.require_recorded_substitution(stability, substitution, &carried)?;
        let adopted = self.adopt_inner(station, own_counter, stability, &carried)?;
        let address = adopted.address();
        let content = self
            .profile
            .content(address)
            .ok_or_else(|| EpochRefusal::AddressMiss {
                epoch: address,
                dot: RawDot::new(station, own_counter),
            })?;
        Ok((adopted, CandidateReference::new(address, content)))
    }

    #[allow(
        clippy::option_if_let_else,
        reason = "explicit matches stay within the pinned Aeneas subset"
    )]
    fn adopt_inner(
        &mut self,
        station: u32,
        own_counter: u64,
        stability: &Stability,
        carried: &VersionVector,
    ) -> Result<Adopted, EpochRefusal> {
        let profile = self.profile.kind();
        match profile {
            super::EpochProfile::CrashOnly => {}
            super::EpochProfile::Recorded => {
                if let Some(departure) = &self.departure
                    && departure.own() != station
                {
                    return Err(EpochRefusal::DepartureVoiceMismatch {
                        held: departure.own(),
                        station,
                    });
                }
            }
        }
        let Some(window) = &mut self.window else {
            return Err(EpochRefusal::Unconfirmed);
        };
        Self::latch_winner(window, stability, profile, carried);
        let Some(winner) = &window.fixed else {
            return Err(EpochRefusal::Unconfirmed);
        };
        let candidate = winner.declaration().clone();
        let winner = winner.address();
        // The declaration's single membership variant selects exactly one
        // local assent capability.
        match &candidate.membership {
            None => {}
            Some(DeclaredMembership::Admission {
                admission,
                commitment,
            }) => {
                let assented = self.arrival.as_ref().is_some_and(|round| {
                    round.own() == station
                        && round.admission() == admission
                        && round.commitment() == *commitment
                });
                if !assented {
                    return Err(EpochRefusal::UnassentedAdmission { winner });
                }
            }
            Some(DeclaredMembership::Eviction(required)) => {
                match profile {
                    super::EpochProfile::CrashOnly => {
                        return Err(EpochRefusal::ProfileMismatch {
                            configured: profile,
                            required: super::EpochProfile::Recorded,
                        });
                    }
                    super::EpochProfile::Recorded => {}
                }
                let assented = match &self.departure {
                    Some(departure) => match departure.sealed() {
                        Some(departed) => {
                            super::RecordedEviction::from_departed(departed) == *required
                        }
                        None => false,
                    },
                    None => false,
                };
                if !assented {
                    return Err(EpochRefusal::UnassentedEviction { offered: *required });
                }
            }
        }
        let own = Self::adoption_report(station, own_counter);
        let Some(folded) = window.candidates.fold_adoption(&winner, station, &own) else {
            return Err(EpochRefusal::Unconfirmed);
        };
        if let Err(UnknownStation { station }) = folded {
            return Err(EpochRefusal::AddressMiss {
                epoch: winner,
                dot: RawDot::new(station, 0),
            });
        }
        window.adopted = true;
        Ok(Adopted {
            declaration: candidate,
        })
    }

    /// Folds a peer's adoption report: its own-station cut at adoption,
    /// addressed by the candidate it adopted.
    ///
    /// The [`Vouched`] counter binds to the station that claimed it. This is
    /// the value the sealed join is built from, so every downstream digest
    /// and certificate rests on it transitively: which is why this door
    /// carries the grade.
    ///
    /// A report may arrive before this replica has seen the confirmation
    /// round complete; it folds into that candidate's own round. Once the
    /// winner fixes, only its round can seal.
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::AddressMiss`] for a report addressed to a
    /// declaration this replica has not delivered (redelivery cures), or
    /// from a station outside the active family.
    pub fn adopt_report(
        &mut self,
        epoch: EpochAddress,
        report: &Vouched<u64>,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::CrashOnly)?;
        self.adopt_report_inner(epoch, report)
    }

    /// Folds a content-bound adoption report in the recorded profile.
    ///
    /// # Errors
    ///
    /// Refuses a profile or content mismatch and the same report defects as
    /// [`Self::adopt_report`].
    pub fn adopt_report_recorded(
        &mut self,
        candidate: CandidateReference,
        report: &Vouched<u64>,
    ) -> Result<(), EpochRefusal> {
        self.require_profile(super::EpochProfile::Recorded)?;
        if self
            .lineage
            .iter()
            .any(|sealed| sealed.contains(candidate.address()))
        {
            return Ok(());
        }
        self.require_candidate_content(
            candidate.address(),
            candidate.content(),
            RawDot::new(report.by(), *report.claim()),
        )?;
        self.adopt_report_inner(candidate.address(), report)
    }

    fn adopt_report_inner(
        &mut self,
        epoch: EpochAddress,
        report: &Vouched<u64>,
    ) -> Result<(), EpochRefusal> {
        let station = report.by();
        let own_counter = *report.claim();
        if self.lineage.iter().any(|sealed| sealed.contains(epoch)) {
            return Ok(());
        }
        let Some(window) = &mut self.window else {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, own_counter),
            });
        };
        if !window.candidates.contains(&epoch) {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, own_counter),
            });
        }
        let mut own = VersionVector::new();
        own.observe(station, own_counter);
        let Some(folded) = window.candidates.fold_adoption(&epoch, station, &own) else {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: RawDot::new(station, own_counter),
            });
        };
        folded.map_err(|UnknownStation { station }| EpochRefusal::AddressMiss {
            epoch,
            dot: RawDot::new(station, own_counter),
        })
    }

    /// Fires the seal if the adoption round is complete under the witnessed
    /// watermark: the window closes, the candidate set and sealed join
    /// retire into the lineage as the epoch's duplicate recognizer, and the
    /// horizon truncates the oldest entry.
    ///
    /// This is the crash-only door. Recorded machines use
    /// [`Self::try_seal_recorded`] with the current consignment basis.
    /// Returns `None` for the wrong profile, an incomplete round, or a
    /// watermark below its join.
    ///
    /// **A returned record is not a certifiable one.** It means this
    /// replica's rounds completed, not that its peers hold the same record;
    /// [`EpochShadow::consign`](crate::metis::EpochShadow::consign) is where
    /// that is caught, and is why it and not this door mints [`Consigned`](super::Consigned).
    /// What the seal *does* establish is that no old-addressed delta can
    /// lawfully remain in flight, which is what licenses dropping the shadow.
    ///
    /// At `u64::MAX`, no successor generation is representable. This terminal
    /// refusal runs before any mutation, including winner fixation.
    pub fn try_seal(&mut self, stability: &Stability) -> Option<&SealedEpoch> {
        self.require_profile(super::EpochProfile::CrashOnly).ok()?;
        self.seal_inner(stability, &VersionVector::new())
    }

    /// Seals a recorded window against its exact current-plane basis.
    ///
    /// Returns `None` for a foreign basis, mismatched tracker, incomplete round,
    /// or terminal generation. Like [`Self::try_seal`], success retires a plane;
    /// it does not earn consignment authority for the plane that follows.
    pub fn try_seal_recorded(
        &mut self,
        stability: &Stability,
        basis: &super::EpochBasis,
    ) -> Option<&SealedEpoch> {
        self.require_profile(super::EpochProfile::Recorded).ok()?;
        let opening = self.recorded_basis(basis).ok()?;
        let carried = self.departure_join(opening);
        let substitution = self.window.as_ref()?.substitution;
        self.require_recorded_substitution(stability, substitution, &carried)
            .ok()?;
        self.seal_inner(stability, &carried)
    }

    fn seal_inner(
        &mut self,
        stability: &Stability,
        carried: &VersionVector,
    ) -> Option<&SealedEpoch> {
        let next = self.generation.checked_add(1)?;
        let profile = self.profile.kind();
        let window = self.window.as_mut()?;
        Self::latch_winner(window, stability, profile, carried);
        let winner = window.fixed.as_ref()?.address();
        if !window.adopted {
            return None;
        }
        let join = window
            .candidates
            .adoption_round(&winner)?
            .join_when_complete(stability, profile, window.substitution, carried)?;
        let watermark = stability.watermark_cut()?;
        if !join
            .partial_cmp(watermark.as_vector())
            .is_some_and(core::cmp::Ordering::is_le)
        {
            return None;
        }
        // The record carries its winner's sole membership act, or nothing.
        let membership = window
            .candidates
            .get(&winner)
            .and_then(|declaration| match &declaration.membership {
                None => None,
                Some(DeclaredMembership::Admission { admission, .. }) => {
                    Some(SealedMembership::Admission(admission.clone()))
                }
                Some(DeclaredMembership::Eviction(eviction)) => {
                    Some(SealedMembership::Eviction(*eviction))
                }
            });
        self.lineage.push_back(SealedEpoch {
            profile,
            declaration: winner,
            // Retained raw: the set is complete, not merely
            // order-insensitive (`docs/metis-epoch-entry-doors.adoc`).
            candidates: window.candidates.keys().copied().collect(),
            // Canonicalized against the join, which is what separates a
            // receipt delivered everywhere from one that reached only some
            // members and would diverge the consignment contexts.
            protocol: window
                .protocol
                .iter()
                .copied()
                .filter(|dot| join.get(dot.station()) >= dot.counter())
                .collect(),
            sealed_join: join,
            membership: membership.clone(),
        });
        self.window = None;
        self.profile.clear_candidates();
        self.generation = next;
        // Membership acts apply only after the record exists. The permanent
        // roster widens on admission; eviction narrows only the active family.
        if let Some(SealedMembership::Admission(admission)) = &membership {
            self.roster.extend(admission.joiners());
            self.family.extend(admission.joiners());
        }
        if let Some(SealedMembership::Eviction(eviction)) = membership {
            let removed = self.family.remove(&eviction.station());
            debug_assert!(removed, "eviction declarations are validated before entry");
            self.departure = None;
        }
        self.arrival = None;
        while self.lineage.len() > self.horizon.get() {
            let _ = self.lineage.pop_front();
        }
        self.lineage.back()
    }

    /// Answers old-addressed traffic against the retained lineage: the
    /// duplicate contract (R6).
    ///
    /// `Ok(())` is the duplicate verdict: the dot is covered by its epoch's
    /// sealed join, so it was delivered everywhere before the seal and the
    /// delta absorbs as a no-op, before and after the seal identically.
    ///
    /// # Errors
    ///
    /// [`EpochRefusal::WindowOpen`] while the named epoch's window is still
    /// open (the delta is window traffic: judge it in the old epoch's
    /// shadow, stage three's territory, not here);
    /// [`EpochRefusal::AddressMiss`] for a dot above the sealed join (a
    /// roster violation or a replay from outside the lawful window); and
    /// [`EpochRefusal::BeyondHorizon`] for an epoch below the retained
    /// lineage, where duplicate can no longer be told from violation and
    /// the machine refuses to guess.
    pub fn recognize(&self, epoch: EpochAddress, dot: Dot) -> Result<(), EpochRefusal> {
        if let Some(window) = &self.window
            && window.candidates.contains(&epoch)
        {
            return Err(EpochRefusal::WindowOpen {
                open: window
                    .fixed
                    .as_ref()
                    .map_or(epoch, super::LatchedWinner::address),
            });
        }
        match self.lineage.iter().find(|sealed| sealed.contains(epoch)) {
            Some(sealed) if sealed.sealed_join.get(dot.station()) >= dot.counter() => Ok(()),
            Some(_) => Err(EpochRefusal::AddressMiss {
                epoch,
                dot: dot.into(),
            }),
            None => Err(EpochRefusal::BeyondHorizon { epoch }),
        }
    }

    /// The open window's candidates, ascending by dot: the provisional
    /// declaration and everything concurrent with it, empty when no window
    /// is open. Losers stay visible until the seal rather than being
    /// silently dropped.
    pub fn candidates(&self) -> impl Iterator<Item = &Declaration> {
        self.window
            .iter()
            .flat_map(|window| window.candidates.values())
    }

    /// The locally latched winner, `Some` once this replica has observed
    /// the confirmation round complete under the delivery watermark.
    /// Irrevocable from that observation on.
    #[must_use]
    pub fn fixed(&self) -> Option<&Declaration> {
        let window = self.window.as_ref()?;
        window.fixed.as_ref().map(super::LatchedWinner::declaration)
    }

    /// Whether this replica has adopted the open window's winner.
    #[must_use]
    pub fn adopted(&self) -> bool {
        self.window.as_ref().is_some_and(|window| window.adopted)
    }

    /// The retained sealed epochs, oldest first, at most the declared
    /// horizon.
    pub fn sealed(&self) -> impl Iterator<Item = &SealedEpoch> {
        self.lineage.iter()
    }

    /// The next window's lineage generation, advanced only at seal. The
    /// live mirror of the snapshot's `generation`, without materializing a
    /// checkpoint to learn one number.
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation.get()
    }

    /// The current generation's roster, ascending: the founding roster
    /// plus every admission a retained seal carried: so a caller
    /// validating a proof or certificate against its configured family
    /// reads the machine directly.
    pub fn roster(&self) -> impl Iterator<Item = u32> + '_ {
        self.roster.iter().copied()
    }

    /// The current generation's active family, ascending.
    pub fn family(&self) -> impl Iterator<Item = u32> + '_ {
        self.family.iter().copied()
    }

    /// The retained-recognizer horizon, as declared at construction.
    #[must_use]
    pub const fn horizon(&self) -> NonZeroUsize {
        self.horizon
    }

    /// The newest retained sealed recognizer, when any generation has
    /// sealed within the horizon.
    ///
    /// Two reads ride on this one door. First, it is the in-band
    /// freshness floor (ruling R-69). The floor is stated in checkpoint
    /// terms, because an installable checkpoint names its *successor*
    /// generation while a seal names its completed one. A returning
    /// member refuses any checkpoint whose successor generation is at
    /// or below its own newest seal's, equivalently below the live
    /// [`Self::generation`] read. Without that floor, an equal-labeled
    /// pre-seal checkpoint rolls the member back across its durable
    /// seal. Second, it is the deterministic re-entry pivot after a
    /// caller crashes between its durable seal and its checkpoint mint
    /// (ruling R-76). Rehydration has already re-proven the retained
    /// lineage, and this read hands back the recognizer the interrupted
    /// mint consumed live: a read of re-proven state, never a second
    /// mint. `try_seal` remains the one live door and the affine
    /// adoption witness stays re-earned.
    #[must_use]
    pub fn newest_sealed(&self) -> Option<&SealedEpoch> {
        self.lineage.back()
    }

    /// The risen half of the R1 license (ruling R-40): the first basis
    /// entry `cut` leaves uncovered, as the typed refusal, or `None` when
    /// the cut covers the basis (coverage is inclusive: a cut exactly at
    /// the basis is risen). Canonical vector form means only genuinely
    /// required stations are walked.
    fn unrisen(basis: &Cut, cut: &Cut) -> Option<EpochRefusal> {
        basis.as_vector().iter().find_map(|(station, required)| {
            let witnessed = cut.as_vector().get(station);
            (witnessed < required).then_some(EpochRefusal::Unrisen {
                station,
                required,
                witnessed,
            })
        })
    }

    fn adoption_report(station: u32, own_counter: u64) -> VersionVector {
        let mut own = VersionVector::new();
        own.observe(station, own_counter);
        own
    }

    const fn require_profile(&self, required: super::EpochProfile) -> Result<(), EpochRefusal> {
        let configured = self.profile.kind();
        match (configured, required) {
            (super::EpochProfile::CrashOnly, super::EpochProfile::CrashOnly)
            | (super::EpochProfile::Recorded, super::EpochProfile::Recorded) => Ok(()),
            (configured, required) => Err(EpochRefusal::ProfileMismatch {
                configured,
                required,
            }),
        }
    }

    fn require_candidate_content(
        &self,
        epoch: EpochAddress,
        offered: CandidateContentCommitment,
        offender: RawDot,
    ) -> Result<(), EpochRefusal> {
        let Some(held) = self.profile.content(epoch) else {
            return Err(EpochRefusal::AddressMiss {
                epoch,
                dot: offender,
            });
        };
        if held == offered {
            Ok(())
        } else {
            Err(EpochRefusal::CandidateContentMismatch {
                epoch,
                held,
                offered,
            })
        }
    }

    fn require_recorded_substitution(
        &self,
        stability: &Stability,
        substitution: Option<super::RecordedEviction>,
        carried: &VersionVector,
    ) -> Result<(), EpochRefusal> {
        if let Some((station, expected_member)) = stability.roster_mismatch(&self.roster) {
            return Err(EpochRefusal::DepartureRosterMismatch {
                station,
                expected_member,
            });
        }
        self.require_recorded_family_members(stability, substitution, carried)?;
        let expected_survivors = match substitution {
            Some(_) => self.family.len() - 1,
            None => self.family.len(),
        };
        let survivors = stability.surviving_len();
        if expected_survivors == survivors {
            Ok(())
        } else {
            Err(EpochRefusal::DepartureFamilySizeMismatch {
                expected_survivors,
                survivors,
            })
        }
    }

    #[allow(clippy::option_if_let_else)]
    fn require_recorded_family_members(
        &self,
        stability: &Stability,
        substitution: Option<super::RecordedEviction>,
        carried: &VersionVector,
    ) -> Result<(), EpochRefusal> {
        for &station in &self.roster {
            let active = self.family.contains(&station);
            let expected = if active {
                match substitution {
                    Some(eviction) if eviction.station() == station => Some(eviction.bound()),
                    Some(_) | None => None,
                }
            } else {
                Some(carried.get(station))
            };
            let attested = stability.attested(station);
            if expected != attested {
                return Err(EpochRefusal::DepartureSubstitutionMismatch {
                    station,
                    expected,
                    attested,
                });
            }
            let expected_surviving = match (active, substitution) {
                (false, _) => false,
                (true, Some(eviction)) => eviction.station() != station,
                (true, None) => true,
            };
            let surviving = stability.is_surviving(station);
            if expected_surviving != surviving {
                return Err(EpochRefusal::DepartureFamilyMismatch {
                    station,
                    expected_surviving,
                    surviving,
                });
            }
        }
        Ok(())
    }

    fn recorded_basis<'a>(&self, basis: &'a super::EpochBasis) -> Result<&'a Cut, EpochRefusal> {
        if !basis.binds(self.lineage.back()) {
            return Err(EpochRefusal::BasisMismatch {
                expected: self.lineage.back().map(SealedEpoch::declaration),
                offered: basis.predecessor(),
            });
        }
        Ok(basis.opening())
    }

    fn departure_join(&self, opening: &Cut) -> VersionVector {
        opening
            .as_vector()
            .fold_observed(VersionVector::new(), |mut carried, station, bound| {
                if !self.family.contains(&station) {
                    carried.observe(station, bound);
                }
                carried
            })
    }

    /// Latches the winner if the confirmation round is complete under the
    /// tracker's witnessed watermark: the maximum candidate by the fixed
    /// public `(rank, dot)` rule. Monotone: once latched, never recomputed,
    /// so a straggling (join-raising) confirmation report can delay a
    /// latch but never move one.
    #[allow(clippy::manual_map)]
    fn latch_winner(
        window: &mut Window,
        stability: &Stability,
        profile: super::EpochProfile,
        carried: &VersionVector,
    ) {
        if window.fixed.is_some() {
            return;
        }
        let Some(join) = window.confirmations.join_when_complete(
            stability,
            profile,
            window.substitution,
            carried,
        ) else {
            return;
        };
        let Some(watermark) = stability.watermark_cut() else {
            return;
        };
        if !join.is_at_most(watermark.as_vector()) {
            return;
        }
        window.fixed = window.candidates.winner();
    }
}
