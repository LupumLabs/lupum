//! Zero-allocation anti-spiral campaign governance kernel for Charon/Aeneas extraction.
//!
//! This module compiles under `#![no_std]` with `--no-default-features --features campaign`
//! (zero heap allocation, zero collections, strictly safe Rust) and provides pure transition
//! predicates enforcing:
//! - phase-locked capability separation (`Triage` / `PaperRedTeam` / `Formalize` / `Escalated` / `Retired`);
//! - strict separation of duties (`Producer`, `Adjudicator`, `Owner`);
//! - monotonic headline progress accounting (conditional reductions, equivalences, and
//!   exception pruning count as zero progress and never reset stall budgets);
//! - hard review-debt ceilings (`pending_entries`, `unreviewed_loc`) clearable only by an
//!   admitted `Adjudicator`;
//! - sticky escalation latches on refuted fallbacks, equivalence collapses, newly discovered
//!   obstructions, and recorded turns that reach a review-debt or stall ceiling, clearable only
//!   by an `Owner`. Clearing a latch resets no counter. A refused request latches nothing.

/// Authority role exercising a campaign governance transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GovernanceRole {
    /// Worker producing proofs, code, or paper drafts.
    Producer,
    /// Independent reviewer, adversarial red-team checker, or formal verification gate.
    Adjudicator,
    /// Campaign owner holding unlock, escalation-resolution, and retirement authority.
    Owner,
}

/// Reason a campaign was paused behind a sticky escalation latch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EscalationKind {
    /// A fallback or shortcut route was refuted by a counterexample.
    FallbackRefuted {
        /// Numeric identifier of the refuted fallback or claim.
        fallback_id: u32,
    },
    /// A proposed intermediate target collapsed to equivalence with the open problem.
    EquivalenceCollapse,
    /// A new structural obstruction was registered that invalidates prior red-team passes.
    NewObstruction {
        /// Bit index (`0..64`) identifying the newly discovered obstruction control.
        bit: u8,
    },
    /// Paper red-team revision budget was exhausted without a passing sketch.
    PaperRevisionsExhausted,
    /// Review-debt ceiling tripped and requires adjudication or owner disposition.
    ReviewDebtLimit,
    /// Stall budget tripped without strict headline bound movement.
    StallLimit,
}

/// Lifecycle phase of a research or formalization campaign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CampaignPhase {
    /// Phase 0: grounding, inventory check, and numerical stress test (repo writes locked).
    Triage,
    /// Phase 1: paper proof sketch and adversarial red-team loop (repo writes locked).
    PaperRedTeam {
        /// Number of failed red-team revisions recorded so far.
        revision: u8,
    },
    /// Phase 2: repository write and formalization turns unlocked under debt and stall limits.
    Formalize,
    /// Execution paused pending explicit owner disposition.
    Escalated(EscalationKind),
    /// Terminal archived state for a retired branch.
    Retired,
}

/// Classification of one completed producer turn's output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ArtifactClass {
    /// Strictly improves the headline unconditional bound or closes a non-equivalent target.
    UnconditionalAdvance,
    /// Concrete counterexample or negative result refuting a claim or shortcut.
    Refutation,
    /// Paper or numerical diagnostic output during read-only phases.
    PaperDiagnostic,
    /// Conditional implication (`if X then Y`) without proving `X`: zero headline progress.
    ConditionalReduction,
    /// Target proved equivalent to the open problem: zero progress and triggers escalation.
    Equivalence,
    /// Pruning a restricted or polynomial subclass from an unbounded worst-case set.
    ExceptionPruning,
    /// Unreviewed scaffolding, bookkeeping, or helper infrastructure.
    Scaffolding,
}

/// Explicit owner decision resolving an escalation, unlocking formalization, or retiring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OwnerDecision {
    /// Transition from `Triage` into `PaperRedTeam { revision: 0 }`.
    BeginPaperPhase,
    /// Unlock `CampaignPhase::Formalize` once red-team and obstruction gates are satisfied.
    UnlockFormalize,
    /// Leave an active escalation for the specified phase, keeping every counter. The latch is
    /// cleared, or replaced if the phase is `Escalated`. `PaperRedTeam` needs an unspent revision
    /// budget, and `Formalize` also a red-team pass and every required obstruction discharged.
    ResumeToPhase(CampaignPhase),
    /// Permanently retire the branch.
    Retire,
}

/// Typed refusal returned when a campaign governance invariant blocks an action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CampaignRefusal {
    /// Repository write attempted outside `CampaignPhase::Formalize`.
    WritesLocked {
        /// Current lifecycle phase blocking writes.
        phase: CampaignPhase,
    },
    /// Caller lacks the authority role required for this transition.
    UnauthorizedRole {
        /// Authority role required by policy.
        required: GovernanceRole,
        /// Role actually presented.
        actual: GovernanceRole,
    },
    /// Sticky escalation latch is active pending owner disposition.
    EscalationRequired(EscalationKind),
    /// Unreviewed entry debt would exceed `max_pending_entries`.
    PendingEntriesExceeded {
        /// Current unreviewed entry count.
        pending: u32,
        /// Additional entries requested by this turn.
        requested: u32,
        /// Hard policy ceiling.
        max: u32,
    },
    /// Unreviewed lines of code would exceed `max_unreviewed_loc`.
    UnreviewedLocExceeded {
        /// Current unreviewed lines of code.
        unreviewed_loc: u64,
        /// Additional lines requested by this turn.
        requested_loc: u64,
        /// Hard policy ceiling.
        max: u64,
    },
    /// Consecutive non-advancing turns reached `max_stalled_turns`.
    StallTurnsExceeded {
        /// Current consecutive turns without strict headline advance.
        stalled_turns: u32,
        /// Hard policy ceiling.
        max: u32,
    },
    /// Cumulative non-advancing lines would exceed `max_stalled_loc`.
    StallLocExceeded {
        /// Current cumulative lines without strict headline advance.
        stalled_loc: u64,
        /// Additional lines requested by this turn.
        requested_loc: u64,
        /// Hard policy ceiling.
        max: u64,
    },
    /// Requested single-turn delta exceeds `max_turn_entries` or `max_turn_loc`.
    TurnDeltaTooLarge,
    /// Paper red-team revision cap exhausted; branch transitioned to `Retired`.
    PaperRevisionsExhausted {
        /// Revision count that exhausted the cap.
        revision: u8,
        /// Maximum permitted revisions.
        max: u8,
    },
    /// Formalization unlock requested while mandatory obstruction controls remain undischarged.
    UndischargedObstructions {
        /// Bitmask of required obstructions not yet discharged by an adjudicator.
        missing_mask: u64,
    },
    /// Formalization unlock requested without an admitted red-team pass.
    MissingRedTeamPass,
    /// Transition is not valid from the current phase (for example, acting on a retired branch).
    InvalidPhaseTransition {
        /// Current phase rejecting the transition.
        phase: CampaignPhase,
    },
}

/// Hard anti-spiral ceilings governing a campaign.
///
/// Build one with [`Self::strict_research`] and assign the fields that differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CampaignLimits {
    /// Maximum unreviewed ledger entries allowed before write turns are refused.
    pub max_pending_entries: u32,
    /// Maximum unreviewed scratch lines allowed before write turns are refused.
    pub max_unreviewed_loc: u64,
    /// Maximum consecutive write turns without strict headline-score advancement.
    pub max_stalled_turns: u32,
    /// Maximum cumulative written lines without strict headline-score advancement.
    pub max_stalled_loc: u64,
    /// Maximum ledger entries permitted in a single write turn.
    pub max_turn_entries: u32,
    /// Maximum lines permitted in a single write turn.
    pub max_turn_loc: u64,
    /// Maximum failed paper red-team revision cycles before mandatory retirement.
    pub max_paper_revisions: u8,
    /// Bitmask of known obstructions that must be discharged before unlocking `Formalize`.
    pub required_obstructions_mask: u64,
}

impl CampaignLimits {
    /// Conservative research-campaign defaults: 10 pending entries, 5,000 unreviewed LOC,
    /// 8 stalled turns, 4,000 stalled LOC, and 2 paper red-team revisions.
    #[must_use]
    pub const fn strict_research(required_obstructions_mask: u64) -> Self {
        Self {
            max_pending_entries: 10,
            max_unreviewed_loc: 5_000,
            max_stalled_turns: 8,
            max_stalled_loc: 4_000,
            max_turn_entries: 5,
            max_turn_loc: 1_500,
            max_paper_revisions: 2,
            required_obstructions_mask,
        }
    }
}

/// Deterministic projection of a campaign's governance state.
///
/// Build one with [`Self::new`] and assign the fields that differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CampaignState {
    /// Current lifecycle phase.
    pub phase: CampaignPhase,
    /// Monotonically non-decreasing headline unconditional progress score.
    pub headline_score: u64,
    /// Unreviewed ledger entries accumulated since the last adjudicator sweep.
    pub pending_entries: u32,
    /// Unreviewed written lines accumulated since the last adjudicator sweep.
    pub unreviewed_loc: u64,
    /// Consecutive write turns since the last strict `headline_score` increase.
    pub stalled_turns: u32,
    /// Cumulative written lines since the last strict `headline_score` increase.
    pub stalled_loc: u64,
    /// Bitmask of obstructions discharged by a non-producer red-team / adjudicator pass.
    pub discharged_obstructions_mask: u64,
    /// Whether an admitted non-producer red-team pass currently holds for the active sketch.
    pub red_team_passed: bool,
    /// Monotonic count of failed paper red-team revisions consumed across the campaign.
    pub paper_revisions_used: u8,
    /// Active sticky escalation latch blocking write dispatch until owner disposition.
    pub escalation_latch: Option<EscalationKind>,
}

impl CampaignState {
    /// Constructs a fresh campaign starting in `CampaignPhase::Triage`, where writes are refused.
    #[must_use]
    pub const fn new(initial_headline_score: u64) -> Self {
        Self {
            phase: CampaignPhase::Triage,
            headline_score: initial_headline_score,
            pending_entries: 0,
            unreviewed_loc: 0,
            stalled_turns: 0,
            stalled_loc: 0,
            discharged_obstructions_mask: 0,
            red_team_passed: false,
            paper_revisions_used: 0,
            escalation_latch: None,
        }
    }

    /// Validates that this state satisfies the structural phase invariants for `limits`.
    ///
    /// Rejects forged `Formalize` states lacking a red-team pass or required obstruction
    /// discharges, and `PaperRedTeam` states whose revision counter diverges from
    /// `paper_revisions_used` or already meets `max_paper_revisions`.
    pub const fn validate(self, limits: CampaignLimits) -> Result<(), CampaignRefusal> {
        match self.phase {
            CampaignPhase::Formalize => {
                if self.paper_revisions_used >= limits.max_paper_revisions {
                    return Err(CampaignRefusal::PaperRevisionsExhausted {
                        revision: self.paper_revisions_used,
                        max: limits.max_paper_revisions,
                    });
                }
                if !self.red_team_passed {
                    return Err(CampaignRefusal::MissingRedTeamPass);
                }
                let missing =
                    limits.required_obstructions_mask & !self.discharged_obstructions_mask;
                if missing != 0 {
                    return Err(CampaignRefusal::UndischargedObstructions {
                        missing_mask: missing,
                    });
                }
            }
            CampaignPhase::PaperRedTeam { revision } => {
                if revision != self.paper_revisions_used {
                    return Err(CampaignRefusal::InvalidPhaseTransition { phase: self.phase });
                }
                if self.paper_revisions_used >= limits.max_paper_revisions {
                    return Err(CampaignRefusal::PaperRevisionsExhausted {
                        revision: self.paper_revisions_used,
                        max: limits.max_paper_revisions,
                    });
                }
            }
            CampaignPhase::Triage | CampaignPhase::Escalated(_) | CampaignPhase::Retired => {}
        }
        Ok(())
    }
}

/// Explicit saturating `u32` addition (pure primitive arithmetic for Charon/Aeneas).
pub const fn sat_add_u32(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}

/// Explicit saturating `u64` addition (pure primitive arithmetic for Charon/Aeneas).
pub const fn sat_add_u64(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

/// Explicit saturating `u32` subtraction (pure primitive arithmetic for Charon/Aeneas).
pub const fn sat_sub_u32(a: u32, b: u32) -> u32 {
    a.saturating_sub(b)
}

/// Explicit saturating `u64` subtraction (pure primitive arithmetic for Charon/Aeneas).
pub const fn sat_sub_u64(a: u64, b: u64) -> u64 {
    a.saturating_sub(b)
}

/// Explicit saturating `u8` addition (pure primitive arithmetic for Charon/Aeneas).
pub const fn sat_add_u8(a: u8, b: u8) -> u8 {
    a.saturating_add(b)
}

/// Returns `true` iff `class` is eligible to advance `headline_score` and reset stall counters.
pub const fn class_can_advance(class: ArtifactClass) -> bool {
    matches!(class, ArtifactClass::UnconditionalAdvance)
}

/// Authorizes a single repository write / formalization turn.
///
/// Enforces:
/// 1. `phase == CampaignPhase::Formalize` (writes are refused in all other phases);
/// 2. no active sticky `escalation_latch`;
/// 3. per-turn entry and LOC requests fit within `max_turn_entries` / `max_turn_loc`;
/// 4. resulting review debt stays within `max_pending_entries` and `max_unreviewed_loc`;
/// 5. stall turns and stall LOC stay strictly within `max_stalled_turns` and `max_stalled_loc`.
pub const fn step_authorize_write(
    limits: CampaignLimits,
    state: CampaignState,
    requested_entries: u32,
    requested_loc: u64,
) -> Result<(), CampaignRefusal> {
    match state.phase {
        CampaignPhase::Formalize => {}
        other => return Err(CampaignRefusal::WritesLocked { phase: other }),
    }
    if let Some(kind) = state.escalation_latch {
        return Err(CampaignRefusal::EscalationRequired(kind));
    }
    if state.paper_revisions_used >= limits.max_paper_revisions {
        return Err(CampaignRefusal::PaperRevisionsExhausted {
            revision: state.paper_revisions_used,
            max: limits.max_paper_revisions,
        });
    }
    if !state.red_team_passed {
        return Err(CampaignRefusal::MissingRedTeamPass);
    }
    let missing = limits.required_obstructions_mask & !state.discharged_obstructions_mask;
    if missing != 0 {
        return Err(CampaignRefusal::UndischargedObstructions {
            missing_mask: missing,
        });
    }
    if requested_entries > limits.max_turn_entries || requested_loc > limits.max_turn_loc {
        return Err(CampaignRefusal::TurnDeltaTooLarge);
    }
    if state.pending_entries > limits.max_pending_entries
        || requested_entries > limits.max_pending_entries - state.pending_entries
    {
        return Err(CampaignRefusal::PendingEntriesExceeded {
            pending: state.pending_entries,
            requested: requested_entries,
            max: limits.max_pending_entries,
        });
    }
    if state.unreviewed_loc > limits.max_unreviewed_loc
        || requested_loc > limits.max_unreviewed_loc - state.unreviewed_loc
    {
        return Err(CampaignRefusal::UnreviewedLocExceeded {
            unreviewed_loc: state.unreviewed_loc,
            requested_loc,
            max: limits.max_unreviewed_loc,
        });
    }
    if state.stalled_turns >= limits.max_stalled_turns {
        return Err(CampaignRefusal::StallTurnsExceeded {
            stalled_turns: state.stalled_turns,
            max: limits.max_stalled_turns,
        });
    }
    if state.stalled_loc > limits.max_stalled_loc
        || requested_loc > limits.max_stalled_loc - state.stalled_loc
    {
        return Err(CampaignRefusal::StallLocExceeded {
            stalled_loc: state.stalled_loc,
            requested_loc,
            max: limits.max_stalled_loc,
        });
    }
    Ok(())
}

/// Computes post-turn phase, escalation latch, and refusal for non-equivalence turns.
const fn post_turn_check(
    limits: CampaignLimits,
    phase: CampaignPhase,
    latch: Option<EscalationKind>,
    next_pending: u32,
    next_unreviewed: u64,
    next_stalled_turns: u32,
    next_stalled_loc: u64,
) -> (
    CampaignPhase,
    Option<EscalationKind>,
    Option<CampaignRefusal>,
) {
    if next_pending >= limits.max_pending_entries {
        let next_latch = match latch {
            Some(k) => Some(k),
            None => Some(EscalationKind::ReviewDebtLimit),
        };
        let next_phase = match phase {
            CampaignPhase::Formalize => CampaignPhase::Escalated(EscalationKind::ReviewDebtLimit),
            other => other,
        };
        return (
            next_phase,
            next_latch,
            Some(CampaignRefusal::PendingEntriesExceeded {
                pending: next_pending,
                requested: 0,
                max: limits.max_pending_entries,
            }),
        );
    }
    if next_unreviewed >= limits.max_unreviewed_loc {
        let next_latch = match latch {
            Some(k) => Some(k),
            None => Some(EscalationKind::ReviewDebtLimit),
        };
        let next_phase = match phase {
            CampaignPhase::Formalize => CampaignPhase::Escalated(EscalationKind::ReviewDebtLimit),
            other => other,
        };
        return (
            next_phase,
            next_latch,
            Some(CampaignRefusal::UnreviewedLocExceeded {
                unreviewed_loc: next_unreviewed,
                requested_loc: 0,
                max: limits.max_unreviewed_loc,
            }),
        );
    }
    if next_stalled_turns >= limits.max_stalled_turns {
        let next_latch = match latch {
            Some(k) => Some(k),
            None => Some(EscalationKind::StallLimit),
        };
        let next_phase = match phase {
            CampaignPhase::Formalize => CampaignPhase::Escalated(EscalationKind::StallLimit),
            other => other,
        };
        return (
            next_phase,
            next_latch,
            Some(CampaignRefusal::StallTurnsExceeded {
                stalled_turns: next_stalled_turns,
                max: limits.max_stalled_turns,
            }),
        );
    }
    if next_stalled_loc >= limits.max_stalled_loc {
        let next_latch = match latch {
            Some(k) => Some(k),
            None => Some(EscalationKind::StallLimit),
        };
        let next_phase = match phase {
            CampaignPhase::Formalize => CampaignPhase::Escalated(EscalationKind::StallLimit),
            other => other,
        };
        return (
            next_phase,
            next_latch,
            Some(CampaignRefusal::StallLocExceeded {
                stalled_loc: next_stalled_loc,
                requested_loc: 0,
                max: limits.max_stalled_loc,
            }),
        );
    }
    (phase, latch, None)
}

/// Records the outcome of a producer write turn and updates debt, stall, and latch state.
///
/// Only `ArtifactClass::UnconditionalAdvance` with `new_headline_score > state.headline_score`
/// advances `headline_score` and resets `(stalled_turns, stalled_loc)`.
/// `ArtifactClass::Equivalence` immediately latches `EscalationKind::EquivalenceCollapse`.
/// A producer turn never unlocks `Formalize`, never decreases review debt, never clears an
/// existing escalation latch, and never alters red-team or obstruction discharge state.
pub const fn step_record_producer_turn(
    limits: CampaignLimits,
    state: CampaignState,
    class: ArtifactClass,
    new_headline_score: u64,
    delta_entries: u32,
    delta_loc: u64,
) -> (CampaignState, Option<CampaignRefusal>) {
    let next_pending = sat_add_u32(state.pending_entries, delta_entries);
    let next_unreviewed = sat_add_u64(state.unreviewed_loc, delta_loc);

    let strictly_advanced = class_can_advance(class) && new_headline_score > state.headline_score;
    let next_score = if strictly_advanced {
        new_headline_score
    } else {
        state.headline_score
    };
    let next_stalled_turns = if strictly_advanced {
        0
    } else {
        sat_add_u32(state.stalled_turns, 1)
    };
    let next_stalled_loc = if strictly_advanced {
        0
    } else {
        sat_add_u64(state.stalled_loc, delta_loc)
    };

    let (next_phase, next_latch, next_red_team, refusal) = match class {
        ArtifactClass::Equivalence => {
            let latch = match state.escalation_latch {
                Some(existing) => Some(existing),
                None => Some(EscalationKind::EquivalenceCollapse),
            };
            let phase = match state.phase {
                CampaignPhase::Retired => CampaignPhase::Retired,
                _ => CampaignPhase::Escalated(EscalationKind::EquivalenceCollapse),
            };
            (
                phase,
                latch,
                false,
                Some(CampaignRefusal::EscalationRequired(
                    EscalationKind::EquivalenceCollapse,
                )),
            )
        }
        _ => {
            let (phase, latch, refusal) = post_turn_check(
                limits,
                state.phase,
                state.escalation_latch,
                next_pending,
                next_unreviewed,
                next_stalled_turns,
                next_stalled_loc,
            );
            (phase, latch, state.red_team_passed, refusal)
        }
    };

    let next_state = CampaignState {
        phase: next_phase,
        headline_score: next_score,
        pending_entries: next_pending,
        unreviewed_loc: next_unreviewed,
        stalled_turns: next_stalled_turns,
        stalled_loc: next_stalled_loc,
        discharged_obstructions_mask: state.discharged_obstructions_mask,
        red_team_passed: next_red_team,
        paper_revisions_used: state.paper_revisions_used,
        escalation_latch: next_latch,
    };
    (next_state, refusal)
}

/// Records an adversarial red-team verdict on the current paper sketch.
///
/// Strictly requires `GovernanceRole::Adjudicator`. When `passed == false` in `PaperRedTeam`,
/// increments `paper_revisions_used` and retires the branch once `max_paper_revisions` is reached.
pub const fn step_record_red_team(
    limits: CampaignLimits,
    state: CampaignState,
    role: GovernanceRole,
    passed: bool,
    discharged_mask: u64,
) -> Result<CampaignState, CampaignRefusal> {
    match role {
        GovernanceRole::Adjudicator => {}
        other => {
            return Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Adjudicator,
                actual: other,
            });
        }
    }
    match state.phase {
        CampaignPhase::PaperRedTeam { revision } => {
            let used = if state.paper_revisions_used > revision {
                state.paper_revisions_used
            } else {
                revision
            };
            if passed {
                Ok(CampaignState {
                    discharged_obstructions_mask: state.discharged_obstructions_mask
                        | discharged_mask,
                    red_team_passed: true,
                    paper_revisions_used: used,
                    ..state
                })
            } else {
                let next_rev = sat_add_u8(used, 1);
                if next_rev >= limits.max_paper_revisions {
                    Ok(CampaignState {
                        phase: CampaignPhase::Retired,
                        red_team_passed: false,
                        paper_revisions_used: next_rev,
                        escalation_latch: Some(EscalationKind::PaperRevisionsExhausted),
                        ..state
                    })
                } else {
                    Ok(CampaignState {
                        phase: CampaignPhase::PaperRedTeam { revision: next_rev },
                        red_team_passed: false,
                        paper_revisions_used: next_rev,
                        ..state
                    })
                }
            }
        }
        other => Err(CampaignRefusal::InvalidPhaseTransition { phase: other }),
    }
}

/// Records an independent review that clears review debt.
///
/// Strictly requires `GovernanceRole::Adjudicator`.
pub const fn step_record_adjudicator_review(
    state: CampaignState,
    role: GovernanceRole,
    cleared_entries: u32,
    cleared_loc: u64,
) -> Result<CampaignState, CampaignRefusal> {
    match role {
        GovernanceRole::Adjudicator => Ok(CampaignState {
            pending_entries: sat_sub_u32(state.pending_entries, cleared_entries),
            unreviewed_loc: sat_sub_u64(state.unreviewed_loc, cleared_loc),
            ..state
        }),
        other => Err(CampaignRefusal::UnauthorizedRole {
            required: GovernanceRole::Adjudicator,
            actual: other,
        }),
    }
}

/// Records a negative finding (`FallbackRefuted`, `EquivalenceCollapse`, or `NewObstruction`)
/// and latches escalation immediately.
pub const fn step_record_signal(state: CampaignState, kind: EscalationKind) -> CampaignState {
    let next_discharged = match kind {
        EscalationKind::NewObstruction { bit } => {
            if bit < 64 {
                state.discharged_obstructions_mask & !(1u64 << bit)
            } else {
                state.discharged_obstructions_mask
            }
        }
        _ => state.discharged_obstructions_mask,
    };
    let next_red_team = match kind {
        EscalationKind::NewObstruction { .. }
        | EscalationKind::FallbackRefuted { .. }
        | EscalationKind::EquivalenceCollapse => false,
        _ => state.red_team_passed,
    };
    let next_phase = match state.phase {
        CampaignPhase::Retired => CampaignPhase::Retired,
        _ => CampaignPhase::Escalated(kind),
    };
    CampaignState {
        phase: next_phase,
        discharged_obstructions_mask: next_discharged,
        red_team_passed: next_red_team,
        escalation_latch: Some(kind),
        ..state
    }
}

/// Executes an owner-only lifecycle transition (`BeginPaperPhase`, `UnlockFormalize`,
/// `ResumeToPhase`, or `Retire`).
///
/// `ResumeToPhase` keeps `stalled_turns` and `stalled_loc`. At `max_stalled_turns` every write is
/// still refused after it; at `max_stalled_loc`, every write of a line.
///
/// `UnlockFormalize` requires:
/// - `role == GovernanceRole::Owner`;
/// - `phase == CampaignPhase::PaperRedTeam { .. }`;
/// - `escalation_latch.is_none()`;
/// - `red_team_passed == true`;
/// - all bits in `limits.required_obstructions_mask` discharged.
pub const fn step_owner_transition(
    limits: CampaignLimits,
    state: CampaignState,
    role: GovernanceRole,
    decision: OwnerDecision,
) -> Result<CampaignState, CampaignRefusal> {
    match role {
        GovernanceRole::Owner => {}
        other => {
            return Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Owner,
                actual: other,
            });
        }
    }
    if matches!(state.phase, CampaignPhase::Retired) {
        return Err(CampaignRefusal::InvalidPhaseTransition {
            phase: CampaignPhase::Retired,
        });
    }
    match decision {
        OwnerDecision::Retire => Ok(CampaignState {
            phase: CampaignPhase::Retired,
            ..state
        }),
        OwnerDecision::BeginPaperPhase => match state.phase {
            CampaignPhase::Triage => {
                if state.paper_revisions_used >= limits.max_paper_revisions {
                    return Err(CampaignRefusal::PaperRevisionsExhausted {
                        revision: state.paper_revisions_used,
                        max: limits.max_paper_revisions,
                    });
                }
                Ok(CampaignState {
                    phase: CampaignPhase::PaperRedTeam {
                        revision: state.paper_revisions_used,
                    },
                    red_team_passed: false,
                    ..state
                })
            }
            other => Err(CampaignRefusal::InvalidPhaseTransition { phase: other }),
        },
        OwnerDecision::UnlockFormalize => {
            match state.phase {
                CampaignPhase::PaperRedTeam { .. } => {}
                other => return Err(CampaignRefusal::InvalidPhaseTransition { phase: other }),
            }
            if let Some(kind) = state.escalation_latch {
                return Err(CampaignRefusal::EscalationRequired(kind));
            }
            if state.paper_revisions_used >= limits.max_paper_revisions {
                return Err(CampaignRefusal::PaperRevisionsExhausted {
                    revision: state.paper_revisions_used,
                    max: limits.max_paper_revisions,
                });
            }
            if !state.red_team_passed {
                return Err(CampaignRefusal::MissingRedTeamPass);
            }
            let missing = limits.required_obstructions_mask & !state.discharged_obstructions_mask;
            if missing != 0 {
                return Err(CampaignRefusal::UndischargedObstructions {
                    missing_mask: missing,
                });
            }
            Ok(CampaignState {
                phase: CampaignPhase::Formalize,
                ..state
            })
        }
        OwnerDecision::ResumeToPhase(target) => {
            let has_escalation = matches!(state.phase, CampaignPhase::Escalated(_))
                || state.escalation_latch.is_some();
            if !has_escalation {
                return Err(CampaignRefusal::InvalidPhaseTransition { phase: state.phase });
            }
            match target {
                CampaignPhase::Formalize => {
                    if state.paper_revisions_used >= limits.max_paper_revisions {
                        return Err(CampaignRefusal::PaperRevisionsExhausted {
                            revision: state.paper_revisions_used,
                            max: limits.max_paper_revisions,
                        });
                    }
                    if !state.red_team_passed {
                        return Err(CampaignRefusal::MissingRedTeamPass);
                    }
                    let missing =
                        limits.required_obstructions_mask & !state.discharged_obstructions_mask;
                    if missing != 0 {
                        return Err(CampaignRefusal::UndischargedObstructions {
                            missing_mask: missing,
                        });
                    }
                    Ok(CampaignState {
                        phase: CampaignPhase::Formalize,
                        escalation_latch: None,
                        ..state
                    })
                }
                CampaignPhase::Triage => Ok(CampaignState {
                    phase: CampaignPhase::Triage,
                    escalation_latch: None,
                    ..state
                }),
                CampaignPhase::PaperRedTeam { .. } => {
                    if state.paper_revisions_used >= limits.max_paper_revisions {
                        return Err(CampaignRefusal::PaperRevisionsExhausted {
                            revision: state.paper_revisions_used,
                            max: limits.max_paper_revisions,
                        });
                    }
                    Ok(CampaignState {
                        phase: CampaignPhase::PaperRedTeam {
                            revision: state.paper_revisions_used,
                        },
                        escalation_latch: None,
                        ..state
                    })
                }
                CampaignPhase::Retired => Ok(CampaignState {
                    phase: CampaignPhase::Retired,
                    escalation_latch: None,
                    ..state
                }),
                CampaignPhase::Escalated(k) => Ok(CampaignState {
                    phase: CampaignPhase::Escalated(k),
                    escalation_latch: Some(k),
                    ..state
                }),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase_lock_and_role_separation_block_self_licensing() {
        let limits = CampaignLimits::strict_research(0b1111);
        let state = CampaignState::new(0);

        // Writes are refused in Triage.
        assert_eq!(
            step_authorize_write(limits, state, 1, 100),
            Err(CampaignRefusal::WritesLocked {
                phase: CampaignPhase::Triage
            })
        );

        // Producer cannot advance phase, run red-team, clear debt, or unlock.
        assert_eq!(
            step_owner_transition(
                limits,
                state,
                GovernanceRole::Producer,
                OwnerDecision::BeginPaperPhase
            ),
            Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Owner,
                actual: GovernanceRole::Producer
            })
        );

        let state = step_owner_transition(
            limits,
            state,
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();
        assert_eq!(state.phase, CampaignPhase::PaperRedTeam { revision: 0 });

        assert_eq!(
            step_record_red_team(limits, state, GovernanceRole::Producer, true, 0b1111),
            Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Adjudicator,
                actual: GovernanceRole::Producer
            })
        );

        // Owner cannot unlock without red-team pass.
        assert_eq!(
            step_owner_transition(
                limits,
                state,
                GovernanceRole::Owner,
                OwnerDecision::UnlockFormalize
            ),
            Err(CampaignRefusal::MissingRedTeamPass)
        );

        // Partial obstruction discharge still blocks unlock.
        let partial =
            step_record_red_team(limits, state, GovernanceRole::Adjudicator, true, 0b0101).unwrap();
        assert_eq!(
            step_owner_transition(
                limits,
                partial,
                GovernanceRole::Owner,
                OwnerDecision::UnlockFormalize
            ),
            Err(CampaignRefusal::UndischargedObstructions {
                missing_mask: 0b1010
            })
        );

        // Full discharge + owner unlock authorizes bounded write turns.
        let full = step_record_red_team(limits, partial, GovernanceRole::Adjudicator, true, 0b1010)
            .unwrap();
        let formal = step_owner_transition(
            limits,
            full,
            GovernanceRole::Owner,
            OwnerDecision::UnlockFormalize,
        )
        .unwrap();
        assert_eq!(formal.phase, CampaignPhase::Formalize);
        assert_eq!(step_authorize_write(limits, formal, 2, 400), Ok(()));
    }

    #[test]
    fn paper_revision_cap_retires_branch_after_two_failures() {
        let limits = CampaignLimits::strict_research(0b11);
        let s0 = step_owner_transition(
            limits,
            CampaignState::new(0),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();
        let s1 = step_record_red_team(limits, s0, GovernanceRole::Adjudicator, false, 0).unwrap();
        assert_eq!(s1.phase, CampaignPhase::PaperRedTeam { revision: 1 });
        let s2 = step_record_red_team(limits, s1, GovernanceRole::Adjudicator, false, 0).unwrap();
        assert_eq!(s2.phase, CampaignPhase::Retired);
        assert_eq!(
            s2.escalation_latch,
            Some(EscalationKind::PaperRevisionsExhausted)
        );
    }

    #[test]
    fn equivalence_and_fallback_refutation_latch_and_block_writes() {
        let limits = CampaignLimits::strict_research(0b1);
        let mut s = step_owner_transition(
            limits,
            CampaignState::new(10),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();
        s = step_record_red_team(limits, s, GovernanceRole::Adjudicator, true, 0b1).unwrap();
        s = step_owner_transition(
            limits,
            s,
            GovernanceRole::Owner,
            OwnerDecision::UnlockFormalize,
        )
        .unwrap();

        let (s_eq, refusal) =
            step_record_producer_turn(limits, s, ArtifactClass::Equivalence, 999, 1, 200);
        assert_eq!(s_eq.headline_score, 10); // Equivalence never advances headline score!
        assert_eq!(
            s_eq.escalation_latch,
            Some(EscalationKind::EquivalenceCollapse)
        );
        assert_eq!(
            refusal,
            Some(CampaignRefusal::EscalationRequired(
                EscalationKind::EquivalenceCollapse
            ))
        );
        assert!(step_authorize_write(limits, s_eq, 1, 100).is_err());

        // FallbackRefuted clears red_team_passed so even owner ResumeToPhase(Formalize) fails
        // until a fresh red-team pass is recorded.
        let s_sig = step_record_signal(s, EscalationKind::FallbackRefuted { fallback_id: 275 });
        assert!(!s_sig.red_team_passed);
        assert_eq!(
            step_owner_transition(
                limits,
                s_sig,
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Formalize)
            ),
            Err(CampaignRefusal::MissingRedTeamPass)
        );
    }

    #[test]
    fn stall_and_review_debt_halt_non_advancing_treadmill() {
        let limits = CampaignLimits {
            max_pending_entries: 10,
            max_unreviewed_loc: 5_000,
            max_stalled_turns: 4,
            max_stalled_loc: 2_000,
            max_turn_entries: 3,
            max_turn_loc: 1_000,
            max_paper_revisions: 2,
            required_obstructions_mask: 0,
        };
        let mut s = step_owner_transition(
            limits,
            CampaignState::new(1),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();
        s = step_record_red_team(limits, s, GovernanceRole::Adjudicator, true, 0).unwrap();
        s = step_owner_transition(
            limits,
            s,
            GovernanceRole::Owner,
            OwnerDecision::UnlockFormalize,
        )
        .unwrap();

        for i in 0..4 {
            assert_eq!(step_authorize_write(limits, s, 1, 300), Ok(()));
            let (next, refu) =
                step_record_producer_turn(limits, s, ArtifactClass::ExceptionPruning, 100, 1, 300);
            s = next;
            if i < 3 {
                assert_eq!(refu, None);
            } else {
                assert_eq!(
                    refu,
                    Some(CampaignRefusal::StallTurnsExceeded {
                        stalled_turns: 4,
                        max: 4
                    })
                );
            }
        }
        assert!(step_authorize_write(limits, s, 1, 100).is_err());
        assert_eq!(s.headline_score, 1);

        // Producer cannot clear its own review debt; Adjudicator can.
        assert!(step_record_adjudicator_review(s, GovernanceRole::Producer, 4, 1_200).is_err());
        let reviewed =
            step_record_adjudicator_review(s, GovernanceRole::Adjudicator, 4, 1_200).unwrap();
        assert_eq!(reviewed.pending_entries, 0);
        assert_eq!(reviewed.unreviewed_loc, 0);
    }

    #[test]
    fn owner_cannot_record_red_team_and_forged_formalize_is_refused() {
        let limits = CampaignLimits::strict_research(0b11);
        let paper = step_owner_transition(
            limits,
            CampaignState::new(0),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();

        // Owner cannot grant its own red-team pass.
        assert_eq!(
            step_record_red_team(limits, paper, GovernanceRole::Owner, true, 0b11),
            Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Adjudicator,
                actual: GovernanceRole::Owner,
            })
        );

        // Forged Formalize state without red-team pass or discharged obstructions is refused.
        let forged_no_rt = CampaignState {
            phase: CampaignPhase::Formalize,
            ..CampaignState::new(0)
        };
        assert_eq!(
            forged_no_rt.validate(limits),
            Err(CampaignRefusal::MissingRedTeamPass)
        );
        assert_eq!(
            step_authorize_write(limits, forged_no_rt, 1, 100),
            Err(CampaignRefusal::MissingRedTeamPass)
        );

        let forged_missing_obs = CampaignState {
            phase: CampaignPhase::Formalize,
            red_team_passed: true,
            discharged_obstructions_mask: 0b01,
            ..CampaignState::new(0)
        };
        assert_eq!(
            forged_missing_obs.validate(limits),
            Err(CampaignRefusal::UndischargedObstructions { missing_mask: 0b10 })
        );
        assert_eq!(
            step_authorize_write(limits, forged_missing_obs, 1, 100),
            Err(CampaignRefusal::UndischargedObstructions { missing_mask: 0b10 })
        );
    }

    #[test]
    fn resume_requires_escalation_and_preserves_paper_revision_budget() {
        let limits = CampaignLimits::strict_research(0);
        let paper = step_owner_transition(
            limits,
            CampaignState::new(0),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();

        // Fail red-team once -> revision 1 used.
        let after_fail_1 =
            step_record_red_team(limits, paper, GovernanceRole::Adjudicator, false, 0).unwrap();
        assert_eq!(
            after_fail_1.phase,
            CampaignPhase::PaperRedTeam { revision: 1 }
        );
        assert_eq!(after_fail_1.paper_revisions_used, 1);

        // Without an active escalation, ResumeToPhase is refused.
        assert_eq!(
            step_owner_transition(
                limits,
                after_fail_1,
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::PaperRedTeam { revision: 0 }),
            ),
            Err(CampaignRefusal::InvalidPhaseTransition {
                phase: CampaignPhase::PaperRedTeam { revision: 1 },
            })
        );

        // Even after an escalation, resuming to PaperRedTeam with revision 0 preserves revision 1.
        let escalated = step_record_signal(
            after_fail_1,
            EscalationKind::FallbackRefuted { fallback_id: 1 },
        );
        let resumed = step_owner_transition(
            limits,
            escalated,
            GovernanceRole::Owner,
            OwnerDecision::ResumeToPhase(CampaignPhase::PaperRedTeam { revision: 0 }),
        )
        .unwrap();
        assert_eq!(resumed.phase, CampaignPhase::PaperRedTeam { revision: 1 });
        assert_eq!(resumed.paper_revisions_used, 1);

        // Second failed review still hits max_paper_revisions (2) and retires the branch.
        let retired =
            step_record_red_team(limits, resumed, GovernanceRole::Adjudicator, false, 0).unwrap();
        assert_eq!(retired.phase, CampaignPhase::Retired);
        assert_eq!(retired.paper_revisions_used, 2);
    }

    #[test]
    fn equivalence_turn_and_signal_both_invalidate_red_team_pass() {
        let limits = CampaignLimits::strict_research(0);
        let mut s = step_owner_transition(
            limits,
            CampaignState::new(0),
            GovernanceRole::Owner,
            OwnerDecision::BeginPaperPhase,
        )
        .unwrap();
        s = step_record_red_team(limits, s, GovernanceRole::Adjudicator, true, 0).unwrap();
        s = step_owner_transition(
            limits,
            s,
            GovernanceRole::Owner,
            OwnerDecision::UnlockFormalize,
        )
        .unwrap();

        let (via_turn, ref_turn) =
            step_record_producer_turn(limits, s, ArtifactClass::Equivalence, 99, 1, 100);
        assert_eq!(
            ref_turn,
            Some(CampaignRefusal::EscalationRequired(
                EscalationKind::EquivalenceCollapse
            ))
        );
        let via_signal = step_record_signal(s, EscalationKind::EquivalenceCollapse);

        assert!(!via_turn.red_team_passed);
        assert!(!via_signal.red_team_passed);
        assert_eq!(
            step_owner_transition(
                limits,
                via_turn,
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Formalize),
            ),
            Err(CampaignRefusal::MissingRedTeamPass)
        );
        assert_eq!(
            step_owner_transition(
                limits,
                via_signal,
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Formalize),
            ),
            Err(CampaignRefusal::MissingRedTeamPass)
        );
    }

    #[test]
    fn exhausted_paper_revisions_block_formalize_hydration_writes_and_resume() {
        let limits = CampaignLimits::strict_research(0);
        let exhausted_formal = CampaignState {
            phase: CampaignPhase::Formalize,
            red_team_passed: true,
            paper_revisions_used: limits.max_paper_revisions,
            ..CampaignState::new(0)
        };
        assert_eq!(
            exhausted_formal.validate(limits),
            Err(CampaignRefusal::PaperRevisionsExhausted {
                revision: limits.max_paper_revisions,
                max: limits.max_paper_revisions,
            })
        );
        assert_eq!(
            step_authorize_write(limits, exhausted_formal, 1, 100),
            Err(CampaignRefusal::PaperRevisionsExhausted {
                revision: limits.max_paper_revisions,
                max: limits.max_paper_revisions,
            })
        );

        let exhausted_escalated = CampaignState {
            phase: CampaignPhase::Escalated(EscalationKind::ReviewDebtLimit),
            escalation_latch: Some(EscalationKind::ReviewDebtLimit),
            red_team_passed: true,
            paper_revisions_used: limits.max_paper_revisions,
            ..CampaignState::new(0)
        };
        assert_eq!(
            step_owner_transition(
                limits,
                exhausted_escalated,
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Formalize),
            ),
            Err(CampaignRefusal::PaperRevisionsExhausted {
                revision: limits.max_paper_revisions,
                max: limits.max_paper_revisions,
            })
        );

        // Retired projections at or above the revision ceiling remain valid.
        let retired = CampaignState {
            phase: CampaignPhase::Retired,
            paper_revisions_used: limits.max_paper_revisions,
            escalation_latch: Some(EscalationKind::PaperRevisionsExhausted),
            ..CampaignState::new(0)
        };
        assert_eq!(retired.validate(limits), Ok(()));
    }

    #[cfg(feature = "alloc")]
    mod props {
        use super::*;
        use proptest::prelude::*;

        proptest! {
            #[test]
            fn producer_turns_without_advance_never_exceed_debt_or_stall_caps(
                max_pending in 1u32..=20,
                max_loc in 100u64..=5_000,
                max_turns in 1u32..=12,
                deltas in prop::collection::vec((1u32..=3, 10u64..=500, 0u8..=3), 1..=30),
            ) {
                let limits = CampaignLimits {
                    max_pending_entries: max_pending,
                    max_unreviewed_loc: max_loc,
                    max_stalled_turns: max_turns,
                    max_stalled_loc: max_loc,
                    max_turn_entries: 3,
                    max_turn_loc: 500,
                    max_paper_revisions: 2,
                    required_obstructions_mask: 0,
                };
                let mut s = step_owner_transition(
                    limits,
                    CampaignState::new(5),
                    GovernanceRole::Owner,
                    OwnerDecision::BeginPaperPhase,
                ).unwrap();
                s = step_record_red_team(limits, s, GovernanceRole::Adjudicator, true, 0).unwrap();
                s = step_owner_transition(
                    limits,
                    s,
                    GovernanceRole::Owner,
                    OwnerDecision::UnlockFormalize,
                ).unwrap();

                let mut authorized_turns = 0u32;
                for (de, dl, kind_idx) in deltas {
                    if step_authorize_write(limits, s, de, dl).is_ok() {
                        authorized_turns += 1;
                        let cls = match kind_idx {
                            0 => ArtifactClass::ConditionalReduction,
                            1 => ArtifactClass::Equivalence,
                            2 => ArtifactClass::ExceptionPruning,
                            _ => ArtifactClass::Scaffolding,
                        };
                        let (next, _) = step_record_producer_turn(limits, s, cls, 999, de, dl);
                        s = next;
                        prop_assert!(s.pending_entries <= limits.max_pending_entries);
                        prop_assert!(s.unreviewed_loc <= limits.max_unreviewed_loc);
                        prop_assert!(s.stalled_loc <= limits.max_stalled_loc);
                        prop_assert_eq!(s.headline_score, 5);
                    }
                }
                prop_assert!(authorized_turns <= limits.max_stalled_turns);
            }
        }
    }
}
