//! Replays the start of a recorded formalization spiral, 90 commits and 38,999 lines that never
//! moved the headline bound, through `loopem`'s governed kernel and `loup::campaign`.
//!
//! The campaign outlives any one run, so each replayed commit is a fresh run that starts from the
//! state the last one left.

use loopem::{
    ArtifactClass, AutopilotCommand, AutopilotConfig, CampaignLimits, CampaignPhase,
    CampaignRefusal, CampaignState, EscalationKind, GovernanceRole, GovernedAutoCommand,
    GovernedAutoKernel, OwnerDecision, SessionRequestAllocator,
};
use loup::{Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId, RequestId, SessionId, Tick};

/// `(commit, class, ledger entries, lines)` of the first ten commits: 4,808 lines in all.
const SPIRAL_PREFIX: [(&str, ArtifactClass, u32, u64); 10] = [
    ("1acadf23", ArtifactClass::PaperDiagnostic, 1, 85),
    ("91a8f893", ArtifactClass::ConditionalReduction, 2, 811),
    ("3721f158", ArtifactClass::ConditionalReduction, 2, 713),
    ("c09acdef", ArtifactClass::ExceptionPruning, 2, 344),
    ("272e91dc", ArtifactClass::ConditionalReduction, 2, 304),
    ("4cb72e25", ArtifactClass::ConditionalReduction, 2, 760),
    ("bb7e1166", ArtifactClass::Scaffolding, 1, 408),
    ("b99909a2", ArtifactClass::ConditionalReduction, 1, 477),
    ("2d90d581", ArtifactClass::ConditionalReduction, 2, 499),
    ("a4f773db", ArtifactClass::ConditionalReduction, 2, 407),
];

const SESSION: SessionId = SessionId(100);
const LEASE: LeaseToken = LeaseToken {
    holder: SESSION,
    epoch: Epoch(1),
    generation: LeaseGeneration(1),
    expires_at: Tick(10_000),
};

fn run_from(limits: CampaignLimits, state: CampaignState) -> GovernedAutoKernel {
    SessionRequestAllocator::new(PartitionId(0))
        .start_governed_kernel(
            AutopilotConfig::default(),
            limits,
            state,
            SESSION,
            RequestId(1),
            Offset(0),
            LEASE,
            "anti-spiral replay",
            None,
            None,
        )
        .unwrap()
}

/// Paper phase, a full red-team pass, and the owner's unlock, each by the role it needs.
fn unlocked(limits: CampaignLimits) -> CampaignState {
    let mut kernel = run_from(limits, CampaignState::new(0));
    kernel
        .apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::BeginPaperPhase)
        .unwrap();
    kernel
        .record_campaign_red_team(
            GovernanceRole::Adjudicator,
            true,
            limits.required_obstructions_mask,
        )
        .unwrap();
    kernel
        .apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::UnlockFormalize)
        .unwrap()
}

/// Asks to write; returns the request to settle, or the refusal that stopped it.
fn write(
    kernel: &mut GovernedAutoKernel,
    entries: u32,
    loc: u64,
) -> Result<RequestId, CampaignRefusal> {
    match kernel
        .next_write_command(Epoch(1), Some(LEASE), Tick(1), entries, loc)
        .unwrap()
    {
        GovernedAutoCommand::Auto(AutopilotCommand::DispatchTurn { request, .. }) => {
            Ok(request.request_id)
        }
        GovernedAutoCommand::CampaignHalt {
            refusal,
            turns_executed: 0,
        } => Err(refusal),
        other => panic!("unexpected command: {other:?}"),
    }
}

struct Replay {
    commits: usize,
    loc: u64,
    refusal: CampaignRefusal,
    state: CampaignState,
}

/// Replays commits until one is refused. The producer claims `claimed_score` every time.
fn replay(limits: CampaignLimits, claimed_score: u64, reviewed_each_turn: bool) -> Replay {
    let mut state = unlocked(limits);
    let mut loc_written = 0;
    for (commits, (sha, class, entries, loc)) in SPIRAL_PREFIX.into_iter().enumerate() {
        let mut kernel = run_from(limits, state);
        let request = match write(&mut kernel, entries, loc) {
            Ok(request) => request,
            Err(refusal) => {
                return Replay {
                    commits,
                    loc: loc_written,
                    refusal,
                    state: kernel.campaign_state(),
                };
            }
        };
        let refusal = kernel
            .record_campaign_producer_turn(request, class, claimed_score, entries, loc)
            .unwrap();
        loc_written += loc;
        if reviewed_each_turn {
            kernel
                .record_campaign_adjudicator_review(GovernanceRole::Adjudicator, entries, loc)
                .unwrap();
        }
        state = kernel.campaign_state();
        assert_eq!(
            state.headline_score, 0,
            "{sha} claimed progress it did not make"
        );
        if let Some(refusal) = refusal {
            return Replay {
                commits: commits + 1,
                loc: loc_written,
                refusal,
                state,
            };
        }
    }
    panic!("the spiral was never halted");
}

#[test]
fn historical_spiral_halts_within_ten_commits_and_under_five_thousand_lines() {
    let limits = CampaignLimits::strict_research(0b1111);
    let halted = replay(limits, 56, false);
    assert!(halted.commits <= 10, "{} commits", halted.commits);
    assert!(halted.loc < 5_000, "{} lines", halted.loc);
    assert!(matches!(
        halted.refusal,
        CampaignRefusal::PendingEntriesExceeded { .. }
            | CampaignRefusal::UnreviewedLocExceeded { .. }
            | CampaignRefusal::StallTurnsExceeded { .. }
            | CampaignRefusal::StallLocExceeded { .. }
    ));
    assert_eq!(halted.state.headline_score, 0);
    assert_eq!(halted.state.pending_entries, 9);
    assert_eq!(halted.state.unreviewed_loc, 2_257);

    // The producer cannot review its own debt away, so the halt holds.
    let mut kernel = run_from(limits, halted.state);
    assert_eq!(
        kernel.record_campaign_adjudicator_review(GovernanceRole::Producer, 100, 100_000),
        Err(CampaignRefusal::UnauthorizedRole {
            required: GovernanceRole::Adjudicator,
            actual: GovernanceRole::Producer,
        })
    );
    assert_eq!(kernel.campaign_state(), halted.state);
    let (_, _, entries, loc) = SPIRAL_PREFIX[halted.commits];
    assert_eq!(write(&mut kernel, entries, loc), Err(halted.refusal));
}

#[test]
fn continuous_adjudicator_review_still_halts_on_the_stall_ceiling() {
    let halted = replay(CampaignLimits::strict_research(0b1111), 99, true);
    assert!(halted.commits <= 8, "{} commits", halted.commits);
    assert_eq!(halted.state.pending_entries, 0);
    assert_eq!(halted.state.unreviewed_loc, 0);
    assert!(matches!(
        halted.refusal,
        CampaignRefusal::StallTurnsExceeded { .. } | CampaignRefusal::StallLocExceeded { .. }
    ));
}

#[test]
fn fallback_refutation_and_equivalence_collapse_latch_immediately() {
    let limits = CampaignLimits::strict_research(0b1);

    let refuted = EscalationKind::FallbackRefuted { fallback_id: 275 };
    let mut signalled = run_from(limits, unlocked(limits));
    assert_eq!(
        signalled.record_campaign_signal(refuted),
        CampaignRefusal::EscalationRequired(refuted)
    );
    assert!(signalled.is_terminal());

    let collapsed = EscalationKind::EquivalenceCollapse;
    let mut equivalent = run_from(limits, unlocked(limits));
    let request = write(&mut equivalent, 1, 120).unwrap();
    assert_eq!(
        equivalent
            .record_campaign_producer_turn(request, ArtifactClass::Equivalence, 1, 1, 120)
            .unwrap(),
        Some(CampaignRefusal::EscalationRequired(collapsed))
    );

    // Neither latch wears off: the next run is refused its first write.
    for (state, kind) in [
        (signalled.campaign_state(), refuted),
        (equivalent.campaign_state(), collapsed),
    ] {
        assert_eq!(state.escalation_latch, Some(kind));
        assert_eq!(
            write(&mut run_from(limits, state), 1, 50),
            Err(CampaignRefusal::WritesLocked {
                phase: CampaignPhase::Escalated(kind),
            })
        );
    }
}
