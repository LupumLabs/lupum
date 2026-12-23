//! Stable tags and readable text for the types of [`crate::campaign`].
//!
//! Kept out of `campaign.rs`, whose source is bound to the Lean model extracted from it.

use core::fmt;

use crate::campaign::{CampaignPhase, CampaignRefusal, EscalationKind, GovernanceRole};

/// Writes `tag` and `TAGS` from one table. The `match` is exhaustive, so a new variant does not
/// compile until it has a tag.
macro_rules! tags {
    ($ty:ident { $($variant:pat => $tag:literal,)* }) => {
        impl $ty {
            /// Every tag that [`Self::tag`] returns. A later release may add more.
            pub const TAGS: &'static [&'static str] = &[$($tag),*];

            /// Stable snake_case name of the variant, without its fields.
            #[must_use]
            pub const fn tag(self) -> &'static str {
                match self {
                    $($variant => $tag,)*
                }
            }
        }
    };
}

tags!(CampaignPhase {
    Self::Triage => "triage",
    Self::PaperRedTeam { .. } => "paper_red_team",
    Self::Formalize => "formalize",
    Self::Escalated(_) => "escalated",
    Self::Retired => "retired",
});

tags!(EscalationKind {
    Self::FallbackRefuted { .. } => "fallback_refuted",
    Self::EquivalenceCollapse => "equivalence_collapse",
    Self::NewObstruction { .. } => "new_obstruction",
    Self::PaperRevisionsExhausted => "paper_revisions_exhausted",
    Self::ReviewDebtLimit => "review_debt_limit",
    Self::StallLimit => "stall_limit",
});

tags!(CampaignRefusal {
    Self::WritesLocked { .. } => "writes_locked",
    Self::UnauthorizedRole { .. } => "unauthorized_role",
    Self::EscalationRequired(_) => "escalation_required",
    Self::PendingEntriesExceeded { .. } => "pending_entries_exceeded",
    Self::UnreviewedLocExceeded { .. } => "unreviewed_loc_exceeded",
    Self::StallTurnsExceeded { .. } => "stall_turns_exceeded",
    Self::StallLocExceeded { .. } => "stall_loc_exceeded",
    Self::TurnDeltaTooLarge => "turn_delta_too_large",
    Self::PaperRevisionsExhausted { .. } => "paper_revisions_exhausted",
    Self::UndischargedObstructions { .. } => "undischarged_obstructions",
    Self::MissingRedTeamPass => "missing_red_team_pass",
    Self::InvalidPhaseTransition { .. } => "invalid_phase_transition",
});

impl fmt::Display for GovernanceRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Producer => "producer",
            Self::Adjudicator => "adjudicator",
            Self::Owner => "owner",
        })
    }
}

impl fmt::Display for EscalationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FallbackRefuted { fallback_id } => write!(f, "fallback {fallback_id} refuted"),
            Self::EquivalenceCollapse => f.write_str("target equivalent to the open problem"),
            Self::NewObstruction { bit } => write!(f, "new obstruction {bit}"),
            Self::PaperRevisionsExhausted => f.write_str("paper revisions used up"),
            Self::ReviewDebtLimit => f.write_str("review debt at its ceiling"),
            Self::StallLimit => f.write_str("stalled work at its ceiling"),
        }
    }
}

impl fmt::Display for CampaignPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Triage => f.write_str("triage"),
            Self::PaperRedTeam { revision } => write!(f, "paper red team, revision {revision}"),
            Self::Formalize => f.write_str("formalize"),
            Self::Escalated(kind) => write!(f, "escalated: {kind}"),
            Self::Retired => f.write_str("retired"),
        }
    }
}

impl fmt::Display for CampaignRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WritesLocked { phase } => write!(f, "writes are locked in phase {phase}"),
            Self::UnauthorizedRole { required, actual } => {
                write!(f, "needs the {required} role, not {actual}")
            }
            Self::EscalationRequired(kind) => write!(f, "an owner must act first: {kind}"),
            Self::PendingEntriesExceeded {
                pending,
                requested,
                max,
            } => write!(
                f,
                "{pending} unreviewed entries and {requested} requested, against a ceiling of {max}"
            ),
            Self::UnreviewedLocExceeded {
                unreviewed_loc,
                requested_loc,
                max,
            } => write!(
                f,
                "{unreviewed_loc} unreviewed lines and {requested_loc} requested, against a ceiling of {max}"
            ),
            Self::StallTurnsExceeded { stalled_turns, max } => write!(
                f,
                "{stalled_turns} turns without an advance, against a ceiling of {max}"
            ),
            Self::StallLocExceeded {
                stalled_loc,
                requested_loc,
                max,
            } => write!(
                f,
                "{stalled_loc} lines without an advance and {requested_loc} requested, against a ceiling of {max}"
            ),
            Self::TurnDeltaTooLarge => f.write_str("the turn is larger than was allowed"),
            Self::PaperRevisionsExhausted { revision, max } => write!(
                f,
                "{revision} failed paper revisions, against a ceiling of {max}"
            ),
            Self::UndischargedObstructions { missing_mask } => {
                write!(f, "obstructions not discharged: mask {missing_mask:#x}")
            }
            Self::MissingRedTeamPass => f.write_str("no red-team pass on record"),
            Self::InvalidPhaseTransition { phase } => write!(f, "not possible in phase {phase}"),
        }
    }
}

impl core::error::Error for CampaignRefusal {}

#[cfg(test)]
mod tests {
    use std::string::ToString;
    use std::vec::Vec;

    use super::*;

    /// Tags are a published contract: this table may grow, but no row may change.
    #[test]
    fn every_tag_is_pinned() {
        fn check<T: Copy + ToString>(
            tags: &[&str],
            tag: fn(T) -> &'static str,
            rows: &[(T, &str)],
        ) {
            let pinned: Vec<&str> = rows.iter().map(|&(_, tag)| tag).collect();
            assert_eq!(tags, pinned, "pin the tag of every variant here");
            for &(value, pinned) in rows {
                assert_eq!(tag(value), pinned);
                let text = value.to_string();
                assert!(
                    !text.contains(|c: char| c == '{' || c.is_uppercase()),
                    "{text}"
                );
            }
        }
        use CampaignRefusal as Refusal;

        let phase = CampaignPhase::Triage;
        check(
            CampaignPhase::TAGS,
            CampaignPhase::tag,
            &[
                (phase, "triage"),
                (
                    CampaignPhase::PaperRedTeam { revision: 1 },
                    "paper_red_team",
                ),
                (CampaignPhase::Formalize, "formalize"),
                (
                    CampaignPhase::Escalated(EscalationKind::StallLimit),
                    "escalated",
                ),
                (CampaignPhase::Retired, "retired"),
            ],
        );
        check(
            EscalationKind::TAGS,
            EscalationKind::tag,
            &[
                (
                    EscalationKind::FallbackRefuted { fallback_id: 1 },
                    "fallback_refuted",
                ),
                (EscalationKind::EquivalenceCollapse, "equivalence_collapse"),
                (EscalationKind::NewObstruction { bit: 1 }, "new_obstruction"),
                (
                    EscalationKind::PaperRevisionsExhausted,
                    "paper_revisions_exhausted",
                ),
                (EscalationKind::ReviewDebtLimit, "review_debt_limit"),
                (EscalationKind::StallLimit, "stall_limit"),
            ],
        );
        let (pending, requested) = (1, 1);
        let (unreviewed_loc, stalled_loc, requested_loc) = (1, 1, 1);
        check(
            Refusal::TAGS,
            Refusal::tag,
            &[
                (Refusal::WritesLocked { phase }, "writes_locked"),
                (
                    Refusal::UnauthorizedRole {
                        required: GovernanceRole::Owner,
                        actual: GovernanceRole::Producer,
                    },
                    "unauthorized_role",
                ),
                (
                    Refusal::EscalationRequired(EscalationKind::StallLimit),
                    "escalation_required",
                ),
                (
                    Refusal::PendingEntriesExceeded {
                        pending,
                        requested,
                        max: 1,
                    },
                    "pending_entries_exceeded",
                ),
                (
                    Refusal::UnreviewedLocExceeded {
                        unreviewed_loc,
                        requested_loc,
                        max: 1,
                    },
                    "unreviewed_loc_exceeded",
                ),
                (
                    Refusal::StallTurnsExceeded {
                        stalled_turns: 1,
                        max: 1,
                    },
                    "stall_turns_exceeded",
                ),
                (
                    Refusal::StallLocExceeded {
                        stalled_loc,
                        requested_loc,
                        max: 1,
                    },
                    "stall_loc_exceeded",
                ),
                (Refusal::TurnDeltaTooLarge, "turn_delta_too_large"),
                (
                    Refusal::PaperRevisionsExhausted {
                        revision: 1,
                        max: 1,
                    },
                    "paper_revisions_exhausted",
                ),
                (
                    Refusal::UndischargedObstructions { missing_mask: 0xf0 },
                    "undischarged_obstructions",
                ),
                (Refusal::MissingRedTeamPass, "missing_red_team_pass"),
                (
                    Refusal::InvalidPhaseTransition { phase },
                    "invalid_phase_transition",
                ),
            ],
        );
    }

    #[test]
    fn text_keeps_the_detail_that_a_tag_drops() {
        let phase = CampaignPhase::Escalated(EscalationKind::FallbackRefuted { fallback_id: 275 });
        assert_eq!(
            CampaignRefusal::WritesLocked { phase }.to_string(),
            "writes are locked in phase escalated: fallback 275 refuted"
        );
        let stalled = CampaignRefusal::StallLocExceeded {
            stalled_loc: 3_900,
            requested_loc: 300,
            max: 4_000,
        };
        assert_eq!(
            stalled.to_string(),
            "3900 lines without an advance and 300 requested, against a ceiling of 4000"
        );
    }
}
