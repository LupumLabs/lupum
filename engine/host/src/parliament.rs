//! Clean-room multi-party governance, quorum voting, and constitutional workflow
//! approval engine for `lupum` (`MIT OR Apache-2.0`).
//!
//! Designed as a protocol-compatible companion to `parliament`:
//! - Maintains a weighted chamber of human operators and autonomous agents.
//! - Enforces constitutional quorum (basis points of total voting weight),
//!   supermajority approval thresholds, and constitutional veto powers.
//! - Produces deterministic SHA-256 sealed resolutions suitable for compliance audit trails.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// Voting member registered in the constitutional chamber.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParliamentMember {
    /// Unique member identifier (for example `"operator-lead"`, `"security-agent"`).
    pub member_id: String,
    /// Role label (`"human_operator"`, `"security_reviewer"`, `"routing_agent"`, etc.).
    pub role: String,
    /// Voting weight (`>= 1`).
    pub weight: u32,
    /// True when this member holds constitutional veto authority.
    pub can_veto: bool,
}

/// Ballot cast on a governance proposal.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VoteChoice {
    /// Approve the proposal.
    Approve,
    /// Reject the proposal.
    Reject,
    /// Abstain (counts toward quorum participation without voting approve/reject).
    Abstain,
    /// Constitutional veto (immediately blocks proposal if caster has `can_veto`).
    Veto,
}

/// Lifecycle status of a governance proposal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProposalStatus {
    /// Open and awaiting quorum or decisive votes.
    Open,
    /// Quorum met and approval threshold satisfied.
    Ratified,
    /// Rejected by decisive majority against.
    Rejected,
    /// Blocked by an authorized constitutional veto.
    Vetoed,
}

/// Recorded vote entry on a proposal.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RecordedVote {
    /// Member who cast the ballot.
    pub member_id: String,
    /// Ballot choice.
    pub choice: VoteChoice,
    /// Voting weight at cast time.
    pub weight: u32,
    /// Optional rationale note.
    pub rationale: String,
}

/// One governance proposal and its live tally.
#[derive(Clone, Debug, Serialize)]
pub struct ParliamentProposal {
    /// Monotonic proposal identifier.
    pub proposal_id: u64,
    /// Proposal title.
    pub title: String,
    /// Action or policy change proposed.
    pub action_summary: String,
    /// Member who submitted the proposal.
    pub proposer: String,
    /// Minimum participation quorum in basis points of chamber weight (default `6000` = 60%).
    pub quorum_bps: u16,
    /// Minimum approval threshold in basis points of decisive (`approve + reject`) weight (default `6667` = 2/3).
    pub approval_threshold_bps: u16,
    /// Current lifecycle status.
    pub status: ProposalStatus,
    /// Current participating weight (`approve + reject + abstain + veto`).
    pub participating_weight: u32,
    /// Total approve weight.
    pub approve_weight: u32,
    /// Total reject weight.
    pub reject_weight: u32,
    /// True iff `participating_weight * 10_000 >= total_chamber_weight * quorum_bps`.
    pub quorum_met: bool,
    /// Recorded votes by member.
    pub votes: Vec<RecordedVote>,
    /// Deterministic SHA-256 resolution seal over proposal ID, status, and votes.
    pub resolution_sha256: String,
}

/// Full chamber state returned by `GET /api/v1/parliament/status`.
#[derive(Clone, Debug, Serialize)]
pub struct ParliamentStatusSnapshot {
    /// Chamber title.
    pub chamber_name: String,
    /// Total active voting weight across all registered members.
    pub total_voting_weight: u32,
    /// Registered chamber members.
    pub members: Vec<ParliamentMember>,
    /// Active and resolved proposals.
    pub proposals: Vec<ParliamentProposal>,
}

/// Request body for `POST /api/v1/parliament/proposals`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CreateProposalRequest {
    /// Concise proposal title.
    pub title: String,
    /// Description of the policy or operational change.
    pub action_summary: String,
    /// Registered member ID proposing the change.
    pub proposer: String,
    /// Optional quorum threshold in basis points (`1000..=10000`, default `6000`).
    #[serde(default = "default_quorum_bps")]
    pub quorum_bps: u16,
    /// Optional supermajority approval threshold in basis points (`5001..=10000`, default `6667`).
    #[serde(default = "default_approval_bps")]
    pub approval_threshold_bps: u16,
}

const fn default_quorum_bps() -> u16 {
    6_000
}
const fn default_approval_bps() -> u16 {
    6_667
}

/// Request body for `POST /api/v1/parliament/vote`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CastVoteRequest {
    /// Target proposal identifier.
    pub proposal_id: u64,
    /// Registered member ID casting the ballot.
    pub member_id: String,
    /// Ballot choice (`approve`, `reject`, `abstain`, or `veto`).
    pub choice: VoteChoice,
    /// Optional justification note.
    #[serde(default)]
    pub rationale: Option<String>,
}

/// Stateful constitutional governance chamber.
#[derive(Clone, Debug)]
pub struct ParliamentChamber {
    chamber_name: String,
    members: BTreeMap<String, ParliamentMember>,
    proposals: BTreeMap<u64, ParliamentProposal>,
    next_proposal_id: u64,
}

impl Default for ParliamentChamber {
    fn default() -> Self {
        let mut members = BTreeMap::new();
        for (id, role, weight, can_veto) in [
            ("operator-lead", "human_operator", 4u32, true),
            ("security-officer", "wolfgang_security_reviewer", 3u32, true),
            ("governance-steward", "polis_charter_steward", 2u32, false),
            ("rlvr-optimizer", "lupo_policy_agent", 1u32, false),
        ] {
            members.insert(
                id.to_owned(),
                ParliamentMember {
                    member_id: id.to_owned(),
                    role: role.to_owned(),
                    weight,
                    can_veto,
                },
            );
        }
        let mut chamber = Self {
            chamber_name: "Lupum Constitutional Governance Chamber".into(),
            members,
            proposals: BTreeMap::new(),
            next_proposal_id: 1,
        };
        // Seed one open proposal so the live console has an immediate interactive ballot.
        let _ = chamber.create_proposal(&CreateProposalRequest {
            title: "Promote lupum-reasoner route weight after verified RLVR pass".into(),
            action_summary: "Increase marcellus-reasoner weight by +15% following 100% Lean/Max RLVR pass rate and clean Ethos audit.".into(),
            proposer: "rlvr-optimizer".into(),
            quorum_bps: 6_000,
            approval_threshold_bps: 6_667,
        });
        chamber
    }
}

impl ParliamentChamber {
    /// Total voting weight across all registered chamber members.
    #[must_use]
    pub fn total_weight(&self) -> u32 {
        self.members.values().map(|m| m.weight).sum()
    }

    /// Captures the full chamber snapshot.
    #[must_use]
    pub fn snapshot(&self) -> ParliamentStatusSnapshot {
        ParliamentStatusSnapshot {
            chamber_name: self.chamber_name.clone(),
            total_voting_weight: self.total_weight(),
            members: self.members.values().cloned().collect(),
            proposals: self.proposals.values().cloned().collect(),
        }
    }

    /// Opens a new constitutional governance proposal.
    ///
    /// # Errors
    /// Refuses unregistered proposers, empty titles, or invalid quorum/approval thresholds.
    pub fn create_proposal(
        &mut self,
        req: &CreateProposalRequest,
    ) -> Result<ParliamentProposal, String> {
        let title = req.title.trim();
        let action = req.action_summary.trim();
        let proposer = req.proposer.trim();
        if title.is_empty() || title.len() > 140 {
            return Err("title must be 1..=140 characters".into());
        }
        if action.is_empty() || action.len() > 1000 {
            return Err("action_summary must be 1..=1000 characters".into());
        }
        if !self.members.contains_key(proposer) {
            return Err(format!("unknown proposer `{proposer}`"));
        }
        if !(1_000..=10_000).contains(&req.quorum_bps) {
            return Err("quorum_bps must be in 1000..=10000".into());
        }
        if !(5_001..=10_000).contains(&req.approval_threshold_bps) {
            return Err("approval_threshold_bps must be in 5001..=10000".into());
        }

        let id = self.next_proposal_id;
        self.next_proposal_id = self.next_proposal_id.saturating_add(1);
        let mut proposal = ParliamentProposal {
            proposal_id: id,
            title: title.to_owned(),
            action_summary: action.to_owned(),
            proposer: proposer.to_owned(),
            quorum_bps: req.quorum_bps,
            approval_threshold_bps: req.approval_threshold_bps,
            status: ProposalStatus::Open,
            participating_weight: 0,
            approve_weight: 0,
            reject_weight: 0,
            quorum_met: false,
            votes: Vec::new(),
            resolution_sha256: String::new(),
        };
        proposal.resolution_sha256 = seal_proposal(&proposal);
        self.proposals.insert(id, proposal.clone());
        Ok(proposal)
    }

    /// Records a vote on an open proposal and recomputes quorum and constitutional outcome.
    ///
    /// # Errors
    /// Refuses unknown proposals/members, votes on already-finalized proposals, unauthorized
    /// vetoes, or duplicate ballots by the same member.
    pub fn cast_vote(&mut self, req: &CastVoteRequest) -> Result<ParliamentProposal, String> {
        let member = self
            .members
            .get(req.member_id.trim())
            .cloned()
            .ok_or_else(|| format!("unknown member_id `{}`", req.member_id))?;
        if req.choice == VoteChoice::Veto && !member.can_veto {
            return Err(format!(
                "member `{}` does not hold constitutional veto authority",
                member.member_id
            ));
        }

        let total_weight = self.total_weight();
        let proposal = self
            .proposals
            .get_mut(&req.proposal_id)
            .ok_or_else(|| format!("unknown proposal_id {}", req.proposal_id))?;
        if proposal.status != ProposalStatus::Open {
            return Err(format!(
                "proposal #{} is already finalized ({:?})",
                proposal.proposal_id, proposal.status
            ));
        }
        if proposal
            .votes
            .iter()
            .any(|v| v.member_id == member.member_id)
        {
            return Err(format!(
                "member `{}` already voted on proposal #{}",
                member.member_id, proposal.proposal_id
            ));
        }

        proposal.votes.push(RecordedVote {
            member_id: member.member_id,
            choice: req.choice,
            weight: member.weight,
            rationale: req
                .rationale
                .as_deref()
                .map(str::trim)
                .unwrap_or("")
                .chars()
                .take(240)
                .collect(),
        });

        let mut participating = 0u32;
        let mut approve = 0u32;
        let mut reject = 0u32;
        let mut vetoed = false;
        for v in &proposal.votes {
            participating = participating.saturating_add(v.weight);
            match v.choice {
                VoteChoice::Approve => approve = approve.saturating_add(v.weight),
                VoteChoice::Reject => reject = reject.saturating_add(v.weight),
                VoteChoice::Abstain => {}
                VoteChoice::Veto => vetoed = true,
            }
        }

        proposal.participating_weight = participating;
        proposal.approve_weight = approve;
        proposal.reject_weight = reject;
        proposal.quorum_met = u64::from(participating) * 10_000
            >= u64::from(total_weight) * u64::from(proposal.quorum_bps);

        if vetoed {
            proposal.status = ProposalStatus::Vetoed;
        } else if proposal.quorum_met {
            let decisive = approve.saturating_add(reject);
            if decisive > 0 {
                let approve_bps = (u64::from(approve) * 10_000) / u64::from(decisive);
                if approve_bps >= u64::from(proposal.approval_threshold_bps) {
                    proposal.status = ProposalStatus::Ratified;
                } else {
                    let remaining_weight = total_weight.saturating_sub(participating);
                    let max_possible_approve = approve.saturating_add(remaining_weight);
                    let max_decisive = decisive.saturating_add(remaining_weight);
                    if (u64::from(max_possible_approve) * 10_000)
                        < u64::from(proposal.approval_threshold_bps) * u64::from(max_decisive)
                    {
                        proposal.status = ProposalStatus::Rejected;
                    }
                }
            }
        }

        proposal.resolution_sha256 = seal_proposal(proposal);
        Ok(proposal.clone())
    }
}

fn seal_proposal(p: &ParliamentProposal) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.parliament.resolution.v1\0");
    hasher.update(p.proposal_id.to_be_bytes());
    hasher.update(format!("{:?}", p.status).as_bytes());
    for v in &p.votes {
        hasher.update(b"\0");
        hasher.update(v.member_id.as_bytes());
        hasher.update(format!(":{:?}:{}", v.choice, v.weight).as_bytes());
    }
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enforces_quorum_supermajority_and_constitutional_veto() {
        let mut ch = ParliamentChamber::default();
        // Total weight = 10; quorum = 60% (6); approval = 66.67%.
        let p1 = ch
            .cast_vote(&CastVoteRequest {
                proposal_id: 1,
                member_id: "operator-lead".into(), // weight 4
                choice: VoteChoice::Approve,
                rationale: Some("RLVR metrics verified".into()),
            })
            .expect("first vote");
        assert_eq!(p1.status, ProposalStatus::Open);
        assert!(!p1.quorum_met);

        let p2 = ch
            .cast_vote(&CastVoteRequest {
                proposal_id: 1,
                member_id: "security-officer".into(), // weight 3 -> total 7 >= 6
                choice: VoteChoice::Approve,
                rationale: Some("Wolfgang clean".into()),
            })
            .expect("ratifying vote");
        assert!(p2.quorum_met);
        assert_eq!(p2.status, ProposalStatus::Ratified);

        // New proposal vetoed by security-officer; non-veto member refused.
        let prop2 = ch
            .create_proposal(&CreateProposalRequest {
                title: "Disable secret masking".into(),
                action_summary: "Attempt to bypass Wolfgang".into(),
                proposer: "rlvr-optimizer".into(),
                quorum_bps: 6_000,
                approval_threshold_bps: 6_667,
            })
            .expect("proposal 2");
        assert!(
            ch.cast_vote(&CastVoteRequest {
                proposal_id: prop2.proposal_id,
                member_id: "rlvr-optimizer".into(),
                choice: VoteChoice::Veto,
                rationale: None,
            })
            .is_err()
        );
        let vetoed = ch
            .cast_vote(&CastVoteRequest {
                proposal_id: prop2.proposal_id,
                member_id: "security-officer".into(),
                choice: VoteChoice::Veto,
                rationale: Some("Constitutional security guarantee".into()),
            })
            .expect("authorized veto");
        assert_eq!(vetoed.status, ProposalStatus::Vetoed);
    }
}
