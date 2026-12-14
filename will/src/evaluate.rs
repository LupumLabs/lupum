//! The three questions, answered from a project, its records, and the
//! current bytes of Merci's own files.
//!
//! A record is current when its evidence definition and every input digest
//! match what is in force now. Staleness follows inputs, never software
//! edges. A translation's outputs are committed, so a pin move makes the
//! translation rerun and leaves the proofs that read its outputs pending:
//! they run again only if regeneration changes those files (early cutoff).

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    AXIOM_CEILING, Artifact, AssumptionId, ClaimId, ComponentId, CorrespondenceId, EvidenceId,
    ImplementationSupport, LeanName, Outcome, Pin, Project, Record, RelPath, Sha256, SorrySite,
    Subject, Target,
};

/// The axiom that marks a `sorry` in Lean.
const SORRY_AXIOM: &str = "sorryAx";

/// Current digests of Merci files, as read from disk. `None` marks a file
/// that does not exist.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Observed(pub(crate) BTreeMap<RelPath, Option<Sha256>>);

impl Observed {
    /// Wraps digests read by the caller.
    #[must_use]
    pub const fn new(files: BTreeMap<RelPath, Option<Sha256>>) -> Self {
        Self(files)
    }

    /// Observed digest for `path`, or `None` if missing or unobserved.
    #[must_use]
    pub fn digest(&self, path: &RelPath) -> Option<Sha256> {
        self.0.get(path).copied().flatten()
    }

    /// Records or replaces the observed digest (`None` for absent) of `path`.
    pub fn insert(&mut self, path: RelPath, digest: Option<Sha256>) -> Option<Option<Sha256>> {
        self.0.insert(path, digest)
    }

    /// The Merci files a project's checks read or write.
    #[must_use]
    pub fn needed(project: &Project) -> BTreeSet<RelPath> {
        project
            .evidence()
            .flat_map(|evidence| evidence.inputs().into_iter().chain(evidence.outputs()))
            .filter_map(|artifact| match artifact {
                Artifact::Merci(path) => Some(path),
                Artifact::Pinned(_) => None,
            })
            .collect()
    }
}

/// Why a record no longer describes what is in force.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Drift {
    /// The evidence definition or its configuration changed.
    Definition,
    /// An input's digest differs from the one the checker read.
    Input {
        /// The input.
        artifact: Artifact,
        /// Digest the checker read.
        recorded: Option<Sha256>,
        /// Digest in force now.
        current: Option<Sha256>,
    },
    /// A committed output differs from the one the check produced.
    Output {
        /// The output.
        artifact: Artifact,
        /// Digest the check produced.
        recorded: Option<Sha256>,
        /// Digest committed now.
        current: Option<Sha256>,
    },
    /// An input is produced by other evidence that must run again first.
    Upstream {
        /// The producing evidence.
        evidence: EvidenceId,
        /// The input it produces.
        artifact: Artifact,
    },
}

/// Whether a record speaks for the current inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Freshness {
    /// Definition and every input match.
    Current,
    /// Something changed since the check ran.
    Stale(Vec<Drift>),
    /// The check has never been recorded.
    Missing,
}

/// One piece of evidence under the current inputs and target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceState {
    /// Whether the record is current.
    pub freshness: Freshness,
    /// The recorded outcome, current or not.
    pub outcome: Option<Outcome>,
    /// Whether its configuration covers the asked target.
    pub applies: bool,
}

impl EvidenceState {
    /// Current, applicable, and passed.
    #[must_use]
    pub const fn holds(&self) -> bool {
        self.applies
            && matches!(self.freshness, Freshness::Current)
            && matches!(self.outcome, Some(Outcome::Pass { .. }))
    }

    /// Must run before it can say anything about the current inputs.
    #[must_use]
    pub const fn pending(&self) -> bool {
        !matches!(self.freshness, Freshness::Current)
    }
}

/// How well a claim is checked now. Ordered from weakest to strongest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimStatus {
    /// No support holds or can hold without new work.
    Unsupported,
    /// A model theorem holds but no correspondence carries it to the code.
    ModelOnly,
    /// The best support is a statement whose proof is `sorry`.
    Open,
    /// A support would hold but its evidence must run again.
    Suspended,
    /// A support holds and every premise is supported.
    Supported,
}

impl ClaimStatus {
    /// Lowercase name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::ModelOnly => "model only",
            Self::Open => "open",
            Self::Suspended => "suspended",
            Self::Supported => "supported",
        }
    }
}

/// How one support stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SupportStatus {
    /// Its evidence was checked under another pointer width.
    Inapplicable,
    /// Its evidence failed, was refused, or names nothing it should.
    Fails,
    /// The model side holds; the correspondence does not.
    ModelOnly,
    /// The theorem's proof is `sorry`.
    Open,
    /// Its evidence must run again.
    Pending,
    /// Current evidence establishes it.
    Holds,
}

impl SupportStatus {
    const fn claim(self) -> ClaimStatus {
        match self {
            Self::Holds => ClaimStatus::Supported,
            Self::Pending => ClaimStatus::Suspended,
            Self::Open => ClaimStatus::Open,
            Self::ModelOnly => ClaimStatus::ModelOnly,
            Self::Fails | Self::Inapplicable => ClaimStatus::Unsupported,
        }
    }

    /// Lowercase name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inapplicable => "not for this target",
            Self::Fails => "fails",
            Self::ModelOnly => "model only",
            Self::Open => "open",
            Self::Pending => "pending",
            Self::Holds => "holds",
        }
    }
}

/// One support of a claim and how it stands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SupportEval {
    /// A checker on the implementation.
    Checked {
        /// The evidence.
        evidence: EvidenceId,
        /// Its standing.
        status: SupportStatus,
    },
    /// A model claim carried over by a correspondence.
    ViaModel {
        /// The model claim.
        claim: ClaimId,
        /// The correspondence.
        correspondence: CorrespondenceId,
        /// The correspondence's evidence; `None` when it is open.
        evidence: Option<EvidenceId>,
        /// Its standing.
        status: SupportStatus,
    },
    /// A Lean theorem about a model.
    Theorem {
        /// The Lean evidence.
        evidence: EvidenceId,
        /// The theorem.
        theorem: LeanName,
        /// Its axioms in the record, if recorded.
        axioms: Option<Vec<String>>,
        /// Its standing.
        status: SupportStatus,
    },
}

impl SupportEval {
    /// The standing of this support.
    #[must_use]
    pub const fn status(&self) -> SupportStatus {
        match self {
            Self::Checked { status, .. }
            | Self::ViaModel { status, .. }
            | Self::Theorem { status, .. } => *status,
        }
    }
}

/// A claim, its supports, its premises, and its overall standing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaimEval {
    /// Overall standing: the best support, capped by the weakest premise.
    pub status: ClaimStatus,
    /// Each support in manifest order.
    pub supports: Vec<SupportEval>,
    /// Each premise and its standing.
    pub premises: Vec<(ClaimId, ClaimStatus)>,
}

/// What a pin move would make run again, and what it would cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Impact {
    /// Every changed file: path, digest before, digest after.
    pub changed: Vec<(RelPath, Option<Sha256>, Option<Sha256>)>,
    /// Evidence that is not current at the destination: it must run again.
    pub rerun: Vec<EvidenceId>,
    /// Evidence reading outputs of rerun evidence: it runs again only if
    /// regeneration changes those outputs.
    pub pending: Vec<EvidenceId>,
    /// Claims whose standing drops: id, before, after.
    pub claims: Vec<(ClaimId, ClaimStatus, ClaimStatus)>,
    /// Components relying on a claim whose standing drops.
    pub components: Vec<ComponentId>,
    /// Changed files that define components but that no check reads: the
    /// move changes software edges only.
    pub software_only: Vec<RelPath>,
    /// Changed files that no component or check names.
    pub untracked: Vec<RelPath>,
}

/// Answers questions about one project under one target.
#[derive(Debug)]
pub struct Evaluator<'a> {
    project: &'a Project,
    observed: Observed,
    target: Target,
    states: BTreeMap<EvidenceId, EvidenceState>,
    claims: BTreeMap<ClaimId, ClaimEval>,
    records: &'a BTreeMap<EvidenceId, Record>,
}

/// Named theorems whose recorded axioms include `sorryAx`.
fn open_named(theorems: &BTreeMap<LeanName, Vec<String>>) -> impl Iterator<Item = String> + '_ {
    theorems
        .iter()
        .filter(|(_, axioms)| axioms.iter().any(|axiom| axiom == SORRY_AXIOM))
        .map(|(theorem, _)| theorem.to_string())
}

fn recorded_axioms(outcome: Option<&Outcome>, theorem: &LeanName) -> Option<Vec<String>> {
    match outcome? {
        Outcome::Pass { theorems, .. } | Outcome::Open { theorems, .. } => {
            theorems.get(theorem).cloned()
        }
        Outcome::Fail { .. } | Outcome::Refused { .. } => None,
    }
}

/// Every claim after the claims it depends on: its premises and the model
/// claims its supports carry over. Validation rules out cycles; the walk is
/// iterative so a deep but valid manifest cannot exhaust the stack.
fn dependency_order(project: &Project) -> Vec<ClaimId> {
    let dependencies = |id: &ClaimId| -> Vec<ClaimId> {
        let claim = project.claim(id).expect("validated claim");
        let mut out = claim.premises.clone();
        if let Subject::Implementation { supports, .. } = &claim.subject {
            out.extend(supports.iter().filter_map(|support| match support {
                ImplementationSupport::ViaModel { claim, .. } => Some(claim.clone()),
                ImplementationSupport::Checked(_) => None,
            }));
        }
        out
    };
    let mut order = Vec::new();
    let mut done = BTreeSet::new();
    for root in project.claims() {
        let mut stack = vec![(root.id.clone(), false)];
        while let Some((id, expanded)) = stack.pop() {
            if done.contains(&id) {
                continue;
            }
            if expanded {
                done.insert(id.clone());
                order.push(id);
            } else {
                let pending: Vec<ClaimId> = dependencies(&id)
                    .into_iter()
                    .filter(|dependency| !done.contains(dependency))
                    .collect();
                stack.push((id, true));
                stack.extend(pending.into_iter().map(|dependency| (dependency, false)));
            }
        }
    }
    order
}

/// The state of every piece of evidence if `pin` were in force: each record
/// is compared with the pinned digests `pin` names and the Merci files as
/// they are now.
fn states_at(
    project: &Project,
    records: &BTreeMap<EvidenceId, Record>,
    observed: &Observed,
    pin: &Pin,
    target: Target,
) -> BTreeMap<EvidenceId, EvidenceState> {
    project
        .evidence()
        .map(|evidence| {
            let configuration = project
                .configuration(&evidence.configuration)
                .expect("validated configuration");
            let current = |artifact: &Artifact| match artifact {
                Artifact::Pinned(path) => pin.files.get(path).copied(),
                Artifact::Merci(path) => observed.0.get(path).copied().flatten(),
            };
            let record = records.get(&evidence.id);
            let freshness = record.map_or(Freshness::Missing, |record| {
                let mut drift = Vec::new();
                let declared = evidence.inputs();
                // A passing translation must record exactly its declared
                // outputs; any other record must record none. A record missing
                // an output would otherwise escape output drift.
                let expected = if matches!(record.outcome, Outcome::Pass { .. }) {
                    evidence.outputs()
                } else {
                    BTreeSet::new()
                };
                if record.definition != project.definition(evidence)
                    || !record.inputs.keys().eq(declared.iter())
                    || !record.outputs.keys().eq(expected.iter())
                {
                    drift.push(Drift::Definition);
                }
                for artifact in declared {
                    let recorded = record.inputs.get(&artifact).copied();
                    let now = current(&artifact);
                    if recorded != now {
                        drift.push(Drift::Input {
                            artifact,
                            recorded,
                            current: now,
                        });
                    }
                }
                for (artifact, recorded) in &record.outputs {
                    let now = current(artifact);
                    if Some(*recorded) != now {
                        drift.push(Drift::Output {
                            artifact: artifact.clone(),
                            recorded: Some(*recorded),
                            current: now,
                        });
                    }
                }
                if drift.is_empty() {
                    Freshness::Current
                } else {
                    Freshness::Stale(drift)
                }
            });
            let state = EvidenceState {
                freshness,
                outcome: record.map(|record| record.outcome.clone()),
                applies: configuration.covers(target),
            };
            (evidence.id.clone(), state)
        })
        .collect()
}

impl<'a> Evaluator<'a> {
    /// Evaluates every piece of evidence and every claim.
    #[must_use]
    pub fn new(
        project: &'a Project,
        records: &'a BTreeMap<EvidenceId, Record>,
        observed: &Observed,
        target: Target,
    ) -> Self {
        let states = states_at(project, records, observed, &project.pin, target);
        Self::with_states(project, records, observed.clone(), target, states)
    }

    fn with_states(
        project: &'a Project,
        records: &'a BTreeMap<EvidenceId, Record>,
        observed: Observed,
        target: Target,
        states: BTreeMap<EvidenceId, EvidenceState>,
    ) -> Self {
        let mut evaluator = Self {
            project,
            observed,
            target,
            states,
            claims: BTreeMap::new(),
            records,
        };
        for id in dependency_order(project) {
            evaluator.evaluate(&id);
        }
        evaluator
    }

    /// Evaluates one claim whose dependencies are already evaluated.
    fn evaluate(&mut self, id: &ClaimId) {
        let claim = self.project.claim(id).expect("validated claim");
        let supports: Vec<SupportEval> = match &claim.subject {
            Subject::Implementation { supports, .. } => supports
                .iter()
                .map(|support| match support {
                    ImplementationSupport::Checked(evidence) => SupportEval::Checked {
                        evidence: evidence.clone(),
                        status: self.checked(evidence),
                    },
                    ImplementationSupport::ViaModel {
                        claim,
                        correspondence,
                    } => {
                        let model = self.claims[claim].status;
                        let link = self
                            .project
                            .correspondence(correspondence)
                            .expect("validated correspondence")
                            .evidence();
                        let state = link.map(|link| &self.states[link]);
                        let status = match state {
                            Some(state) if !state.applies => SupportStatus::Inapplicable,
                            Some(state) if state.holds() || state.pending() => {
                                // The link holds or will be rechecked: the model
                                // decides, and a pending link caps it at pending.
                                match (model, state.holds()) {
                                    (ClaimStatus::Supported, true) => SupportStatus::Holds,
                                    (ClaimStatus::Supported | ClaimStatus::Suspended, _) => {
                                        SupportStatus::Pending
                                    }
                                    (ClaimStatus::Open, _) => SupportStatus::Open,
                                    (ClaimStatus::ModelOnly | ClaimStatus::Unsupported, _) => {
                                        SupportStatus::Fails
                                    }
                                }
                            }
                            // The link failed, was refused, or is open. "Model only"
                            // means the model theorem holds now, so anything less
                            // on the model side is no support at all.
                            _ if model == ClaimStatus::Supported => SupportStatus::ModelOnly,
                            _ => SupportStatus::Fails,
                        };
                        SupportEval::ViaModel {
                            claim: claim.clone(),
                            correspondence: correspondence.clone(),
                            evidence: link.cloned(),
                            status,
                        }
                    }
                })
                .collect(),
            Subject::Model { supports, .. } => supports
                .iter()
                .map(|support| {
                    let state = &self.states[&support.evidence];
                    let axioms = recorded_axioms(state.outcome.as_ref(), &support.theorem);
                    let status = if !state.applies {
                        SupportStatus::Inapplicable
                    } else if state.pending() {
                        SupportStatus::Pending
                    } else {
                        match (&state.outcome, &axioms) {
                            (Some(Outcome::Pass { .. } | Outcome::Open { .. }), Some(axioms)) => {
                                // Records are committed text; enforce the ceiling here too.
                                let foreign = axioms.iter().any(|axiom| {
                                    axiom != SORRY_AXIOM && !AXIOM_CEILING.contains(&axiom.as_str())
                                });
                                if foreign {
                                    SupportStatus::Fails
                                } else if axioms.iter().any(|axiom| axiom == SORRY_AXIOM) {
                                    SupportStatus::Open
                                } else {
                                    SupportStatus::Holds
                                }
                            }
                            _ => SupportStatus::Fails,
                        }
                    };
                    SupportEval::Theorem {
                        evidence: support.evidence.clone(),
                        theorem: support.theorem.clone(),
                        axioms,
                        status,
                    }
                })
                .collect(),
        };
        let premises: Vec<(ClaimId, ClaimStatus)> = claim
            .premises
            .iter()
            .map(|premise| (premise.clone(), self.claims[premise].status))
            .collect();
        let own = supports
            .iter()
            .map(|support| support.status().claim())
            .max()
            .unwrap_or(ClaimStatus::Unsupported);
        let status = premises.iter().fold(own, |status, (_, premise)| {
            status.min(match premise {
                ClaimStatus::ModelOnly => ClaimStatus::Unsupported,
                other => *other,
            })
        });
        self.claims.insert(
            id.clone(),
            ClaimEval {
                status,
                supports,
                premises,
            },
        );
    }

    fn checked(&self, evidence: &EvidenceId) -> SupportStatus {
        let state = &self.states[evidence];
        if !state.applies {
            SupportStatus::Inapplicable
        } else if state.pending() {
            SupportStatus::Pending
        } else if state.holds() {
            SupportStatus::Holds
        } else {
            SupportStatus::Fails
        }
    }

    /// The project under evaluation.
    #[must_use]
    pub const fn project(&self) -> &'a Project {
        self.project
    }

    /// The target under evaluation.
    #[must_use]
    pub const fn target(&self) -> Target {
        self.target
    }

    /// The state of one piece of evidence.
    ///
    /// # Panics
    ///
    /// Panics if `id` is not evidence of this project.
    #[must_use]
    pub fn evidence(&self, id: &EvidenceId) -> &EvidenceState {
        &self.states[id]
    }

    /// The recorded result of one piece of evidence, current or not.
    #[must_use]
    pub fn record(&self, id: &EvidenceId) -> Option<&'a Record> {
        self.records.get(id)
    }

    /// The second question: how one claim is checked and how it stands.
    ///
    /// # Panics
    ///
    /// Panics if `id` is not a claim of this project.
    #[must_use]
    pub fn claim(&self, id: &ClaimId) -> &ClaimEval {
        &self.claims[id]
    }

    /// The first question: claims about `component` and claims it relies on,
    /// closed under premises, in discovery order.
    #[must_use]
    pub fn relied_on(&self, component: &ComponentId) -> Vec<ClaimId> {
        let Some(unit) = self.project.component(component) else {
            return Vec::new();
        };
        let mut found = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending: Vec<ClaimId> = self
            .project
            .claims()
            .filter(|claim| {
                matches!(&claim.subject, Subject::Implementation { component: about, .. } if about == component)
            })
            .map(|claim| claim.id.clone())
            .chain(unit.relies.iter().cloned())
            .collect();
        pending.reverse();
        while let Some(id) = pending.pop() {
            if !seen.insert(id.clone()) {
                continue;
            }
            let premises = &self.project.claim(&id).expect("validated claim").premises;
            pending.extend(premises.iter().rev().cloned());
            found.push(id);
        }
        found
    }

    /// Every assumption a support rests on: the claim's own, its evidence's
    /// and correspondence's, and those inherited through model claims and
    /// premises, taking each inherited claim's strongest supports.
    #[must_use]
    pub fn assumptions(&self, claim: &ClaimId, support: &SupportEval) -> BTreeSet<AssumptionId> {
        let mut out = BTreeSet::new();
        let mut inherited = Vec::new();
        self.support_assumptions(claim, support, &mut out, &mut inherited);
        // A worklist with a visited set: shared premises are walked once and
        // depth costs no stack.
        let mut visited = BTreeSet::from([claim.clone()]);
        while let Some(next) = inherited.pop() {
            if !visited.insert(next.clone()) {
                continue;
            }
            let eval = self.claim(&next);
            let best = eval.supports.iter().map(SupportEval::status).max();
            let mut strongest = eval
                .supports
                .iter()
                .filter(|inner| Some(inner.status()) == best)
                .peekable();
            if strongest.peek().is_none() {
                let declared = self.project.claim(&next).expect("validated claim");
                out.extend(declared.assumes.iter().cloned());
                inherited.extend(declared.premises.iter().cloned());
            }
            for inner in strongest {
                self.support_assumptions(&next, inner, &mut out, &mut inherited);
            }
        }
        out
    }

    /// Adds what one support rests on directly, and queues the claims it
    /// inherits from.
    fn support_assumptions(
        &self,
        claim: &ClaimId,
        support: &SupportEval,
        out: &mut BTreeSet<AssumptionId>,
        inherited: &mut Vec<ClaimId>,
    ) {
        let project = self.project;
        let declared = project.claim(claim).expect("validated claim");
        out.extend(declared.assumes.iter().cloned());
        let evidence_assumes = |id: &EvidenceId| {
            project
                .evidence_item(id)
                .expect("validated evidence")
                .assumes
                .clone()
        };
        match support {
            SupportEval::Checked { evidence, .. } | SupportEval::Theorem { evidence, .. } => {
                out.extend(evidence_assumes(evidence));
            }
            SupportEval::ViaModel {
                claim: model,
                correspondence,
                evidence,
                ..
            } => {
                let link = project.correspondence(correspondence).expect("validated");
                out.extend(link.assumes.iter().cloned());
                if let Some(evidence) = evidence {
                    out.extend(evidence_assumes(evidence));
                }
                inherited.push(model.clone());
            }
        }
        inherited.extend(declared.premises.iter().cloned());
    }

    /// Every `sorry` Lean reported, with the evidence that found it and
    /// whether that record is current.
    #[must_use]
    pub fn open_sorry(&self) -> Vec<(EvidenceId, SorrySite, bool)> {
        self.project
            .evidence()
            .filter_map(|evidence| {
                let state = &self.states[&evidence.id];
                match &state.outcome {
                    Some(Outcome::Open { sorry, .. }) => Some(
                        sorry
                            .iter()
                            .map(|site| (evidence.id.clone(), site.clone(), !state.pending()))
                            .collect::<Vec<_>>(),
                    ),
                    _ => None,
                }
            })
            .flatten()
            .collect()
    }

    /// Every recorded declaration that depends on `sorryAx`: named theorems
    /// whose axioms include it and declarations the sweep of the checked
    /// modules found, with the evidence and whether its record is current.
    /// This catches open proofs Lean reported without a source position or
    /// did not warn about at all.
    #[must_use]
    pub fn open_declarations(&self) -> Vec<(EvidenceId, String, bool)> {
        self.project
            .evidence()
            .flat_map(|evidence| {
                let state = &self.states[&evidence.id];
                let current = !state.pending();
                let mut names: BTreeSet<String> = BTreeSet::new();
                match &state.outcome {
                    Some(Outcome::Pass { theorems, .. }) => {
                        names.extend(open_named(theorems));
                    }
                    Some(Outcome::Open {
                        theorems,
                        unfinished,
                        ..
                    }) => {
                        names.extend(open_named(theorems));
                        names.extend(unfinished.iter().cloned());
                    }
                    _ => {}
                }
                names
                    .into_iter()
                    .map(move |name| (evidence.id.clone(), name, current))
            })
            .collect()
    }

    /// Lean evidence that is not both current and passed: until it is, the
    /// completeness of its proofs is unknown.
    #[must_use]
    pub fn unsettled_lean(&self) -> Vec<EvidenceId> {
        self.project
            .evidence()
            .filter(|evidence| matches!(evidence.check, crate::Check::Lean(_)))
            .filter(|evidence| {
                let state = &self.states[&evidence.id];
                state.pending() || !matches!(state.outcome, Some(Outcome::Pass { .. }))
            })
            .map(|evidence| evidence.id.clone())
            .collect()
    }

    /// The third question: what moving the pin to `next` would make run
    /// again, and which claims and components it would leave unchecked.
    #[must_use]
    pub fn impact(&self, next: &Pin) -> Impact {
        let changed = self.project.pin.changed(next);
        let paths: BTreeSet<&RelPath> = changed.iter().map(|(path, ..)| path).collect();
        // Freshness at the destination is judged against the records, not
        // against the current pin: moving back to the revision the records
        // cover reruns nothing.
        let mut states = states_at(
            self.project,
            self.records,
            &self.observed,
            next,
            self.target,
        );
        let mut drift: BTreeMap<EvidenceId, Vec<Drift>> = states
            .iter()
            .filter_map(|(id, state)| match &state.freshness {
                Freshness::Current => None,
                Freshness::Stale(reasons) => Some((id.clone(), reasons.clone())),
                Freshness::Missing => Some((id.clone(), Vec::new())),
            })
            .collect();
        let rerun: Vec<EvidenceId> = drift.keys().cloned().collect();
        let mut pending = Vec::new();
        loop {
            let produced: BTreeMap<Artifact, EvidenceId> = self
                .project
                .evidence()
                .filter(|evidence| drift.contains_key(&evidence.id))
                .flat_map(|evidence| {
                    evidence
                        .outputs()
                        .into_iter()
                        .map(|output| (output, evidence.id.clone()))
                })
                .collect();
            let reached: Vec<(EvidenceId, Drift)> = self
                .project
                .evidence()
                .filter(|evidence| !drift.contains_key(&evidence.id))
                .flat_map(|evidence| {
                    evidence.inputs().into_iter().filter_map(|input| {
                        produced.get(&input).map(|producer| {
                            (
                                evidence.id.clone(),
                                Drift::Upstream {
                                    evidence: producer.clone(),
                                    artifact: input,
                                },
                            )
                        })
                    })
                })
                .collect();
            if reached.is_empty() {
                break;
            }
            for (id, upstream) in reached {
                if !drift.contains_key(&id) {
                    pending.push(id.clone());
                }
                drift.entry(id).or_default().push(upstream);
            }
        }
        // Evidence current at the destination but downstream of a rerun waits
        // on it; everything else keeps its destination state.
        for id in &pending {
            let reasons = drift.remove(id).unwrap_or_default();
            states.get_mut(id).expect("project evidence").freshness = Freshness::Stale(reasons);
        }
        let after = Self::with_states(
            self.project,
            self.records,
            self.observed.clone(),
            self.target,
            states,
        );
        let claims: Vec<(ClaimId, ClaimStatus, ClaimStatus)> = self
            .project
            .claims()
            .filter_map(|claim| {
                let before = self.claims[&claim.id].status;
                let now = after.claims[&claim.id].status;
                (now < before).then(|| (claim.id.clone(), before, now))
            })
            .collect();
        let dropped: BTreeSet<&ClaimId> = claims.iter().map(|(id, ..)| id).collect();
        let components = self
            .project
            .components()
            .filter(|component| {
                self.relied_on(&component.id)
                    .iter()
                    .any(|id| dropped.contains(id))
            })
            .map(|component| component.id.clone())
            .collect();
        let read: BTreeSet<RelPath> = self
            .project
            .evidence()
            .flat_map(|evidence| evidence.inputs())
            .filter_map(|artifact| match artifact {
                Artifact::Pinned(path) => Some(path),
                Artifact::Merci(_) => None,
            })
            .collect();
        let defined: BTreeSet<&RelPath> = self
            .project
            .components()
            .filter_map(|unit| unit.file.as_ref())
            .collect();
        let unread = || paths.iter().copied().filter(|path| !read.contains(*path));
        Impact {
            software_only: unread()
                .filter(|path| defined.contains(path))
                .cloned()
                .collect(),
            untracked: unread()
                .filter(|path| !defined.contains(path))
                .cloned()
                .collect(),
            changed,
            rerun,
            pending,
            claims,
            components,
        }
    }
}

#[cfg(test)]
pub(crate) mod tests;
