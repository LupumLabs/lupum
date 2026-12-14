//! Node-API bindings for the Wills verification orchestrator.

use napi::{Error, Result, Status};
use napi_derive::napi;
use wills::{
    ClaimId, ComponentId, Drift, Evaluator, EvidenceId, Freshness, LoadError, Loaded, Pin,
    PointerWidth, ProjectId, SupportEval, Target, Workspace as RustWorkspace,
    less::{Less, Withheld},
    workspace::{MAX_FILE, check_command},
};

const MAX_PIN_BYTES: usize = MAX_FILE as usize;

fn load_error_to_napi(error: LoadError) -> Error {
    match error {
        LoadError::Io { .. } => Error::new(Status::GenericFailure, error.to_string()),
        LoadError::Refused { .. } => Error::new(Status::InvalidArg, error.to_string()),
    }
}

fn parse_pointer_width(value: Option<f64>) -> Result<Option<PointerWidth>> {
    let Some(bits) = value else {
        return Ok(None);
    };
    if !bits.is_finite() || bits.fract() != 0.0 || !(0.0..=255.0).contains(&bits) {
        return Err(Error::new(
            Status::InvalidArg,
            "pointerWidth must be 16, 32, 64, or omitted",
        ));
    }
    PointerWidth::try_from(bits as u8)
        .map(Some)
        .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))
}

fn format_drift(drift: &Drift) -> String {
    match drift {
        Drift::Definition => "definition".to_owned(),
        Drift::Input { artifact, .. } => format!("input:{artifact}"),
        Drift::Output { artifact, .. } => format!("output:{artifact}"),
        Drift::Upstream { evidence, artifact } => format!("upstream:{evidence}:{artifact}"),
    }
}

/// Options for loading a project under a build target.
#[napi(object)]
pub struct LoadOptions {
    /// Target pointer width in bits (`16`, `32`, or `64`). Omit for unconstrained.
    pub pointer_width: Option<f64>,
}

/// Options for rendering a shell-escaped `wills check` repair command.
#[napi(object)]
pub struct CheckCommandOptions {
    /// Optional workspace `--root` argument to include in the command.
    pub root: Option<String>,
}

/// Evaluation state of one evidence item.
#[napi(object)]
pub struct EvidenceStatus {
    /// Evidence identifier.
    pub id: String,
    /// `"current"`, `"stale"`, or `"missing"`.
    pub freshness: String,
    /// Recorded outcome verdict (`"pass"`, `"open"`, `"fail"`, `"refused"`), if present.
    pub outcome: Option<String>,
    /// Whether this evidence applies to the evaluated target.
    pub applies: bool,
    /// Whether the evidence is current, applicable, and passed.
    pub holds: bool,
    /// Whether the evidence must rerun before speaking for current inputs.
    pub pending: bool,
    /// Recorded drift entries when stale.
    pub drifts: Vec<String>,
}

/// Evaluation of one support entry on a claim.
#[napi(object)]
pub struct SupportEvaluation {
    /// Support kind (`"checked"`, `"via-model"`, or `"theorem"`).
    pub kind: String,
    /// Standing string (`"holds"`, `"pending"`, `"open"`, `"model only"`, `"fails"`, or `"not for this target"`).
    pub status: String,
    /// Associated evidence identifier, if any.
    pub evidence: Option<String>,
    /// Associated model claim identifier for `"via-model"` supports.
    pub claim: Option<String>,
    /// Associated correspondence identifier for `"via-model"` supports.
    pub correspondence: Option<String>,
    /// Associated Lean theorem name for `"theorem"` supports.
    pub theorem: Option<String>,
    /// Recorded axioms for `"theorem"` supports, if recorded.
    pub axioms: Option<Vec<String>>,
}

/// Premise claim identifier and its evaluated standing.
#[napi(object)]
pub struct PremiseStatus {
    /// Premise claim identifier.
    pub claim: String,
    /// Evaluated standing string for the premise.
    pub status: String,
}

/// Standing, supports, and premises of one claim.
#[napi(object)]
pub struct ClaimEvaluation {
    /// Claim identifier.
    pub id: String,
    /// Overall standing (`"supported"`, `"suspended"`, `"open"`, `"model only"`, or `"unsupported"`).
    pub status: String,
    /// Evaluated supports in manifest order.
    pub supports: Vec<SupportEvaluation>,
    /// Premise evaluations in manifest order.
    pub premises: Vec<PremiseStatus>,
}

/// File digest transition between the current pin and a proposed pin.
#[napi(object)]
pub struct ChangedFile {
    /// Tracked relative file path.
    pub path: String,
    /// Previous SHA-256 hex digest, if the file existed before.
    pub before: Option<String>,
    /// Next SHA-256 hex digest, if the file exists after.
    pub after: Option<String>,
}

/// Standing transition for one claim affected by a pin move.
#[napi(object)]
pub struct ClaimImpact {
    /// Affected claim identifier.
    pub claim: String,
    /// Standing before the pin move.
    pub before: String,
    /// Standing after the pin move.
    pub after: String,
}

/// Staleness and invalidation impact of moving to a new pin.
#[napi(object)]
pub struct ImpactReport {
    /// Every changed file and its before/after digests.
    pub changed: Vec<ChangedFile>,
    /// Evidence that must rerun immediately.
    pub rerun: Vec<String>,
    /// Downstream evidence that reruns only if upstream regeneration changes its outputs.
    pub pending: Vec<String>,
    /// Claims whose standing drops under the new pin.
    pub claims: Vec<ClaimImpact>,
    /// Components relying on a claim whose standing drops.
    pub components: Vec<String>,
    /// Changed files belonging to components that no check reads.
    pub software_only: Vec<String>,
    /// Changed files named by neither components nor checks.
    pub untracked: Vec<String>,
}

/// Dependency cone reached by one claim's proof argument.
#[napi(object)]
pub struct ClaimCone {
    /// Root claim identifier.
    pub claim: String,
    /// All claims in the cone.
    pub claims: Vec<String>,
    /// All evidence items in the cone.
    pub evidence: Vec<String>,
    /// Lean declarations reached by the cone.
    pub declarations: Vec<String>,
    /// Checked Lean modules defining those declarations.
    pub modules: Vec<String>,
    /// External Lean modules directly imported or used by those declarations.
    pub reaches: Vec<String>,
    /// Lean evidence missing a recorded graph.
    pub ungraphed: Vec<String>,
    /// Lean evidence whose recorded graph is stale.
    pub stale: Vec<String>,
    /// Whether every needed graph was recorded and is current.
    pub settled: bool,
}

/// Unreached declarations in one checked Lean module.
#[napi(object)]
pub struct UnreachedModule {
    /// Lean module name.
    pub module: String,
    /// Whether the module is generated by a translation step.
    pub generated: bool,
    /// Written declarations absent from all recorded proof terms and source mentions.
    pub declarations: Vec<String>,
    /// Written declarations absent from proof terms but named in checked source.
    pub mentioned: Vec<String>,
    /// Lean-derived auxiliary declarations.
    pub auxiliary: Vec<String>,
}

/// Result of unreached-declaration analysis (either settled modules or withheld evidence).
#[napi(object)]
pub struct UnreachedReport {
    /// Whether pruning advice is withheld due to stale or missing graphs.
    pub is_withheld: bool,
    /// Per-module unreached declaration lists (empty when withheld).
    pub modules: Vec<UnreachedModule>,
    /// Stale Lean evidence causing withholding.
    pub stale: Vec<String>,
    /// Ungraphed Lean evidence causing withholding.
    pub ungraphed: Vec<String>,
}

/// An open `sorry` declaration and the claims it holds back.
#[napi(object)]
pub struct SorryBlocker {
    /// Lean declaration name depending on `sorryAx`.
    pub declaration: String,
    /// Lean evidence item that reported it.
    pub evidence: String,
    /// Whether that evidence record is current.
    pub current: bool,
    /// Claims whose cones include this declaration.
    pub claims: Vec<String>,
    /// Whether every claim cone was settled (so `claims` is exact).
    pub certain: bool,
}

/// A Merci/Wills workspace directory on disk.
#[napi]
pub struct Workspace {
    inner: RustWorkspace,
}

#[napi]
impl Workspace {
    /// Open and validate a workspace root directory.
    #[napi(factory)]
    pub fn open(root: String) -> Result<Self> {
        let inner = RustWorkspace::open(&root).map_err(load_error_to_napi)?;
        Ok(Self { inner })
    }

    /// Canonicalized workspace root path as a string.
    #[napi(getter)]
    pub fn root(&self) -> String {
        self.inner.root().display().to_string()
    }

    /// Sorted project identifiers present in this workspace.
    #[napi]
    pub fn projects(&self) -> Result<Vec<String>> {
        let ids = self.inner.projects().map_err(load_error_to_napi)?;
        Ok(ids.into_iter().map(|id| id.to_string()).collect())
    }

    /// Canonical JSON representation of `project`'s current pin.
    #[napi]
    pub fn pin_json(&self, project: String) -> Result<String> {
        let id = ProjectId::new(&project)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pin = self.inner.pin(&id).map_err(load_error_to_napi)?;
        Ok(pin.to_json())
    }

    /// Load `project`, its committed records, and current files for evaluation.
    #[napi]
    pub fn load(&self, project: String, options: Option<LoadOptions>) -> Result<ProjectEvaluation> {
        let id = ProjectId::new(&project)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pointer_width = parse_pointer_width(options.and_then(|o| o.pointer_width))?;
        let loaded = self.inner.load(&id).map_err(load_error_to_napi)?;
        Ok(ProjectEvaluation {
            loaded,
            target: Target { pointer_width },
        })
    }
}

/// Frozen snapshot of a loaded project evaluated under one build target.
#[napi]
pub struct ProjectEvaluation {
    loaded: Loaded,
    target: Target,
}

impl ProjectEvaluation {
    fn evaluator(&self) -> Evaluator<'_> {
        Evaluator::new(
            &self.loaded.project,
            &self.loaded.records,
            &self.loaded.observed,
            self.target,
        )
    }
}

#[napi]
impl ProjectEvaluation {
    /// Project identifier.
    #[napi(getter)]
    pub fn project_id(&self) -> String {
        self.loaded.project.id.to_string()
    }

    /// Display name from `project.toml`.
    #[napi(getter)]
    pub fn name(&self) -> String {
        self.loaded.project.name.clone()
    }

    /// One-sentence summary from `project.toml`.
    #[napi(getter)]
    pub fn summary(&self) -> String {
        self.loaded.project.summary.clone()
    }

    /// Pinned Git revision hex string.
    #[napi(getter)]
    pub fn revision(&self) -> String {
        self.loaded.project.pin.revision.to_string()
    }

    /// Target pointer width in bits (`16`, `32`, `64`), or `null` if unconstrained.
    #[napi(getter)]
    pub fn pointer_width(&self) -> Option<u32> {
        self.target.pointer_width.map(|w| u32::from(u8::from(w)))
    }

    /// Component identifiers in manifest order.
    #[napi(getter)]
    pub fn components(&self) -> Vec<String> {
        self.loaded
            .project
            .components()
            .map(|c| c.id.to_string())
            .collect()
    }

    /// Claim identifiers in manifest order.
    #[napi(getter)]
    pub fn claims(&self) -> Vec<String> {
        self.loaded
            .project
            .claims()
            .map(|c| c.id.to_string())
            .collect()
    }

    /// Evidence identifiers in manifest order.
    #[napi(getter)]
    pub fn evidence(&self) -> Vec<String> {
        self.loaded
            .project
            .evidence()
            .map(|e| e.id.to_string())
            .collect()
    }

    /// Model identifiers in manifest order.
    #[napi(getter)]
    pub fn models(&self) -> Vec<String> {
        self.loaded
            .project
            .models()
            .map(|m| m.id.to_string())
            .collect()
    }

    /// Assumption identifiers in manifest order.
    #[napi(getter)]
    pub fn assumptions(&self) -> Vec<String> {
        self.loaded
            .project
            .assumptions()
            .map(|a| a.id.to_string())
            .collect()
    }

    /// Freshness and recorded outcome for one evidence item.
    #[napi]
    pub fn evidence_status(&self, evidence_id: String) -> Result<EvidenceStatus> {
        let id = EvidenceId::new(&evidence_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        if self.loaded.project.evidence_item(&id).is_none() {
            return Err(Error::new(
                Status::InvalidArg,
                format!("unknown evidence {id}"),
            ));
        }
        let evaluator = self.evaluator();
        let state = evaluator.evidence(&id);
        let (freshness, drifts) = match &state.freshness {
            Freshness::Current => ("current".to_owned(), Vec::new()),
            Freshness::Missing => ("missing".to_owned(), Vec::new()),
            Freshness::Stale(items) => {
                ("stale".to_owned(), items.iter().map(format_drift).collect())
            }
        };
        Ok(EvidenceStatus {
            id: id.to_string(),
            freshness,
            outcome: state.outcome.as_ref().map(|o| o.verdict().to_owned()),
            applies: state.applies,
            holds: state.holds(),
            pending: state.pending(),
            drifts,
        })
    }

    /// Overall standing, supports, and premises for one claim.
    #[napi]
    pub fn claim_status(&self, claim_id: String) -> Result<ClaimEvaluation> {
        let id = ClaimId::new(&claim_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        if self.loaded.project.claim(&id).is_none() {
            return Err(Error::new(
                Status::InvalidArg,
                format!("unknown claim {id}"),
            ));
        }
        let evaluator = self.evaluator();
        let eval = evaluator.claim(&id);
        let supports = eval
            .supports
            .iter()
            .map(|support| match support {
                SupportEval::Checked { evidence, status } => SupportEvaluation {
                    kind: "checked".to_owned(),
                    status: status.as_str().to_owned(),
                    evidence: Some(evidence.to_string()),
                    claim: None,
                    correspondence: None,
                    theorem: None,
                    axioms: None,
                },
                SupportEval::ViaModel {
                    claim,
                    correspondence,
                    evidence,
                    status,
                } => SupportEvaluation {
                    kind: "via-model".to_owned(),
                    status: status.as_str().to_owned(),
                    evidence: evidence.as_ref().map(ToString::to_string),
                    claim: Some(claim.to_string()),
                    correspondence: Some(correspondence.to_string()),
                    theorem: None,
                    axioms: None,
                },
                SupportEval::Theorem {
                    evidence,
                    theorem,
                    axioms,
                    status,
                } => SupportEvaluation {
                    kind: "theorem".to_owned(),
                    status: status.as_str().to_owned(),
                    evidence: Some(evidence.to_string()),
                    claim: None,
                    correspondence: None,
                    theorem: Some(theorem.to_string()),
                    axioms: axioms.clone(),
                },
            })
            .collect();
        let premises = eval
            .premises
            .iter()
            .map(|(pid, status)| PremiseStatus {
                claim: pid.to_string(),
                status: status.as_str().to_owned(),
            })
            .collect();
        Ok(ClaimEvaluation {
            id: id.to_string(),
            status: eval.status.as_str().to_owned(),
            supports,
            premises,
        })
    }

    /// Claims that `component_id` relies on (transitively through `uses`).
    #[napi]
    pub fn relied_on(&self, component_id: String) -> Result<Vec<String>> {
        let id = ComponentId::new(&component_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        if self.loaded.project.component(&id).is_none() {
            return Err(Error::new(
                Status::InvalidArg,
                format!("unknown component {id}"),
            ));
        }
        let evaluator = self.evaluator();
        Ok(evaluator
            .relied_on(&id)
            .into_iter()
            .map(|c| c.to_string())
            .collect())
    }

    /// Compute staleness, reruns, and affected claims for moving to `next_pin_json`.
    #[napi]
    pub fn impact(&self, next_pin_json: String) -> Result<ImpactReport> {
        if next_pin_json.len() > MAX_PIN_BYTES {
            return Err(Error::new(
                Status::InvalidArg,
                format!("pin JSON exceeds {MAX_PIN_BYTES} UTF-8 bytes"),
            ));
        }
        let next = Pin::from_json(&next_pin_json)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let evaluator = self.evaluator();
        let impact = evaluator.impact(&next);
        Ok(ImpactReport {
            changed: impact
                .changed
                .into_iter()
                .map(|(p, before, after)| ChangedFile {
                    path: p.to_string(),
                    before: before.map(|s| s.to_string()),
                    after: after.map(|s| s.to_string()),
                })
                .collect(),
            rerun: impact.rerun.into_iter().map(|e| e.to_string()).collect(),
            pending: impact.pending.into_iter().map(|e| e.to_string()).collect(),
            claims: impact
                .claims
                .into_iter()
                .map(|(c, before, after)| ClaimImpact {
                    claim: c.to_string(),
                    before: before.as_str().to_owned(),
                    after: after.as_str().to_owned(),
                })
                .collect(),
            components: impact
                .components
                .into_iter()
                .map(|c| c.to_string())
                .collect(),
            software_only: impact
                .software_only
                .into_iter()
                .map(|p| p.to_string())
                .collect(),
            untracked: impact
                .untracked
                .into_iter()
                .map(|p| p.to_string())
                .collect(),
        })
    }

    /// Dependency cone of checks, modules, and Lean declarations for `claim_id`.
    #[napi]
    pub fn cone(&self, claim_id: String) -> Result<ClaimCone> {
        let id = ClaimId::new(&claim_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        if self.loaded.project.claim(&id).is_none() {
            return Err(Error::new(
                Status::InvalidArg,
                format!("unknown claim {id}"),
            ));
        }
        let evaluator = self.evaluator();
        let less = Less::new(&evaluator);
        let cone = less.cone(&id);
        let settled = cone.settled();
        Ok(ClaimCone {
            claim: id.to_string(),
            claims: cone.claims.into_iter().map(|c| c.to_string()).collect(),
            evidence: cone.evidence.into_iter().map(|e| e.to_string()).collect(),
            declarations: cone.declarations.into_iter().collect(),
            modules: cone.modules.into_iter().map(|m| m.to_string()).collect(),
            reaches: cone.reaches.into_iter().collect(),
            ungraphed: cone.ungraphed.into_iter().map(|e| e.to_string()).collect(),
            stale: cone.stale.into_iter().map(|e| e.to_string()).collect(),
            settled,
        })
    }

    /// Declarations in checked Lean modules that no claim's cone reaches.
    #[napi]
    pub fn unreached(&self) -> UnreachedReport {
        let evaluator = self.evaluator();
        let less = Less::new(&evaluator);
        match less.unreached() {
            Ok(items) => UnreachedReport {
                is_withheld: false,
                modules: items
                    .into_iter()
                    .map(|u| UnreachedModule {
                        module: u.module.to_string(),
                        generated: u.generated,
                        declarations: u.declarations,
                        mentioned: u.mentioned,
                        auxiliary: u.auxiliary,
                    })
                    .collect(),
                stale: Vec::new(),
                ungraphed: Vec::new(),
            },
            Err(Withheld { stale, ungraphed }) => UnreachedReport {
                is_withheld: true,
                modules: Vec::new(),
                stale: stale.into_iter().map(|e| e.to_string()).collect(),
                ungraphed: ungraphed.into_iter().map(|e| e.to_string()).collect(),
            },
        }
    }

    /// Open `sorry` declarations ranked by the claims they hold back.
    #[napi]
    pub fn blockers(&self) -> Vec<SorryBlocker> {
        let evaluator = self.evaluator();
        let less = Less::new(&evaluator);
        less.blockers()
            .into_iter()
            .map(|b| SorryBlocker {
                declaration: b.declaration,
                evidence: b.evidence.to_string(),
                current: b.current,
                claims: b.claims.into_iter().map(|c| c.to_string()).collect(),
                certain: b.certain,
            })
            .collect()
    }

    /// Lean evidence whose recorded graph is missing or stale.
    #[napi]
    pub fn unsettled_lean(&self) -> Vec<String> {
        let evaluator = self.evaluator();
        evaluator
            .unsettled_lean()
            .into_iter()
            .map(|e| e.to_string())
            .collect()
    }

    /// Format a shell-escaped `wills check` command for this project and optional evidence IDs.
    #[napi]
    pub fn check_command(
        &self,
        evidence: Option<Vec<String>>,
        options: Option<CheckCommandOptions>,
    ) -> Result<String> {
        let items = evidence.unwrap_or_default();
        let mut ids = Vec::with_capacity(items.len());
        for item in items {
            ids.push(
                EvidenceId::new(&item)
                    .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?,
            );
        }
        let root = options.and_then(|o| o.root);
        Ok(check_command(
            &self.loaded.project.id,
            root.as_deref(),
            &ids,
        ))
    }
}
