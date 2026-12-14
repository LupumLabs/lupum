//! CPython bindings for the Wills verification orchestrator.

use std::{
    path::PathBuf,
    sync::atomic::{AtomicBool, Ordering},
};

use pyo3::{
    exceptions::{PyImportError, PyKeyError, PyOSError, PyTypeError, PyValueError},
    ffi,
    prelude::*,
    sync::PyOnceLock,
    types::{PyBool, PyString, PyStringMethods},
};
use wills::{
    ClaimId, ComponentId, Drift, Evaluator, EvidenceId, Freshness, LoadError, Loaded, Pin,
    PointerWidth, ProjectId, SupportEval, Target, Workspace as RustWorkspace,
    less::{Less, Withheld},
    workspace::{MAX_FILE, check_command},
};

const MAX_PIN_BYTES: usize = MAX_FILE as usize;

fn load_error_to_py(error: LoadError) -> PyErr {
    match error {
        LoadError::Io { .. } => PyOSError::new_err(error.to_string()),
        LoadError::Refused { .. } => PyValueError::new_err(error.to_string()),
    }
}

fn parse_pointer_width(value: Option<&Bound<'_, PyAny>>) -> PyResult<Option<PointerWidth>> {
    let Some(obj) = value else {
        return Ok(None);
    };
    if obj.is_none() {
        return Ok(None);
    }
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "pointer_width must be 16, 32, 64, or None",
        ));
    }
    let bits: u8 = obj
        .extract()
        .map_err(|_| PyValueError::new_err("pointer_width must be 16, 32, 64, or None"))?;
    PointerWidth::try_from(bits)
        .map(Some)
        .map_err(|err| PyValueError::new_err(err.to_string()))
}

fn format_drift(drift: &Drift) -> String {
    match drift {
        Drift::Definition => "definition".to_owned(),
        Drift::Input { artifact, .. } => format!("input:{artifact}"),
        Drift::Output { artifact, .. } => format!("output:{artifact}"),
        Drift::Upstream { evidence, artifact } => format!("upstream:{evidence}:{artifact}"),
    }
}

/// A Merci/Wills workspace directory on disk.
#[pyclass(frozen, module = "wills")]
struct Workspace {
    inner: RustWorkspace,
}

#[pymethods]
impl Workspace {
    /// Open and validate a workspace root directory.
    #[staticmethod]
    fn open(root: PathBuf) -> PyResult<Self> {
        let inner = RustWorkspace::open(&root).map_err(load_error_to_py)?;
        Ok(Self { inner })
    }

    /// Canonicalized workspace root path as a string.
    #[getter]
    fn root(&self) -> String {
        self.inner.root().display().to_string()
    }

    /// Sorted project identifiers present in this workspace.
    fn projects(&self) -> PyResult<Vec<String>> {
        let ids = self.inner.projects().map_err(load_error_to_py)?;
        Ok(ids.into_iter().map(|id| id.to_string()).collect())
    }

    /// Canonical JSON representation of `project`'s current pin.
    fn pin_json(&self, project: &str) -> PyResult<String> {
        let id = ProjectId::new(project).map_err(|err| PyValueError::new_err(err.to_string()))?;
        let pin = self.inner.pin(&id).map_err(load_error_to_py)?;
        Ok(pin.to_json())
    }

    /// Load `project`, its committed records, and current files for evaluation.
    #[pyo3(signature = (project, *, pointer_width=None))]
    fn load(
        &self,
        project: &str,
        pointer_width: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<ProjectEvaluation> {
        let id = ProjectId::new(project).map_err(|err| PyValueError::new_err(err.to_string()))?;
        let target = Target {
            pointer_width: parse_pointer_width(pointer_width)?,
        };
        let loaded = self.inner.load(&id).map_err(load_error_to_py)?;
        Ok(ProjectEvaluation { loaded, target })
    }

    fn __repr__(&self) -> String {
        format!("Workspace({:?})", self.root())
    }
}

/// Frozen snapshot of a loaded project evaluated under one build target.
#[pyclass(frozen, module = "wills")]
struct ProjectEvaluation {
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

#[pymethods]
impl ProjectEvaluation {
    /// Project identifier.
    #[getter]
    fn project_id(&self) -> &str {
        self.loaded.project.id.as_str()
    }

    /// Display name from `project.toml`.
    #[getter]
    fn name(&self) -> &str {
        &self.loaded.project.name
    }

    /// One-sentence summary from `project.toml`.
    #[getter]
    fn summary(&self) -> &str {
        &self.loaded.project.summary
    }

    /// Pinned Git revision hex string.
    #[getter]
    fn revision(&self) -> String {
        self.loaded.project.pin.revision.to_string()
    }

    /// Target pointer width in bits (`16`, `32`, `64`), or `None` if unconstrained.
    #[getter]
    fn pointer_width(&self) -> Option<u8> {
        self.target.pointer_width.map(u8::from)
    }

    /// Component identifiers in manifest order.
    #[getter]
    fn components(&self) -> Vec<String> {
        self.loaded
            .project
            .components()
            .map(|c| c.id.to_string())
            .collect()
    }

    /// Claim identifiers in manifest order.
    #[getter]
    fn claims(&self) -> Vec<String> {
        self.loaded
            .project
            .claims()
            .map(|c| c.id.to_string())
            .collect()
    }

    /// Evidence identifiers in manifest order.
    #[getter]
    fn evidence(&self) -> Vec<String> {
        self.loaded
            .project
            .evidence()
            .map(|e| e.id.to_string())
            .collect()
    }

    /// Model identifiers in manifest order.
    #[getter]
    fn models(&self) -> Vec<String> {
        self.loaded
            .project
            .models()
            .map(|m| m.id.to_string())
            .collect()
    }

    /// Assumption identifiers in manifest order.
    #[getter]
    fn assumptions(&self) -> Vec<String> {
        self.loaded
            .project
            .assumptions()
            .map(|a| a.id.to_string())
            .collect()
    }

    /// Freshness and recorded outcome for one evidence item.
    fn evidence_status(&self, evidence_id: &str) -> PyResult<EvidenceStatus> {
        let id =
            EvidenceId::new(evidence_id).map_err(|err| PyValueError::new_err(err.to_string()))?;
        if self.loaded.project.evidence_item(&id).is_none() {
            return Err(PyKeyError::new_err(format!("unknown evidence {id}")));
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
    fn claim_status(&self, claim_id: &str) -> PyResult<ClaimEvaluation> {
        let id = ClaimId::new(claim_id).map_err(|err| PyValueError::new_err(err.to_string()))?;
        if self.loaded.project.claim(&id).is_none() {
            return Err(PyKeyError::new_err(format!("unknown claim {id}")));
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
            .map(|(pid, status)| (pid.to_string(), status.as_str().to_owned()))
            .collect();
        Ok(ClaimEvaluation {
            id: id.to_string(),
            status: eval.status.as_str().to_owned(),
            supports,
            premises,
        })
    }

    /// Claims that `component_id` relies on (transitively through `uses`).
    fn relied_on(&self, component_id: &str) -> PyResult<Vec<String>> {
        let id =
            ComponentId::new(component_id).map_err(|err| PyValueError::new_err(err.to_string()))?;
        if self.loaded.project.component(&id).is_none() {
            return Err(PyKeyError::new_err(format!("unknown component {id}")));
        }
        let evaluator = self.evaluator();
        Ok(evaluator
            .relied_on(&id)
            .into_iter()
            .map(|c| c.to_string())
            .collect())
    }

    /// Compute staleness, reruns, and affected claims for moving to `next_pin_json`.
    fn impact(&self, next_pin_json: &Bound<'_, PyString>) -> PyResult<ImpactReport> {
        if next_pin_json.code_point_len()? > MAX_PIN_BYTES {
            return Err(PyValueError::new_err(format!(
                "pin JSON exceeds {MAX_PIN_BYTES} UTF-8 bytes"
            )));
        }
        let text = next_pin_json.to_str()?;
        if text.len() > MAX_PIN_BYTES {
            return Err(PyValueError::new_err(format!(
                "pin JSON exceeds {MAX_PIN_BYTES} UTF-8 bytes"
            )));
        }
        let next = Pin::from_json(text).map_err(|err| PyValueError::new_err(err.to_string()))?;
        let evaluator = self.evaluator();
        let impact = evaluator.impact(&next);
        Ok(ImpactReport {
            changed: impact
                .changed
                .into_iter()
                .map(|(p, before, after)| {
                    (
                        p.to_string(),
                        before.map(|s| s.to_string()),
                        after.map(|s| s.to_string()),
                    )
                })
                .collect(),
            rerun: impact.rerun.into_iter().map(|e| e.to_string()).collect(),
            pending: impact.pending.into_iter().map(|e| e.to_string()).collect(),
            claims: impact
                .claims
                .into_iter()
                .map(|(c, before, after)| {
                    (
                        c.to_string(),
                        before.as_str().to_owned(),
                        after.as_str().to_owned(),
                    )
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
    fn cone(&self, claim_id: &str) -> PyResult<ClaimCone> {
        let id = ClaimId::new(claim_id).map_err(|err| PyValueError::new_err(err.to_string()))?;
        if self.loaded.project.claim(&id).is_none() {
            return Err(PyKeyError::new_err(format!("unknown claim {id}")));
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
    fn unreached(&self) -> UnreachedReport {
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
    fn blockers(&self) -> Vec<SorryBlocker> {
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
    fn unsettled_lean(&self) -> Vec<String> {
        let evaluator = self.evaluator();
        evaluator
            .unsettled_lean()
            .into_iter()
            .map(|e| e.to_string())
            .collect()
    }

    /// Format a shell-escaped `wills check` command for this project and optional evidence IDs.
    #[pyo3(signature = (evidence=vec![], *, root=None))]
    fn check_command(&self, evidence: Vec<String>, root: Option<&str>) -> PyResult<String> {
        let mut ids = Vec::with_capacity(evidence.len());
        for item in evidence {
            ids.push(EvidenceId::new(&item).map_err(|err| PyValueError::new_err(err.to_string()))?);
        }
        Ok(check_command(&self.loaded.project.id, root, &ids))
    }

    fn __repr__(&self) -> String {
        format!(
            "ProjectEvaluation(project_id={:?}, revision={:?})",
            self.project_id(),
            self.revision()
        )
    }
}

/// Evaluation state of one evidence item.
#[pyclass(frozen, module = "wills")]
#[derive(Clone)]
struct EvidenceStatus {
    id: String,
    freshness: String,
    outcome: Option<String>,
    applies: bool,
    holds: bool,
    pending: bool,
    drifts: Vec<String>,
}

#[pymethods]
impl EvidenceStatus {
    /// Evidence identifier.
    #[getter]
    fn id(&self) -> &str {
        &self.id
    }
    /// `"current"`, `"stale"`, or `"missing"`.
    #[getter]
    fn freshness(&self) -> &str {
        &self.freshness
    }
    /// Recorded outcome verdict (`"pass"`, `"open"`, `"fail"`, `"refused"`), or `None`.
    #[getter]
    fn outcome(&self) -> Option<&str> {
        self.outcome.as_deref()
    }
    /// Whether this evidence applies to the evaluated target.
    #[getter]
    fn applies(&self) -> bool {
        self.applies
    }
    /// Whether the evidence is current, applicable, and passed.
    #[getter]
    fn holds(&self) -> bool {
        self.holds
    }
    /// Whether the evidence must rerun before speaking for current inputs.
    #[getter]
    fn pending(&self) -> bool {
        self.pending
    }
    /// Recorded drift entries when stale.
    #[getter]
    fn drifts(&self) -> Vec<String> {
        self.drifts.clone()
    }
}

/// Evaluation of one support entry on a claim.
#[pyclass(frozen, module = "wills")]
#[derive(Clone)]
struct SupportEvaluation {
    kind: String,
    status: String,
    evidence: Option<String>,
    claim: Option<String>,
    correspondence: Option<String>,
    theorem: Option<String>,
    axioms: Option<Vec<String>>,
}

#[pymethods]
impl SupportEvaluation {
    /// Support kind (`"checked"`, `"via-model"`, or `"theorem"`).
    #[getter]
    fn kind(&self) -> &str {
        &self.kind
    }
    /// Standing string (`"holds"`, `"pending"`, `"open"`, `"model only"`, `"fails"`, or `"not for this target"`).
    #[getter]
    fn status(&self) -> &str {
        &self.status
    }
    /// Associated evidence identifier, if any.
    #[getter]
    fn evidence(&self) -> Option<&str> {
        self.evidence.as_deref()
    }
    /// Associated model claim identifier for `"via-model"` supports.
    #[getter]
    fn claim(&self) -> Option<&str> {
        self.claim.as_deref()
    }
    /// Associated correspondence identifier for `"via-model"` supports.
    #[getter]
    fn correspondence(&self) -> Option<&str> {
        self.correspondence.as_deref()
    }
    /// Associated Lean theorem name for `"theorem"` supports.
    #[getter]
    fn theorem(&self) -> Option<&str> {
        self.theorem.as_deref()
    }
    /// Recorded axioms for `"theorem"` supports, if recorded.
    #[getter]
    fn axioms(&self) -> Option<Vec<String>> {
        self.axioms.clone()
    }
}

/// Standing, supports, and premises of one claim.
#[pyclass(frozen, module = "wills")]
struct ClaimEvaluation {
    id: String,
    status: String,
    supports: Vec<SupportEvaluation>,
    premises: Vec<(String, String)>,
}

#[pymethods]
impl ClaimEvaluation {
    /// Claim identifier.
    #[getter]
    fn id(&self) -> &str {
        &self.id
    }
    /// Overall standing (`"supported"`, `"suspended"`, `"open"`, `"model only"`, or `"unsupported"`).
    #[getter]
    fn status(&self) -> &str {
        &self.status
    }
    /// Evaluated supports in manifest order.
    #[getter]
    fn supports(&self) -> Vec<SupportEvaluation> {
        self.supports.clone()
    }
    /// `(claim_id, status)` pairs for each premise.
    #[getter]
    fn premises(&self) -> Vec<(String, String)> {
        self.premises.clone()
    }
}

/// Staleness and invalidation impact of moving to a new pin.
#[pyclass(frozen, module = "wills")]
struct ImpactReport {
    changed: Vec<(String, Option<String>, Option<String>)>,
    rerun: Vec<String>,
    pending: Vec<String>,
    claims: Vec<(String, String, String)>,
    components: Vec<String>,
    software_only: Vec<String>,
    untracked: Vec<String>,
}

#[pymethods]
impl ImpactReport {
    /// `(path, before_sha256, after_sha256)` for every changed file.
    #[getter]
    fn changed(&self) -> Vec<(String, Option<String>, Option<String>)> {
        self.changed.clone()
    }
    /// Evidence that must rerun immediately.
    #[getter]
    fn rerun(&self) -> Vec<String> {
        self.rerun.clone()
    }
    /// Downstream evidence that reruns only if upstream regeneration changes its outputs.
    #[getter]
    fn pending(&self) -> Vec<String> {
        self.pending.clone()
    }
    /// `(claim_id, before_status, after_status)` for claims whose standing drops.
    #[getter]
    fn claims(&self) -> Vec<(String, String, String)> {
        self.claims.clone()
    }
    /// Components relying on a claim whose standing drops.
    #[getter]
    fn components(&self) -> Vec<String> {
        self.components.clone()
    }
    /// Changed files belonging to components that no check reads.
    #[getter]
    fn software_only(&self) -> Vec<String> {
        self.software_only.clone()
    }
    /// Changed files named by neither components nor checks.
    #[getter]
    fn untracked(&self) -> Vec<String> {
        self.untracked.clone()
    }
}

/// Dependency cone reached by one claim's proof argument.
#[pyclass(frozen, module = "wills")]
struct ClaimCone {
    claim: String,
    claims: Vec<String>,
    evidence: Vec<String>,
    declarations: Vec<String>,
    modules: Vec<String>,
    reaches: Vec<String>,
    ungraphed: Vec<String>,
    stale: Vec<String>,
    settled: bool,
}

#[pymethods]
impl ClaimCone {
    /// Root claim identifier.
    #[getter]
    fn claim(&self) -> &str {
        &self.claim
    }
    /// All claims in the cone.
    #[getter]
    fn claims(&self) -> Vec<String> {
        self.claims.clone()
    }
    /// All evidence items in the cone.
    #[getter]
    fn evidence(&self) -> Vec<String> {
        self.evidence.clone()
    }
    /// Lean declarations reached by the cone.
    #[getter]
    fn declarations(&self) -> Vec<String> {
        self.declarations.clone()
    }
    /// Checked Lean modules defining those declarations.
    #[getter]
    fn modules(&self) -> Vec<String> {
        self.modules.clone()
    }
    /// External Lean modules directly imported/used by those declarations.
    #[getter]
    fn reaches(&self) -> Vec<String> {
        self.reaches.clone()
    }
    /// Lean evidence missing a recorded graph.
    #[getter]
    fn ungraphed(&self) -> Vec<String> {
        self.ungraphed.clone()
    }
    /// Lean evidence whose recorded graph is stale.
    #[getter]
    fn stale(&self) -> Vec<String> {
        self.stale.clone()
    }
    /// Whether every needed graph was recorded and is current.
    #[getter]
    fn settled(&self) -> bool {
        self.settled
    }
}

/// Unreached declarations in one checked Lean module.
#[pyclass(frozen, module = "wills")]
#[derive(Clone)]
struct UnreachedModule {
    module: String,
    generated: bool,
    declarations: Vec<String>,
    mentioned: Vec<String>,
    auxiliary: Vec<String>,
}

#[pymethods]
impl UnreachedModule {
    /// Lean module name.
    #[getter]
    fn module(&self) -> &str {
        &self.module
    }
    /// Whether the module is generated by a translation step.
    #[getter]
    fn generated(&self) -> bool {
        self.generated
    }
    /// Written declarations absent from all recorded proof terms and source mentions.
    #[getter]
    fn declarations(&self) -> Vec<String> {
        self.declarations.clone()
    }
    /// Written declarations absent from proof terms but named in checked source.
    #[getter]
    fn mentioned(&self) -> Vec<String> {
        self.mentioned.clone()
    }
    /// Lean-derived auxiliary declarations.
    #[getter]
    fn auxiliary(&self) -> Vec<String> {
        self.auxiliary.clone()
    }
}

/// Result of unreached-declaration analysis (either settled modules or withheld evidence).
#[pyclass(frozen, module = "wills")]
struct UnreachedReport {
    is_withheld: bool,
    modules: Vec<UnreachedModule>,
    stale: Vec<String>,
    ungraphed: Vec<String>,
}

#[pymethods]
impl UnreachedReport {
    /// Whether pruning advice is withheld due to stale or missing graphs.
    #[getter]
    fn is_withheld(&self) -> bool {
        self.is_withheld
    }
    /// Per-module unreached declaration lists (empty when withheld).
    #[getter]
    fn modules(&self) -> Vec<UnreachedModule> {
        self.modules.clone()
    }
    /// Stale Lean evidence causing withholding.
    #[getter]
    fn stale(&self) -> Vec<String> {
        self.stale.clone()
    }
    /// Ungraphed Lean evidence causing withholding.
    #[getter]
    fn ungraphed(&self) -> Vec<String> {
        self.ungraphed.clone()
    }
}

/// An open `sorry` declaration and the claims it holds back.
#[pyclass(frozen, module = "wills")]
#[derive(Clone)]
struct SorryBlocker {
    declaration: String,
    evidence: String,
    current: bool,
    claims: Vec<String>,
    certain: bool,
}

#[pymethods]
impl SorryBlocker {
    /// Lean declaration name depending on `sorryAx`.
    #[getter]
    fn declaration(&self) -> &str {
        &self.declaration
    }
    /// Lean evidence item that reported it.
    #[getter]
    fn evidence(&self) -> &str {
        &self.evidence
    }
    /// Whether that evidence record is current.
    #[getter]
    fn current(&self) -> bool {
        self.current
    }
    /// Claims whose cones include this declaration.
    #[getter]
    fn claims(&self) -> Vec<String> {
        self.claims.clone()
    }
    /// Whether every claim cone was settled (so `claims` is exact).
    #[getter]
    fn certain(&self) -> bool {
        self.certain
    }
}

#[expect(
    unsafe_code,
    reason = "CPython's Stable ABI exposes interpreter ownership and finalization"
)]
fn require_main_interpreter(py: Python<'_>) -> PyResult<()> {
    static FINALIZED: AtomicBool = AtomicBool::new(false);
    static REGISTERED: PyOnceLock<()> = PyOnceLock::new();

    extern "C" fn mark_finalized() {
        FINALIZED.store(true, Ordering::Release);
    }

    // SAFETY: `py` witnesses an attached thread. CPython returns its live interpreter state.
    let id = unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) };
    if id == -1 {
        return Err(PyErr::fetch(py));
    }
    if id != 0 {
        return Err(PyImportError::new_err(
            "Wills requires the main CPython interpreter",
        ));
    }
    if FINALIZED.load(Ordering::Acquire) {
        return Err(PyImportError::new_err(
            "Wills cannot be imported after CPython finalization",
        ));
    }
    REGISTERED.get_or_try_init(py, || {
        // SAFETY: CPython retains loaded extension libraries through finalization.
        // The callback accesses only process-lifetime Rust state and calls no Python API.
        if unsafe { ffi::Py_AtExit(Some(mark_finalized)) } != 0 {
            return Err(PyImportError::new_err(
                "Wills could not register its CPython finalization guard",
            ));
        }
        Ok(())
    })?;
    Ok(())
}

/// Verification orchestrator bindings for Python.
#[pymodule(name = "_native")]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    require_main_interpreter(module.py())?;
    module.add_class::<Workspace>()?;
    module.add_class::<ProjectEvaluation>()?;
    module.add_class::<EvidenceStatus>()?;
    module.add_class::<SupportEvaluation>()?;
    module.add_class::<ClaimEvaluation>()?;
    module.add_class::<ImpactReport>()?;
    module.add_class::<ClaimCone>()?;
    module.add_class::<UnreachedModule>()?;
    module.add_class::<UnreachedReport>()?;
    module.add_class::<SorryBlocker>()
}
