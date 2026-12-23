//! `marcellus`: structured circuit, fluid-transport, and MHD design RLVR environments
//! integrated directly with `lupum` routing and `lupo`'s `ExactSum64` GRPO/RLOO optimizer.
//!
//! Design alignment with `LupumLabs/marcellus` (`max`, `navier`, `mhd`):
//! - Keeps `lupum` strictly `MIT OR Apache-2.0` (zero AGPL crate dependencies) while speaking
//!   the exact SI-unit physical models and conservation laws of `max::Circuit`,
//!   `navier::periodic::PeriodicTransport`, and `mhd::PeriodicMhd3`.
//! - Gives language models structured JSON schemas, physics prompt blueprints, executable
//!   deterministic verification, shaped dense RLVR rewards (`-10_000..=+10_000` bps),
//!   actionable repair diagnostics for multi-turn refinement, and ready-to-compile Rust
//!   `max::Circuit` code snippets for downstream offline certificate replay.
//! - Every solver is deterministic, zero-`unsafe`, strictly bounded against adversarial sizes,
//!   and checks finite IEEE-754 invariants before emitting receipts.

use std::collections::VecDeque;
use std::fmt::Write as _;

use hce::ExactSum64;
use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};

use crate::verifier::{RlvrVerifier, VerifierFuture};

/// Hard upper bound on interior cells in a submitted `max` circuit design.
pub const MAX_CIRCUIT_CELLS: usize = 64;
/// Hard upper bound on Dirichlet electrodes in a submitted `max` circuit design.
pub const MAX_CIRCUIT_ELECTRODES: usize = 32;
/// Hard upper bound on oriented conducting faces in a submitted `max` circuit design.
pub const MAX_CIRCUIT_FACES: usize = 256;
/// Hard upper bound on grid cells in a submitted `navier` 1D ring transport design.
pub const MAX_NAVIER_CELLS: usize = 256;
/// Hard upper bound on time steps simulated in a `navier` or `mhd` design evaluation.
pub const MAX_SIM_STEPS: usize = 512;

/// Orthogonal coordinate axis aligned with `max::Axis` / `navier::cartesian::Axis3`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Axis3 {
    /// Positive X unit normal `(1, 0, 0)`.
    X,
    /// Positive Y unit normal `(0, 1, 0)`.
    Y,
    /// Positive Z unit normal `(0, 0, 1)`.
    Z,
}

impl Axis3 {
    /// Returns the unit normal vector for this axis.
    pub const fn unit_normal(self) -> [f64; 3] {
        match self {
            Self::X => [1.0, 0.0, 0.0],
            Self::Y => [0.0, 1.0, 0.0],
            Self::Z => [0.0, 0.0, 1.0],
        }
    }

    /// Returns the `max::Axis` Rust variant name for code generation.
    const fn rust_variant(self) -> &'static str {
        match self {
            Self::X => "Axis::X",
            Self::Y => "Axis::Y",
            Self::Z => "Axis::Z",
        }
    }
}

/// Endpoint of a conducting face aligned with `max::Node`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", content = "index", rename_all = "snake_case")]
pub enum CircuitNode {
    /// Unknown-potential interior finite-volume cell (`0..cell_volumes.len()`).
    Cell(usize),
    /// Prescribed-potential Dirichlet electrode (`0..electrode_potentials.len()`).
    Electrode(usize),
}

impl CircuitNode {
    fn rust_expr(self) -> String {
        match self {
            Self::Cell(i) => format!("Node::Cell({i})"),
            Self::Electrode(i) => format!("Node::Electrode({i})"),
        }
    }
}

/// Oriented conducting face connecting `tail -> head` (`J = sigma (-grad(phi) + u x B)`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CircuitFaceSpec {
    /// Optional human-readable label (for example `"R_top"`, `"bridge_detector"`).
    #[serde(default)]
    pub label: Option<String>,
    /// Starting node (positive current flows from `tail` toward `head`).
    pub tail: CircuitNode,
    /// Ending node.
    pub head: CircuitNode,
    /// Orthogonal face normal axis.
    pub axis: Axis3,
    /// Center-to-center distance `d > 0` in meters.
    pub distance_m: f64,
    /// Cross-sectional face area `A > 0` in square meters.
    pub area_m2: f64,
    /// Scalar electrical conductivity `sigma > 0` in S/m.
    pub conductivity_s_per_m: f64,
    /// Optional fluid velocity `u` (m/s) at this face for motional EMF `u x B`.
    #[serde(default)]
    pub velocity_m_per_s: [f64; 3],
    /// Optional imposed magnetic induction `B` (Tesla) at this face.
    #[serde(default)]
    pub magnetic_induction_t: [f64; 3],
}

/// Complete structured `max::Circuit` design proposed by an AI model or engineer.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CircuitDesignSpec {
    /// Optional design name or rationale note.
    #[serde(default)]
    pub name: Option<String>,
    /// Positive interior cell volumes (m^3); length defines the number of unknown-potential cells.
    pub cell_volumes_m3: Vec<f64>,
    /// Prescribed potentials (Volts) on each Dirichlet boundary electrode.
    pub electrode_potentials_v: Vec<f64>,
    /// Optional ideal external current injections (Amperes, positive = inflow) at each cell.
    #[serde(default)]
    pub cell_port_currents_a: Vec<f64>,
    /// Oriented conducting faces forming the network.
    pub faces: Vec<CircuitFaceSpec>,
}

/// Exact analytical adjoint sensitivities of the circuit state with respect to one face's
/// conductance `G_f = sigma_f * A_f / d_f` and scalar conductivity `sigma_f`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct FaceSensitivity {
    /// Exact partial derivative `d(phi_c) / d(G_f)` for every interior cell `c` (V/S).
    pub d_cell_potentials_v_per_s: Vec<f64>,
    /// Exact partial derivative `d(I_f) / d(G_f)` of this face's own current (A/S).
    pub d_self_current_a_per_s: f64,
    /// Exact partial derivative `d(P_ohmic) / d(G_f)` of total network Ohmic heat (W/S).
    pub d_ohmic_heat_w_per_s: f64,
    /// Exact partial derivative `d(P_ohmic) / d(sigma_f)` with respect to scalar conductivity (W / (S/m)).
    pub d_ohmic_heat_w_per_conductivity: f64,
}

/// Solved physical quantities for one oriented face of a [`CircuitDesignSpec`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SolvedFace {
    /// Zero-based face index.
    pub index: usize,
    /// Optional label copied from the specification.
    pub label: Option<String>,
    /// Tail node.
    pub tail: CircuitNode,
    /// Head node.
    pub head: CircuitNode,
    /// Face conductance `G = sigma * A / d` (Siemens).
    pub conductance_s: f64,
    /// Effective resistance `R = 1 / G` (Ohms).
    pub resistance_ohm: f64,
    /// Motional EMF `d * (u x B) . n` (Volts).
    pub motional_emf_v: f64,
    /// Signed face current `I` (Amperes, positive from `tail` to `head`).
    pub current_a: f64,
    /// Face current density magnitude `|I| / A` (A/m^2).
    pub current_density_a_per_m2: f64,
    /// Ohmic heating dissipated in this face `I^2 / G` (Watts).
    pub ohmic_heat_w: f64,
    /// Exact analytical adjoint sensitivities with respect to this face's conductance.
    pub sensitivity: FaceSensitivity,
}

/// Solved steady-state electrical and thermal physics for a [`CircuitDesignSpec`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SolvedCircuitState {
    /// Solved interior cell potentials (Volts).
    pub cell_potentials_v: Vec<f64>,
    /// Net current leaving each electrode into the circuit (Amperes, positive = sourced).
    pub electrode_currents_a: Vec<f64>,
    /// Maximum absolute Kirchhoff Current Law residual across all interior cells (Amperes).
    pub max_kcl_residual_a: f64,
    /// Total Ohmic heat dissipated across all faces, accumulated via `hce::ExactSum64` (Watts).
    pub total_ohmic_heat_w: f64,
    /// Certified outward-rounded interval `(lo, hi)` enclosing exact Ohmic heat via `ExactSum64`.
    pub ohmic_heat_bounds_w: (f64, f64),
    /// Total electrical power delivered by electrodes + port currents (Watts).
    pub boundary_electrical_power_w: f64,
    /// Total mechanical work converted by motional EMF `sum(I_f * emf_f)` (Watts).
    pub motional_emf_power_w: f64,
    /// Tellegen power balance defect `|(P_boundary + P_motional) - P_ohmic|` via `ExactSum64` (Watts).
    pub power_balance_defect_w: f64,
    /// Maximum face current density `max_f(|I_f| / A_f)` (A/m^2).
    pub max_current_density_a_per_m2: f64,
    /// Per-face solved telemetry including exact adjoint sensitivities.
    pub faces: Vec<SolvedFace>,
    /// Generated compilable Rust snippet constructing this exact circuit with `marcellus::max`.
    pub max_rust_snippet: String,
}

/// Target node voltage requirement on a `max` circuit design challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct VoltageTarget {
    /// Target cell index.
    pub cell_index: usize,
    /// Desired steady potential (Volts).
    pub target_v: f64,
    /// Maximum acceptable absolute deviation (Volts).
    pub tolerance_v: f64,
}

/// Target electrode or face current requirement on a `max` circuit design challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct CurrentTarget {
    /// Target electrode index (when `Some`, checks `electrode_currents_a[idx]`).
    #[serde(default)]
    pub electrode_index: Option<usize>,
    /// Target face index (when `Some`, checks `faces[idx].current_a`).
    #[serde(default)]
    pub face_index: Option<usize>,
    /// Optional label matching a face (if `face_index` is `None`).
    #[serde(default)]
    pub face_label: Option<String>,
    /// Desired current (Amperes).
    pub target_a: f64,
    /// Maximum acceptable absolute deviation (Amperes).
    pub tolerance_a: f64,
    /// Whether to compare `|I|` against `target_a` instead of signed `I`.
    #[serde(default)]
    pub use_magnitude: bool,
}

/// Quantitative engineering targets for a `max` circuit design challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct CircuitTargetSpec {
    /// Required minimum number of interior cells.
    pub min_cells: usize,
    /// Required minimum number of Dirichlet electrodes.
    pub min_electrodes: usize,
    /// Required minimum number of faces.
    pub min_faces: usize,
    /// Optional fixed supply electrode voltages that the design must respect `(electrode_idx, V)`.
    #[serde(default)]
    pub required_electrode_potentials_v: Vec<(usize, f64)>,
    /// Target cell voltages.
    #[serde(default)]
    pub voltage_targets: Vec<VoltageTarget>,
    /// Target electrode or face currents.
    #[serde(default)]
    pub current_targets: Vec<CurrentTarget>,
    /// Optional minimum total Ohmic heat (Watts).
    #[serde(default)]
    pub min_ohmic_heat_w: Option<f64>,
    /// Optional maximum total Ohmic heat / thermal dissipation budget (Watts).
    #[serde(default)]
    pub max_ohmic_heat_w: Option<f64>,
    /// Optional minimum electrical power extracted into electrodes `-P_boundary` (Watts, for MHD generators).
    #[serde(default)]
    pub min_extracted_electrical_power_w: Option<f64>,
    /// Optional maximum face current density (A/m^2).
    #[serde(default)]
    pub max_current_density_a_per_m2: Option<f64>,
    /// Maximum acceptable KCL continuity residual (Amperes).
    pub max_kcl_residual_a: f64,
    /// Maximum acceptable Tellegen power balance defect (Watts).
    pub max_power_balance_defect_w: f64,
}

/// Structured 1D conservative finite-volume ring transport design aligned with `navier::periodic`.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NavierTransportDesignSpec {
    /// Number of uniform cells on the periodic ring (`4..=256`).
    pub cells: usize,
    /// Cell width `dx > 0` (meters).
    pub dx_m: f64,
    /// Time step `dt > 0` (seconds).
    pub dt_s: f64,
    /// Uniform advection velocity `u` (m/s).
    pub velocity_m_per_s: f64,
    /// Non-negative scalar diffusivity `D >= 0` (m^2/s).
    #[serde(default)]
    pub diffusivity_m2_per_s: f64,
    /// Number of discrete conservative steps to advance (`1..=512`).
    pub steps: usize,
    /// Initial positive mass pulse placed at cell 0 (kg).
    pub initial_pulse_mass_kg: f64,
}

/// Solved telemetry for a [`NavierTransportDesignSpec`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SolvedNavierState {
    /// Advective Courant number `|u| * dt / dx`.
    pub advective_cfl: f64,
    /// Diffusive Fourier number `D * dt / dx^2`.
    pub diffusive_fourier: f64,
    /// Combined explicit stability number `|u| dt/dx + 2 D dt/dx^2` (must be `<= 1.0`).
    pub stability_number: f64,
    /// Total simulated physical time `steps * dt` (seconds).
    pub total_time_s: f64,
    /// Exact advective travel distance `|u| * total_time_s` (meters).
    pub advected_distance_m: f64,
    /// Initial total discrete mass (kg).
    pub initial_mass_kg: f64,
    /// Final total discrete mass (kg).
    pub final_mass_kg: f64,
    /// Absolute mass conservation drift `|final - initial|` (kg).
    pub mass_drift_kg: f64,
    /// Minimum cell concentration observed across all steps (must remain `>= 0` for positivity).
    pub min_concentration: f64,
    /// Peak cell concentration after final step.
    pub final_peak_concentration: f64,
    /// Initial discrete total variation `sum |q_{i+1} - q_i|`.
    pub total_variation_before: f64,
    /// Final discrete total variation `sum |q_{i+1} - q_i|`.
    pub total_variation_after: f64,
    /// True iff the rollout respected total-variation-diminishing (TVD) monotonicity.
    pub tv_diminishing: bool,
}

/// Quantitative targets for a `navier` conservative transport challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct NavierTargetSpec {
    /// Target minimum advected travel distance (meters).
    pub min_advected_distance_m: f64,
    /// Target maximum advected travel distance (meters).
    pub max_advected_distance_m: f64,
    /// Maximum permissible explicit stability number (must be `<= 1.0`).
    pub max_stability_number: f64,
    /// Maximum permissible discrete mass conservation drift (kg).
    pub max_mass_drift_kg: f64,
}

/// Structured quasi-static Hartmann MHD damping design aligned with `mhd::PeriodicMhd3`.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MhdChannelDesignSpec {
    /// Fluid mass density `rho > 0` (kg/m^3).
    pub density_kg_per_m3: f64,
    /// Dynamic viscosity `mu > 0` (Pa*s).
    pub viscosity_pa_s: f64,
    /// Electrical conductivity `sigma > 0` (S/m).
    pub conductivity_s_per_m: f64,
    /// Imposed transverse magnetic induction `B_y` (Tesla).
    pub magnetic_field_t: f64,
    /// Characteristic channel wavenumber `k > 0` (1/m) governing viscous shear rate `mu * k^2`.
    pub wavenumber_per_m: f64,
    /// Domain volume `V > 0` (m^3).
    pub domain_volume_m3: f64,
    /// Initial uniform velocity `u_0 > 0` (m/s).
    pub initial_velocity_m_per_s: f64,
    /// Implicit backward-Euler time step `dt > 0` (seconds).
    pub dt_s: f64,
    /// Number of coupled backward-Euler steps (`1..=512`).
    pub steps: usize,
}

/// Solved coupled energy-ledger telemetry for an [`MhdChannelDesignSpec`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SolvedMhdState {
    /// Dimensionless Hartmann number `Ha = B * L * sqrt(sigma / mu)` with `L = 1 / k`.
    pub hartmann_number: f64,
    /// Dimensionless Stuart (magnetic interaction) number `N = sigma * B^2 * L / (rho * u_0)`.
    pub stuart_number: f64,
    /// Exact ratio `Q_ohmic / Q_viscous` (analytically equals `Ha^2` for uniform-field shear).
    pub ohmic_to_viscous_ratio: f64,
    /// Initial kinetic energy `0.5 * rho * V * u_0^2` (Joules).
    pub kinetic_before_j: f64,
    /// Final kinetic energy `0.5 * rho * V * u_N^2` (Joules).
    pub kinetic_after_j: f64,
    /// Fractional kinetic energy reduction `(E_0 - E_N) / E_0` in `[0, 1]`.
    pub kinetic_reduction_fraction: f64,
    /// Cumulative viscous dissipation `sum(dt * mu * k^2 * V * u_n^2)` (Joules).
    pub viscous_dissipation_j: f64,
    /// Cumulative Ohmic dissipation `sum(dt * sigma * B^2 * V * u_n^2)` (Joules).
    pub ohmic_heat_j: f64,
    /// Cumulative numerical backward-Euler implicit damping work `0.5 * rho * V * sum((u_n - u_{n-1})^2)` (Joules).
    pub implicit_step_work_j: f64,
    /// Exact discrete energy ledger defect `|(E_0 - E_N) - (Q_visc + Q_ohmic + W_impl)|` (Joules).
    pub energy_ledger_defect_j: f64,
    /// Final velocity (m/s).
    pub final_velocity_m_per_s: f64,
}

/// Quantitative targets for an `mhd` Hartmann damping challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct MhdTargetSpec {
    /// Minimum desired kinetic energy reduction fraction (for example `0.25`).
    pub min_kinetic_reduction_fraction: f64,
    /// Maximum desired kinetic energy reduction fraction (for example `0.85`).
    pub max_kinetic_reduction_fraction: f64,
    /// Minimum Hartmann number proving magnetic damping dominates viscous shear.
    pub min_hartmann_number: f64,
    /// Maximum permissible energy balance ledger defect (Joules).
    pub max_energy_defect_j: f64,
}

/// Polymorphic design payload submitted to `POST /v1/marcellus/design/evaluate` or emitted by an LLM.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "domain", rename_all = "snake_case")]
pub enum MarcellusDesignSubmission {
    /// `max::Circuit` orthogonal finite-volume electrical network design.
    MaxCircuit(CircuitDesignSpec),
    /// `navier::periodic` conservative finite-volume transport design.
    NavierTransport(NavierTransportDesignSpec),
    /// `mhd::PeriodicMhd3` coupled quasi-static Hartmann channel design.
    MhdChannel(MhdChannelDesignSpec),
}

/// Polymorphic target specification for a benchmark challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "domain", rename_all = "snake_case")]
pub enum ChallengeTargets {
    /// Circuit physics and thermal constraints (`max`).
    MaxCircuit(CircuitTargetSpec),
    /// Conservative transport constraints (`navier`).
    NavierTransport(NavierTargetSpec),
    /// Coupled MHD energy-ledger constraints (`mhd`).
    MhdChannel(MhdTargetSpec),
}

/// Solved physical state matching a [`MarcellusDesignSubmission`].
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "domain", rename_all = "snake_case")]
pub enum SolvedPhysicsState {
    /// Solved `max` electrical network state.
    MaxCircuit(SolvedCircuitState),
    /// Solved `navier` transport state.
    NavierTransport(SolvedNavierState),
    /// Solved `mhd` energy-ledger state.
    MhdChannel(SolvedMhdState),
}

/// One structured physical check evaluated during RLVR design verification.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PhysicsCheck {
    /// Machine-readable check identifier.
    pub check_id: String,
    /// Whether this check satisfied its physical or engineering bound.
    pub passed: bool,
    /// Human-readable measurement and bound detail.
    pub detail: String,
}

/// Complete RLVR verification output for one Marcellus design submission.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MarcellusDesignEvaluation {
    /// Challenge identifier evaluated against.
    pub challenge_id: String,
    /// Solver domain (`max`, `navier`, or `mhd`).
    pub solver: String,
    /// True iff all physics conservation laws and engineering targets passed.
    pub passed: bool,
    /// Shaped dense RLVR reward in `-10_000..=+10_000` basis points for `lupo` GRPO/RLOO.
    pub score_bps: i32,
    /// Individual physical conservation and target checks.
    pub checks: Vec<PhysicsCheck>,
    /// Concrete, actionable engineering hints for multi-turn iterative model refinement.
    pub repair_hints: Vec<String>,
    /// Solved physical telemetry (absent only if topology/input validation failed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub solved: Option<SolvedPhysicsState>,
}

/// Built-in structured RLVR physics/circuit design challenge with prompt blueprint & reference solution.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MarcellusChallenge {
    /// Stable challenge identifier (for example `"max-voltage-divider"`).
    pub challenge_id: String,
    /// Display title.
    pub title: String,
    /// Target Marcellus solver crate (`max`, `navier`, or `mhd`).
    pub solver: String,
    /// Concise problem description.
    pub description: String,
    /// Structured system + user prompt blueprint ready to send to any LLM.
    pub model_prompt_blueprint: String,
    /// Quantitative verification targets.
    pub targets: ChallengeTargets,
    /// Verified reference solution passing all conservation laws and targets.
    pub reference_design: MarcellusDesignSubmission,
    /// Suboptimal baseline design used to demonstrate dense RLVR reward shaping and repair hints.
    pub baseline_design: MarcellusDesignSubmission,
}

/// Returns the built-in catalog of 6 Marcellus RLVR design challenges spanning `max`, `navier`, and `mhd`.
pub fn builtin_challenges() -> Vec<MarcellusChallenge> {
    vec![
        challenge_voltage_divider(),
        challenge_thermal_busbar(),
        challenge_wheatstone_bridge(),
        challenge_faraday_generator(),
        challenge_navier_ring(),
        challenge_mhd_hartmann(),
    ]
}

/// Looks up one built-in challenge by `challenge_id`.
pub fn find_challenge(challenge_id: &str) -> Option<MarcellusChallenge> {
    builtin_challenges()
        .into_iter()
        .find(|c| c.challenge_id == challenge_id)
}

fn challenge_voltage_divider() -> MarcellusChallenge {
    let reference = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("12V-to-4V-precision-divider".into()),
        cell_volumes_m3: vec![1e-3],
        electrode_potentials_v: vec![12.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("R_upper".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.1, // R = 10 Ohm
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R_lower".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2, // R = 5 Ohm -> V_cell = 12 * 5 / 15 = 4.0 V, P = 9.6 W
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    let baseline = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("coarse-equal-divider".into()),
        cell_volumes_m3: vec![1e-3],
        electrode_potentials_v: vec![12.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("R_upper".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.5, // R = 2 Ohm -> V_cell = 6.0 V, P = 36 W (misses both V and heat)
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R_lower".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.5,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    MarcellusChallenge {
        challenge_id: "max-voltage-divider".into(),
        title: "Precision 12V -> 4V Resistive Divider (max::Circuit)".into(),
        solver: "max".into(),
        description: "Design an orthogonal conducting network connecting a 12.0 V supply electrode (index 0) and 0.0 V ground electrode (index 1) through cell 0 so that V(cell 0) = 4.0 V +/- 0.05 V while total Ohmic heat stays <= 16.0 W.".into(),
        model_prompt_blueprint: "Design a Marcellus max::Circuit JSON object (`{\"domain\":\"max_circuit\", ...}`) with `electrode_potentials_v: [12.0, 0.0]` and at least 1 interior cell so that steady-state potential `cell_potentials_v[0]` is `4.0 V +/- 0.05 V`, total Ohmic dissipation is `<= 16.0 W`, KCL residual `<= 1e-9 A`, and Tellegen power balance defect `<= 1e-9 W`. Return valid JSON only.".into(),
        targets: ChallengeTargets::MaxCircuit(CircuitTargetSpec {
            min_cells: 1,
            min_electrodes: 2,
            min_faces: 2,
            required_electrode_potentials_v: vec![(0, 12.0), (1, 0.0)],
            voltage_targets: vec![VoltageTarget {
                cell_index: 0,
                target_v: 4.0,
                tolerance_v: 0.05,
            }],
            current_targets: Vec::new(),
            min_ohmic_heat_w: Some(0.1),
            max_ohmic_heat_w: Some(16.0),
            min_extracted_electrical_power_w: None,
            max_current_density_a_per_m2: None,
            max_kcl_residual_a: 1e-9,
            max_power_balance_defect_w: 1e-9,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_thermal_busbar() -> MarcellusChallenge {
    // 5V supply -> 0V ground, target 5.0 A (+/- 0.1 A), P <= 26 W, |J| <= 10 A/m^2 via parallel wide faces.
    let reference = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("dual-branch-low-density-busbar".into()),
        cell_volumes_m3: vec![2e-3],
        electrode_potentials_v: vec![5.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("feed_branch_a".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 0.5,
                area_m2: 0.5,
                conductivity_s_per_m: 1.0, // G = 1 S
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("feed_branch_b".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::Y,
                distance_m: 0.5,
                area_m2: 0.5,
                conductivity_s_per_m: 1.0, // G = 1 S (parallel = 2 S)
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("load_return".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 0.5,
                area_m2: 1.0,
                conductivity_s_per_m: 1.0, // G = 2 S -> R_eq = 1 Ohm -> I = 5 A, P = 25 W, max J = 5 A/m^2
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    let baseline = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("narrow-hot-busbar".into()),
        cell_volumes_m3: vec![2e-3],
        electrode_potentials_v: vec![5.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("feed_narrow".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 0.5,
                area_m2: 0.1,
                conductivity_s_per_m: 10.0, // G = 2 S, J = 50 A/m^2 (exceeds 10 A/m^2!)
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("load_return".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 0.5,
                area_m2: 0.1,
                conductivity_s_per_m: 10.0,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    MarcellusChallenge {
        challenge_id: "max-thermal-busbar".into(),
        title: "Current-Limited Low-Density Busbar (max::Circuit)".into(),
        solver: "max".into(),
        description: "Design a multi-face conducting busbar from 5.0 V to 0.0 V delivering 5.0 A +/- 0.1 A while holding total Ohmic heat <= 26.0 W and keeping face current density |J| <= 10.0 A/m^2.".into(),
        model_prompt_blueprint: "Design a Marcellus max::Circuit JSON object (`{\"domain\":\"max_circuit\", ...}`) with `electrode_potentials_v: [5.0, 0.0]` delivering `5.0 A +/- 0.1 A` from electrode 0, total Ohmic heat `<= 26.0 W`, and maximum face current density `<= 10.0 A/m^2`. Use parallel branches or wider cross-sectional areas to keep current density safe.".into(),
        targets: ChallengeTargets::MaxCircuit(CircuitTargetSpec {
            min_cells: 1,
            min_electrodes: 2,
            min_faces: 2,
            required_electrode_potentials_v: vec![(0, 5.0), (1, 0.0)],
            voltage_targets: Vec::new(),
            current_targets: vec![CurrentTarget {
                electrode_index: Some(0),
                face_index: None,
                face_label: None,
                target_a: 5.0,
                tolerance_a: 0.1,
                use_magnitude: false,
            }],
            min_ohmic_heat_w: Some(1.0),
            max_ohmic_heat_w: Some(26.0),
            min_extracted_electrical_power_w: None,
            max_current_density_a_per_m2: Some(10.0),
            max_kcl_residual_a: 1e-9,
            max_power_balance_defect_w: 1e-9,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_wheatstone_bridge() -> MarcellusChallenge {
    let reference = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("balanced-wheatstone-bridge".into()),
        cell_volumes_m3: vec![1e-3, 1e-3],
        electrode_potentials_v: vec![10.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("R1".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2, // 5 Ohm
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R2".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2, // 5 Ohm -> V0 = 5 V
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R3".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(1),
                axis: Axis3::Y,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.4, // 2.5 Ohm
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R4".into()),
                tail: CircuitNode::Cell(1),
                head: CircuitNode::Electrode(1),
                axis: Axis3::Y,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.4, // 2.5 Ohm -> V1 = 5 V
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("bridge_detector".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Cell(1),
                axis: Axis3::Z,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 1.0, // I_bridge = 0.0 A! Total supply current = 3.0 A
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    let baseline = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("unbalanced-wheatstone-bridge".into()),
        cell_volumes_m3: vec![1e-3, 1e-3],
        electrode_potentials_v: vec![10.0, 0.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("R1".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R2".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R3".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(1),
                axis: Axis3::Y,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.8, // Unbalanced! Drives cross-bridge current
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("R4".into()),
                tail: CircuitNode::Cell(1),
                head: CircuitNode::Electrode(1),
                axis: Axis3::Y,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 0.2,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
            CircuitFaceSpec {
                label: Some("bridge_detector".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Cell(1),
                axis: Axis3::Z,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 1.0,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            },
        ],
    });
    MarcellusChallenge {
        challenge_id: "max-wheatstone-bridge".into(),
        title: "Balanced 2-Cell Wheatstone Bridge (max::Circuit)".into(),
        solver: "max".into(),
        description: "Design a 2-cell, 5-face Wheatstone bridge across 10.0 V and 0.0 V electrodes so the cross-bridge face (`bridge_detector`) carries |I| <= 1e-4 A while total Ohmic heat is between 10.0 W and 40.0 W.".into(),
        model_prompt_blueprint: "Design a balanced 2-cell Wheatstone bridge in Marcellus max::Circuit JSON (`{\"domain\":\"max_circuit\", ...}`) with `electrode_potentials_v: [10.0, 0.0]`, 2 cells, and 5 faces including a cross-bridge face labeled `bridge_detector` connecting Cell 0 to Cell 1 with `|I_bridge| <= 1e-4 A` and total Ohmic heat in `10.0..=40.0 W`.".into(),
        targets: ChallengeTargets::MaxCircuit(CircuitTargetSpec {
            min_cells: 2,
            min_electrodes: 2,
            min_faces: 5,
            required_electrode_potentials_v: vec![(0, 10.0), (1, 0.0)],
            voltage_targets: Vec::new(),
            current_targets: vec![CurrentTarget {
                electrode_index: None,
                face_index: None,
                face_label: Some("bridge_detector".into()),
                target_a: 0.0,
                tolerance_a: 1e-4,
                use_magnitude: true,
            }],
            min_ohmic_heat_w: Some(10.0),
            max_ohmic_heat_w: Some(40.0),
            min_extracted_electrical_power_w: None,
            max_current_density_a_per_m2: None,
            max_kcl_residual_a: 1e-9,
            max_power_balance_defect_w: 1e-9,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_faraday_generator() -> MarcellusChallenge {
    // u = (0, 2, 0), B = (0, 0, 1.5) -> u x B = (3.0, 0, 0) along +X!
    // Face 0: Electrode(0) [0V] -> Cell(0), d=1, A=1, sigma=2 -> G=2, emf=+3V
    // Face 1: Cell(0) -> Electrode(1) [3V], d=1, A=1, sigma=2 -> G=2, emf=+3V
    // Total open-circuit EMF = 6V across load voltage 3V -> I = (6 - 3) / 1.0 = 3.0 A flowing 0V -> 3V!
    // Extracted electrical power = 3V * 3A = 9.0 W (> 4.0 W), Ohmic heat = 9.0 W, Motional power = 18.0 W!
    let reference = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("faraday-mhd-power-channel".into()),
        cell_volumes_m3: vec![1.0],
        electrode_potentials_v: vec![0.0, 3.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("plasma_half_left".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 2.0,
                velocity_m_per_s: [0.0, 2.0, 0.0],
                magnetic_induction_t: [0.0, 0.0, 1.5],
            },
            CircuitFaceSpec {
                label: Some("plasma_half_right".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 2.0,
                velocity_m_per_s: [0.0, 2.0, 0.0],
                magnetic_induction_t: [0.0, 0.0, 1.5],
            },
        ],
    });
    let baseline = MarcellusDesignSubmission::MaxCircuit(CircuitDesignSpec {
        name: Some("zero-field-passive-channel".into()),
        cell_volumes_m3: vec![1.0],
        electrode_potentials_v: vec![0.0, 3.0],
        cell_port_currents_a: Vec::new(),
        faces: vec![
            CircuitFaceSpec {
                label: Some("plasma_half_left".into()),
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 2.0,
                velocity_m_per_s: [0.0, 2.0, 0.0],
                magnetic_induction_t: [0.0, 0.0, 0.0], // Missing B field -> consumes power instead of generating!
            },
            CircuitFaceSpec {
                label: Some("plasma_half_right".into()),
                tail: CircuitNode::Cell(0),
                head: CircuitNode::Electrode(1),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 2.0,
                velocity_m_per_s: [0.0, 2.0, 0.0],
                magnetic_induction_t: [0.0, 0.0, 0.0],
            },
        ],
    });
    MarcellusChallenge {
        challenge_id: "max-faraday-mhd-generator".into(),
        title: "Faraday Motional-EMF MHD Generator (max::Circuit)".into(),
        solver: "max".into(),
        description: "Use motional EMF J = sigma(-grad(phi) + u x B) across a conducting channel bounded by electrodes at 0.0 V and 3.0 V to extract >= 4.0 W of net electrical power into the external load while maintaining exact Tellegen power balance.".into(),
        model_prompt_blueprint: "Design a Faraday MHD generator in Marcellus max::Circuit JSON (`{\"domain\":\"max_circuit\", ...}`) with `electrode_potentials_v: [0.0, 3.0]` and non-zero `velocity_m_per_s` and `magnetic_induction_t` aligned so `(u x B) . n` drives current from 0 V to 3 V, extracting `>= 4.0 W` of net electrical power into the electrodes with exact KCL and Tellegen power balance.".into(),
        targets: ChallengeTargets::MaxCircuit(CircuitTargetSpec {
            min_cells: 1,
            min_electrodes: 2,
            min_faces: 2,
            required_electrode_potentials_v: vec![(0, 0.0), (1, 3.0)],
            voltage_targets: Vec::new(),
            current_targets: Vec::new(),
            min_ohmic_heat_w: Some(0.1),
            max_ohmic_heat_w: Some(25.0),
            min_extracted_electrical_power_w: Some(4.0),
            max_current_density_a_per_m2: None,
            max_kcl_residual_a: 1e-9,
            max_power_balance_defect_w: 1e-9,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_navier_ring() -> MarcellusChallenge {
    let reference = MarcellusDesignSubmission::NavierTransport(NavierTransportDesignSpec {
        cells: 32,
        dx_m: 0.25,
        dt_s: 0.05,
        velocity_m_per_s: 2.0,
        diffusivity_m2_per_s: 0.05,
        steps: 40, // distance = 2.0 * 2.0 = 4.0 m; CFL = 0.4, 2*Fo = 0.08 -> stability = 0.48 <= 0.9
        initial_pulse_mass_kg: 10.0,
    });
    let baseline = MarcellusDesignSubmission::NavierTransport(NavierTransportDesignSpec {
        cells: 32,
        dx_m: 0.25,
        dt_s: 0.2, // CFL = 1.6 > 1.0 -> violates explicit stability & positivity!
        velocity_m_per_s: 2.0,
        diffusivity_m2_per_s: 0.05,
        steps: 10,
        initial_pulse_mass_kg: 10.0,
    });
    MarcellusChallenge {
        challenge_id: "navier-conservative-ring".into(),
        title: "CFL-Stable Conservative Ring Transport (navier::periodic)".into(),
        solver: "navier".into(),
        description: "Configure a discrete finite-volume periodic ring advection-diffusion rollout that transports a 10 kg scalar pulse 3.0..=5.0 m while preserving positivity (stability number <= 0.95) and exact discrete mass conservation (drift <= 1e-11 kg).".into(),
        model_prompt_blueprint: "Design a Marcellus navier conservative transport JSON object (`{\"domain\":\"navier_transport\", \"cells\": ..., \"dx_m\": ..., \"dt_s\": ..., \"velocity_m_per_s\": ..., \"diffusivity_m2_per_s\": ..., \"steps\": ..., \"initial_pulse_mass_kg\": 10.0}`) achieving advected distance in `3.0..=5.0 m`, combined explicit stability number `<= 0.95`, and discrete mass drift `<= 1e-11 kg`.".into(),
        targets: ChallengeTargets::NavierTransport(NavierTargetSpec {
            min_advected_distance_m: 3.0,
            max_advected_distance_m: 5.0,
            max_stability_number: 0.95,
            max_mass_drift_kg: 1e-11,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_mhd_hartmann() -> MarcellusChallenge {
    // Ha = B * (1/k) * sqrt(sigma / mu) = 2.0 * 1.0 * sqrt(4.0 / 0.1) = 12.65 >= 5.0
    // Per step decay: u_n = u_{n-1} / (1 + dt * (mu*k^2 + sigma*B^2) / rho)
    // With rho=2.0, mu=0.1, k=1.0, sigma=4.0, B=2.0 -> drag = 16.1, dt=0.01, steps=10 -> factor = 1/(1+0.0805)^10 = 0.461 -> KE reduction = 78.7% (within 25%..85%!)
    let reference = MarcellusDesignSubmission::MhdChannel(MhdChannelDesignSpec {
        density_kg_per_m3: 2.0,
        viscosity_pa_s: 0.1,
        conductivity_s_per_m: 4.0,
        magnetic_field_t: 2.0,
        wavenumber_per_m: 1.0,
        domain_volume_m3: 1.0,
        initial_velocity_m_per_s: 1.0,
        dt_s: 0.01,
        steps: 10,
    });
    let baseline = MarcellusDesignSubmission::MhdChannel(MhdChannelDesignSpec {
        density_kg_per_m3: 2.0,
        viscosity_pa_s: 0.1,
        conductivity_s_per_m: 4.0,
        magnetic_field_t: 0.1, // Weak B field -> Ha = 0.63 (< 5.0) and negligible damping (< 25%)
        wavenumber_per_m: 1.0,
        domain_volume_m3: 1.0,
        initial_velocity_m_per_s: 1.0,
        dt_s: 0.01,
        steps: 10,
    });
    MarcellusChallenge {
        challenge_id: "mhd-hartmann-damper".into(),
        title: "Coupled Hartmann Magnetic Braking Ledger (mhd::PeriodicMhd3)".into(),
        solver: "mhd".into(),
        description: "Configure a quasi-static MHD channel achieving Hartmann number >= 5.0 and 25%..85% kinetic-energy braking across backward-Euler steps with exact discrete energy ledger closure (defect <= 1e-9 J).".into(),
        model_prompt_blueprint: "Design a Marcellus mhd Hartmann channel JSON object (`{\"domain\":\"mhd_channel\", \"density_kg_per_m3\": ..., \"viscosity_pa_s\": ..., \"conductivity_s_per_m\": ..., \"magnetic_field_t\": ..., \"wavenumber_per_m\": ..., \"domain_volume_m3\": 1.0, \"initial_velocity_m_per_s\": 1.0, \"dt_s\": ..., \"steps\": ...}`) achieving Hartmann number `>= 5.0`, kinetic energy reduction in `0.25..=0.85`, and energy ledger defect `<= 1e-9 J`.".into(),
        targets: ChallengeTargets::MhdChannel(MhdTargetSpec {
            min_kinetic_reduction_fraction: 0.25,
            max_kinetic_reduction_fraction: 0.85,
            min_hartmann_number: 5.0,
            max_energy_defect_j: 1e-9,
        }),
        reference_design: reference,
        baseline_design: baseline,
    }
}

/// Solves a [`CircuitDesignSpec`] directly using exact KCL nodal analysis (`J = sigma(-grad(phi) + u x B)`).
pub fn solve_circuit_design(spec: &CircuitDesignSpec) -> Result<SolvedCircuitState, String> {
    let n_cells = spec.cell_volumes_m3.len();
    let n_elec = spec.electrode_potentials_v.len();
    let n_faces = spec.faces.len();

    if n_cells == 0 || n_cells > MAX_CIRCUIT_CELLS {
        return Err(format!(
            "cell_volumes_m3 must contain 1..={MAX_CIRCUIT_CELLS} positive cell volumes (got {n_cells})"
        ));
    }
    if n_elec == 0 || n_elec > MAX_CIRCUIT_ELECTRODES {
        return Err(format!(
            "electrode_potentials_v must contain 1..={MAX_CIRCUIT_ELECTRODES} Dirichlet electrodes (got {n_elec})"
        ));
    }
    if n_faces == 0 || n_faces > MAX_CIRCUIT_FACES {
        return Err(format!(
            "faces must contain 1..={MAX_CIRCUIT_FACES} conducting faces (got {n_faces})"
        ));
    }
    for (idx, &v) in spec.cell_volumes_m3.iter().enumerate() {
        if !v.is_finite() || v <= 0.0 {
            return Err(format!("cell_volumes_m3[{idx}] must be finite and > 0"));
        }
    }
    for (idx, &p) in spec.electrode_potentials_v.iter().enumerate() {
        if !p.is_finite() {
            return Err(format!("electrode_potentials_v[{idx}] must be finite"));
        }
    }
    if !spec.cell_port_currents_a.is_empty() && spec.cell_port_currents_a.len() != n_cells {
        return Err(format!(
            "cell_port_currents_a length ({}) must be 0 or match cell count ({n_cells})",
            spec.cell_port_currents_a.len()
        ));
    }
    for (idx, &i_port) in spec.cell_port_currents_a.iter().enumerate() {
        if !i_port.is_finite() {
            return Err(format!("cell_port_currents_a[{idx}] must be finite"));
        }
    }

    // Validate faces and assemble KCL nodal conductance matrix A * phi = b.
    // Convention: I_f = G_f * (phi_tail - phi_head + emf_f) from tail -> head.
    // KCL at cell c: sum_{tail=c} I_f - sum_{head=c} I_f = I_port[c].
    let mut mat = vec![vec![0.0f64; n_cells]; n_cells];
    let mut rhs = vec![0.0f64; n_cells];
    for (c, &i_port) in spec.cell_port_currents_a.iter().enumerate() {
        rhs[c] += i_port;
    }

    let mut face_conductances = Vec::with_capacity(n_faces);
    let mut face_emfs = Vec::with_capacity(n_faces);

    for (idx, face) in spec.faces.iter().enumerate() {
        if !face.distance_m.is_finite() || face.distance_m <= 0.0 {
            return Err(format!("faces[{idx}].distance_m must be finite and > 0"));
        }
        if !face.area_m2.is_finite() || face.area_m2 <= 0.0 {
            return Err(format!("faces[{idx}].area_m2 must be finite and > 0"));
        }
        if !face.conductivity_s_per_m.is_finite() || face.conductivity_s_per_m <= 0.0 {
            return Err(format!(
                "faces[{idx}].conductivity_s_per_m must be finite and > 0"
            ));
        }
        if face.tail == face.head {
            return Err(format!("faces[{idx}] cannot connect a node to itself"));
        }
        validate_node(idx, "tail", face.tail, n_cells, n_elec)?;
        validate_node(idx, "head", face.head, n_cells, n_elec)?;
        if !face.velocity_m_per_s.iter().all(|v| v.is_finite())
            || !face.magnetic_induction_t.iter().all(|v| v.is_finite())
        {
            return Err(format!(
                "faces[{idx}] velocity_m_per_s and magnetic_induction_t must be finite"
            ));
        }

        let g = face.conductivity_s_per_m * face.area_m2 / face.distance_m;
        if !g.is_finite() || g <= 0.0 {
            return Err(format!(
                "faces[{idx}] conductance sigma*A/d overflowed or underflowed"
            ));
        }
        let uxb = cross3(face.velocity_m_per_s, face.magnetic_induction_t);
        let emf = face.distance_m * dot3(uxb, face.axis.unit_normal());
        if !emf.is_finite() {
            return Err(format!("faces[{idx}] motional EMF is non-finite"));
        }
        face_conductances.push(g);
        face_emfs.push(emf);

        // Stamp G * (phi_tail - phi_head + emf) into KCL rows.
        match (face.tail, face.head) {
            (CircuitNode::Cell(t), CircuitNode::Cell(h)) => {
                mat[t][t] += g;
                mat[t][h] -= g;
                rhs[t] -= g * emf;

                mat[h][h] += g;
                mat[h][t] -= g;
                rhs[h] += g * emf;
            }
            (CircuitNode::Cell(t), CircuitNode::Electrode(e)) => {
                let v_e = spec.electrode_potentials_v[e];
                mat[t][t] += g;
                rhs[t] += g * (v_e - emf);
            }
            (CircuitNode::Electrode(e), CircuitNode::Cell(h)) => {
                let v_e = spec.electrode_potentials_v[e];
                mat[h][h] += g;
                rhs[h] += g * (v_e + emf);
            }
            (CircuitNode::Electrode(_), CircuitNode::Electrode(_)) => {
                // Direct electrode-to-electrode face does not affect cell KCL, but contributes current/heat.
            }
        }
    }

    // Graph connectivity pre-check: BFS from all Dirichlet electrodes so floating cell islands
    // receive an exact diagnostic naming the disconnected cell indices.
    let mut adj_cells: Vec<Vec<usize>> = vec![Vec::new(); n_cells];
    let mut grounded = vec![false; n_cells];
    let mut queue = VecDeque::new();
    for face in &spec.faces {
        match (face.tail, face.head) {
            (CircuitNode::Cell(a), CircuitNode::Cell(b)) => {
                adj_cells[a].push(b);
                adj_cells[b].push(a);
            }
            (CircuitNode::Cell(c), CircuitNode::Electrode(_))
            | (CircuitNode::Electrode(_), CircuitNode::Cell(c)) => {
                if !grounded[c] {
                    grounded[c] = true;
                    queue.push_back(c);
                }
            }
            (CircuitNode::Electrode(_), CircuitNode::Electrode(_)) => {}
        }
    }
    while let Some(u) = queue.pop_front() {
        for &v in &adj_cells[u] {
            if !grounded[v] {
                grounded[v] = true;
                queue.push_back(v);
            }
        }
    }
    let floating: Vec<usize> = grounded
        .iter()
        .enumerate()
        .filter_map(|(idx, &ok)| (!ok).then_some(idx))
        .collect();
    if !floating.is_empty() {
        return Err(format!(
            "singular conductance matrix: disconnected floating cell island(s) {floating:?} have no conducting path to any Dirichlet electrode"
        ));
    }

    let cell_potentials_v = solve_linear_system_pivoted(mat.clone(), rhs)?;

    // Evaluate exact face currents, KCL residuals, electrode currents, and Tellegen power balance
    // using `hce::ExactSum64` (exact Kulisch accumulation, zero rounding drift).
    let mut cell_outflow_exact: Vec<ExactSum64> = vec![ExactSum64::default(); n_cells];
    let mut elec_current_exact: Vec<ExactSum64> = vec![ExactSum64::default(); n_elec];
    let mut ohmic_exact = ExactSum64::default();
    let mut motional_exact = ExactSum64::default();
    let mut max_current_density_a_per_m2 = 0.0f64;

    let node_potential = |n: CircuitNode| -> f64 {
        match n {
            CircuitNode::Cell(i) => cell_potentials_v[i],
            CircuitNode::Electrode(i) => spec.electrode_potentials_v[i],
        }
    };

    let mut face_drops = Vec::with_capacity(n_faces);
    let mut face_currents = Vec::with_capacity(n_faces);
    let mut face_heats = Vec::with_capacity(n_faces);
    let mut face_densities = Vec::with_capacity(n_faces);

    for (idx, face) in spec.faces.iter().enumerate() {
        let g = face_conductances[idx];
        let emf = face_emfs[idx];
        let delta_phi = node_potential(face.tail) - node_potential(face.head) + emf;
        let current_a = g * delta_phi;
        let ohmic_heat_w = (current_a * current_a) / g;
        let current_density = current_a.abs() / face.area_m2;
        if !current_a.is_finite() || !ohmic_heat_w.is_finite() {
            return Err(format!("non-finite current or heat at face {idx}"));
        }

        ohmic_exact
            .add_product(current_a, delta_phi)
            .map_err(|e| format!("exact ohmic sum failed: {e}"))?;
        motional_exact
            .add_product(current_a, emf)
            .map_err(|e| format!("exact motional sum failed: {e}"))?;
        if current_density > max_current_density_a_per_m2 {
            max_current_density_a_per_m2 = current_density;
        }

        match face.tail {
            CircuitNode::Cell(c) => {
                cell_outflow_exact[c]
                    .add(current_a)
                    .map_err(|e| format!("exact kcl sum failed: {e}"))?;
            }
            CircuitNode::Electrode(e) => {
                elec_current_exact[e]
                    .add(current_a)
                    .map_err(|e| format!("exact electrode sum failed: {e}"))?;
            }
        }
        match face.head {
            CircuitNode::Cell(c) => {
                cell_outflow_exact[c]
                    .sub(current_a)
                    .map_err(|e| format!("exact kcl sum failed: {e}"))?;
            }
            CircuitNode::Electrode(e) => {
                elec_current_exact[e]
                    .sub(current_a)
                    .map_err(|e| format!("exact electrode sum failed: {e}"))?;
            }
        }

        face_drops.push(delta_phi);
        face_currents.push(current_a);
        face_heats.push(ohmic_heat_w);
        face_densities.push(current_density);
    }

    // Compute exact analytical adjoint sensitivities d(phi)/d(G_f), d(I_f)/d(G_f), d(P_ohm)/d(G_f)
    // by differentiating KCL: A * (d phi / d G_f) = -delta_phi_f * (e_tail - e_head).
    let mut solved_faces = Vec::with_capacity(n_faces);
    for (idx, face) in spec.faces.iter().enumerate() {
        let g = face_conductances[idx];
        let emf = face_emfs[idx];
        let delta_phi = face_drops[idx];
        let mut sens_rhs = vec![0.0f64; n_cells];
        if let CircuitNode::Cell(t) = face.tail {
            sens_rhs[t] -= delta_phi;
        }
        if let CircuitNode::Cell(h) = face.head {
            sens_rhs[h] += delta_phi;
        }
        let d_phi = if sens_rhs.iter().any(|&v| v != 0.0) {
            solve_linear_system_pivoted(mat.clone(), sens_rhs)?
        } else {
            vec![0.0f64; n_cells]
        };

        let d_node = |n: CircuitNode| -> f64 {
            match n {
                CircuitNode::Cell(i) => d_phi[i],
                CircuitNode::Electrode(_) => 0.0,
            }
        };
        let d_self_current = delta_phi + g * (d_node(face.tail) - d_node(face.head));

        // d(P_ohm)/d(G_f) = (delta_phi_f)^2 + sum_k 2 * G_k * delta_phi_k * (d_phi_tail(k) - d_phi_head(k))
        let mut d_p_exact = ExactSum64::default();
        let _ = d_p_exact.add_product(delta_phi, delta_phi);
        for (k, other) in spec.faces.iter().enumerate() {
            let d_drop_k = d_node(other.tail) - d_node(other.head);
            if d_drop_k != 0.0 {
                let _ = d_p_exact.add_product(2.0 * face_currents[k], d_drop_k);
            }
        }
        let d_ohmic_heat_w_per_s = d_p_exact.to_f64();
        let d_ohmic_heat_w_per_conductivity =
            d_ohmic_heat_w_per_s * (face.area_m2 / face.distance_m);

        solved_faces.push(SolvedFace {
            index: idx,
            label: face.label.clone(),
            tail: face.tail,
            head: face.head,
            conductance_s: g,
            resistance_ohm: 1.0 / g,
            motional_emf_v: emf,
            current_a: face_currents[idx],
            current_density_a_per_m2: face_densities[idx],
            ohmic_heat_w: face_heats[idx],
            sensitivity: FaceSensitivity {
                d_cell_potentials_v_per_s: d_phi,
                d_self_current_a_per_s: d_self_current,
                d_ohmic_heat_w_per_s,
                d_ohmic_heat_w_per_conductivity,
            },
        });
    }

    let electrode_currents_a: Vec<f64> =
        elec_current_exact.iter().map(ExactSum64::to_f64).collect();

    let mut max_kcl_residual_a = 0.0f64;
    for (c, exact_outflow) in cell_outflow_exact.iter().enumerate() {
        let mut diff = *exact_outflow;
        let port = spec.cell_port_currents_a.get(c).copied().unwrap_or(0.0);
        let _ = diff.sub(port);
        let res = diff.to_f64().abs();
        if res > max_kcl_residual_a {
            max_kcl_residual_a = res;
        }
    }

    let mut boundary_exact = ExactSum64::default();
    for (e, &i_e) in electrode_currents_a.iter().enumerate() {
        let _ = boundary_exact.add_product(spec.electrode_potentials_v[e], i_e);
    }
    for (c, &i_port) in spec.cell_port_currents_a.iter().enumerate() {
        let _ = boundary_exact.add_product(cell_potentials_v[c], i_port);
    }

    let mut balance_defect = boundary_exact;
    let _ = balance_defect.add_exact(&motional_exact);
    let _ = balance_defect.sub_exact(&ohmic_exact);

    let total_ohmic_heat_w = ohmic_exact.to_f64();
    let ohmic_heat_bounds_w = ohmic_exact.to_f64_bounds();
    let boundary_electrical_power_w = boundary_exact.to_f64();
    let motional_emf_power_w = motional_exact.to_f64();
    let power_balance_defect_w = balance_defect.to_f64().abs();

    let max_rust_snippet = render_max_rust_snippet(spec);

    Ok(SolvedCircuitState {
        cell_potentials_v,
        electrode_currents_a,
        max_kcl_residual_a,
        total_ohmic_heat_w,
        ohmic_heat_bounds_w,
        boundary_electrical_power_w,
        motional_emf_power_w,
        power_balance_defect_w,
        max_current_density_a_per_m2,
        faces: solved_faces,
        max_rust_snippet,
    })
}

/// Solves a 1D conservative finite-volume ring advection-diffusion rollout (`navier::periodic`).
pub fn solve_navier_transport(
    spec: &NavierTransportDesignSpec,
) -> Result<SolvedNavierState, String> {
    if spec.cells < 4 || spec.cells > MAX_NAVIER_CELLS {
        return Err(format!("cells must be in 4..={MAX_NAVIER_CELLS}"));
    }
    if !spec.dx_m.is_finite() || spec.dx_m <= 0.0 {
        return Err("dx_m must be finite and > 0".into());
    }
    if !spec.dt_s.is_finite() || spec.dt_s <= 0.0 {
        return Err("dt_s must be finite and > 0".into());
    }
    if !spec.velocity_m_per_s.is_finite() {
        return Err("velocity_m_per_s must be finite".into());
    }
    if !spec.diffusivity_m2_per_s.is_finite() || spec.diffusivity_m2_per_s < 0.0 {
        return Err("diffusivity_m2_per_s must be finite and >= 0".into());
    }
    if spec.steps == 0 || spec.steps > MAX_SIM_STEPS {
        return Err(format!("steps must be in 1..={MAX_SIM_STEPS}"));
    }
    if !spec.initial_pulse_mass_kg.is_finite() || spec.initial_pulse_mass_kg <= 0.0 {
        return Err("initial_pulse_mass_kg must be finite and > 0".into());
    }

    let n = spec.cells;
    let advective_cfl = spec.velocity_m_per_s.abs() * spec.dt_s / spec.dx_m;
    let diffusive_fourier = spec.diffusivity_m2_per_s * spec.dt_s / (spec.dx_m * spec.dx_m);
    let stability_number = advective_cfl + 2.0 * diffusive_fourier;

    let mut q = vec![0.0f64; n];
    q[0] = spec.initial_pulse_mass_kg / spec.dx_m;
    let total_variation = |arr: &[f64]| -> f64 {
        let mut tv = ExactSum64::default();
        for i in 0..arr.len() {
            let j = (i + 1) % arr.len();
            let _ = tv.add((arr[j] - arr[i]).abs());
        }
        tv.to_f64()
    };
    let total_variation_before = total_variation(&q);
    let mut init_mass_exact = ExactSum64::default();
    for &val in &q {
        let _ = init_mass_exact.add_product(val, spec.dx_m);
    }
    let initial_mass_kg = init_mass_exact.to_f64();
    let mut min_concentration = 0.0f64;
    let mut next = vec![0.0f64; n];
    let mut fluxes = vec![0.0f64; n]; // flux across right face of cell i (between i and (i+1)%n)

    for _ in 0..spec.steps {
        for i in 0..n {
            let j = (i + 1) % n;
            let adv_flux = if spec.velocity_m_per_s >= 0.0 {
                spec.velocity_m_per_s * q[i]
            } else {
                spec.velocity_m_per_s * q[j]
            };
            let diff_flux = -spec.diffusivity_m2_per_s * (q[j] - q[i]) / spec.dx_m;
            fluxes[i] = adv_flux + diff_flux;
        }
        for i in 0..n {
            let left = (i + n - 1) % n;
            let updated = q[i] - (spec.dt_s / spec.dx_m) * (fluxes[i] - fluxes[left]);
            if !updated.is_finite() {
                return Err("navier explicit transport step diverged to non-finite value".into());
            }
            if updated < min_concentration {
                min_concentration = updated;
            }
            next[i] = updated;
        }
        std::mem::swap(&mut q, &mut next);
    }

    let mut final_mass_exact = ExactSum64::default();
    for &val in &q {
        let _ = final_mass_exact.add_product(val, spec.dx_m);
    }
    let final_mass_kg = final_mass_exact.to_f64();
    let mut drift_exact = final_mass_exact;
    let _ = drift_exact.sub_exact(&init_mass_exact);
    let mass_drift_kg = drift_exact.to_f64().abs();
    let final_peak_concentration = q.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let total_variation_after = total_variation(&q);
    let tv_diminishing = total_variation_after <= total_variation_before + 1e-11;
    let total_time_s = (spec.steps as f64) * spec.dt_s;
    let advected_distance_m = spec.velocity_m_per_s.abs() * total_time_s;

    Ok(SolvedNavierState {
        advective_cfl,
        diffusive_fourier,
        stability_number,
        total_time_s,
        advected_distance_m,
        initial_mass_kg,
        final_mass_kg,
        mass_drift_kg,
        min_concentration,
        final_peak_concentration,
        total_variation_before,
        total_variation_after,
        tv_diminishing,
    })
}

/// Solves a coupled backward-Euler quasi-static Hartmann MHD channel rollout (`mhd::PeriodicMhd3`).
pub fn solve_mhd_channel(spec: &MhdChannelDesignSpec) -> Result<SolvedMhdState, String> {
    if !spec.density_kg_per_m3.is_finite() || spec.density_kg_per_m3 <= 0.0 {
        return Err("density_kg_per_m3 must be finite and > 0".into());
    }
    if !spec.viscosity_pa_s.is_finite() || spec.viscosity_pa_s <= 0.0 {
        return Err("viscosity_pa_s must be finite and > 0".into());
    }
    if !spec.conductivity_s_per_m.is_finite() || spec.conductivity_s_per_m <= 0.0 {
        return Err("conductivity_s_per_m must be finite and > 0".into());
    }
    if !spec.magnetic_field_t.is_finite() {
        return Err("magnetic_field_t must be finite".into());
    }
    if !spec.wavenumber_per_m.is_finite() || spec.wavenumber_per_m <= 0.0 {
        return Err("wavenumber_per_m must be finite and > 0".into());
    }
    if !spec.domain_volume_m3.is_finite() || spec.domain_volume_m3 <= 0.0 {
        return Err("domain_volume_m3 must be finite and > 0".into());
    }
    if !spec.initial_velocity_m_per_s.is_finite() || spec.initial_velocity_m_per_s <= 0.0 {
        return Err("initial_velocity_m_per_s must be finite and > 0".into());
    }
    if !spec.dt_s.is_finite() || spec.dt_s <= 0.0 {
        return Err("dt_s must be finite and > 0".into());
    }
    if spec.steps == 0 || spec.steps > MAX_SIM_STEPS {
        return Err(format!("steps must be in 1..={MAX_SIM_STEPS}"));
    }

    let rho = spec.density_kg_per_m3;
    let mu = spec.viscosity_pa_s;
    let sigma = spec.conductivity_s_per_m;
    let b = spec.magnetic_field_t;
    let k = spec.wavenumber_per_m;
    let vol = spec.domain_volume_m3;
    let dt = spec.dt_s;

    let hartmann_number = b.abs() * (1.0 / k) * (sigma / mu).sqrt();
    let stuart_number = (sigma * b * b * (1.0 / k)) / (rho * spec.initial_velocity_m_per_s);
    let drag_rate = (mu * k * k + sigma * b * b) / rho;
    let kinetic_before_j =
        0.5 * rho * vol * spec.initial_velocity_m_per_s * spec.initial_velocity_m_per_s;

    let mut u = spec.initial_velocity_m_per_s;
    let mut visc_exact = ExactSum64::default();
    let mut ohmic_exact = ExactSum64::default();
    let mut impl_exact = ExactSum64::default();

    // Exact backward-Euler identity:
    // rho (u_n - u_{n-1}) / dt = -(mu k^2 + sigma B^2) u_n
    // Multiplying by V * dt * u_n yields:
    // 0.5 rho V (u_{n-1}^2 - u_n^2) = dt V mu k^2 u_n^2 + dt V sigma B^2 u_n^2 + 0.5 rho V (u_n - u_{n-1})^2
    for _ in 0..spec.steps {
        let u_next = u / (1.0 + dt * drag_rate);
        let du = u_next - u;
        let _ = visc_exact.add_product(dt * vol * mu * k * k, u_next * u_next);
        let _ = ohmic_exact.add_product(dt * vol * sigma * b * b, u_next * u_next);
        let _ = impl_exact.add_product(0.5 * rho * vol, du * du);
        u = u_next;
    }

    let viscous_dissipation_j = visc_exact.to_f64();
    let ohmic_heat_j = ohmic_exact.to_f64();
    let implicit_step_work_j = impl_exact.to_f64();
    let ohmic_to_viscous_ratio = if viscous_dissipation_j > 0.0 {
        ohmic_heat_j / viscous_dissipation_j
    } else {
        0.0
    };

    let kinetic_after_j = 0.5 * rho * vol * u * u;
    let kinetic_reduction_fraction = if kinetic_before_j > 0.0 {
        ((kinetic_before_j - kinetic_after_j) / kinetic_before_j).clamp(0.0, 1.0)
    } else {
        0.0
    };
    let mut ledger = ExactSum64::default();
    let _ = ledger.add(kinetic_before_j);
    let _ = ledger.sub(kinetic_after_j);
    let _ = ledger.sub_exact(&visc_exact);
    let _ = ledger.sub_exact(&ohmic_exact);
    let _ = ledger.sub_exact(&impl_exact);
    let energy_ledger_defect_j = ledger.to_f64().abs();

    Ok(SolvedMhdState {
        hartmann_number,
        stuart_number,
        ohmic_to_viscous_ratio,
        kinetic_before_j,
        kinetic_after_j,
        kinetic_reduction_fraction,
        viscous_dissipation_j,
        ohmic_heat_j,
        implicit_step_work_j,
        energy_ledger_defect_j,
        final_velocity_m_per_s: u,
    })
}

/// Evaluates a [`MarcellusDesignSubmission`] against explicit [`ChallengeTargets`], or performs
/// a standalone conservation-only physics verification when `targets` is `None`.
pub fn evaluate_design_with_targets(
    label: &str,
    targets: Option<&ChallengeTargets>,
    submission: &MarcellusDesignSubmission,
) -> MarcellusDesignEvaluation {
    if let Some(t) = targets {
        return match (t, submission) {
            (ChallengeTargets::MaxCircuit(ct), MarcellusDesignSubmission::MaxCircuit(spec)) => {
                evaluate_circuit_against_targets(label, spec, ct)
            }
            (
                ChallengeTargets::NavierTransport(nt),
                MarcellusDesignSubmission::NavierTransport(spec),
            ) => evaluate_navier_against_targets(label, spec, nt),
            (ChallengeTargets::MhdChannel(mt), MarcellusDesignSubmission::MhdChannel(spec)) => {
                evaluate_mhd_against_targets(label, spec, mt)
            }
            _ => MarcellusDesignEvaluation {
                challenge_id: label.to_owned(),
                solver: "mismatch".into(),
                passed: false,
                score_bps: -10_000,
                checks: vec![PhysicsCheck {
                    check_id: "domain.match".into(),
                    passed: false,
                    detail: "submission domain does not match custom_targets domain".into(),
                }],
                repair_hints: vec!["Align submission.domain with custom_targets.domain.".into()],
                solved: None,
            },
        };
    }

    // Standalone conservation-law solve (no external engineering targets).
    match submission {
        MarcellusDesignSubmission::MaxCircuit(spec) => {
            let standalone = CircuitTargetSpec {
                min_cells: 1,
                min_electrodes: 1,
                min_faces: 1,
                required_electrode_potentials_v: Vec::new(),
                voltage_targets: Vec::new(),
                current_targets: Vec::new(),
                min_ohmic_heat_w: None,
                max_ohmic_heat_w: None,
                min_extracted_electrical_power_w: None,
                max_current_density_a_per_m2: None,
                max_kcl_residual_a: 1e-9,
                max_power_balance_defect_w: 1e-9,
            };
            evaluate_circuit_against_targets(label, spec, &standalone)
        }
        MarcellusDesignSubmission::NavierTransport(spec) => {
            let standalone = NavierTargetSpec {
                min_advected_distance_m: 0.0,
                max_advected_distance_m: f64::MAX,
                max_stability_number: 1.0,
                max_mass_drift_kg: 1e-10,
            };
            evaluate_navier_against_targets(label, spec, &standalone)
        }
        MarcellusDesignSubmission::MhdChannel(spec) => {
            let standalone = MhdTargetSpec {
                min_kinetic_reduction_fraction: 0.0,
                max_kinetic_reduction_fraction: 1.0,
                min_hartmann_number: 0.0,
                max_energy_defect_j: 1e-9,
            };
            evaluate_mhd_against_targets(label, spec, &standalone)
        }
    }
}

/// Evaluates any [`MarcellusDesignSubmission`] against a [`MarcellusChallenge`], returning
/// shaped dense RLVR rewards (`-10_000..=+10_000` bps) and actionable physics repair hints.
pub fn evaluate_design_against_challenge(
    challenge: &MarcellusChallenge,
    submission: &MarcellusDesignSubmission,
) -> MarcellusDesignEvaluation {
    match (&challenge.targets, submission) {
        (ChallengeTargets::MaxCircuit(target), MarcellusDesignSubmission::MaxCircuit(spec)) => {
            evaluate_circuit_against_targets(&challenge.challenge_id, spec, target)
        }
        (
            ChallengeTargets::NavierTransport(target),
            MarcellusDesignSubmission::NavierTransport(spec),
        ) => evaluate_navier_against_targets(&challenge.challenge_id, spec, target),
        (ChallengeTargets::MhdChannel(target), MarcellusDesignSubmission::MhdChannel(spec)) => {
            evaluate_mhd_against_targets(&challenge.challenge_id, spec, target)
        }
        _ => MarcellusDesignEvaluation {
            challenge_id: challenge.challenge_id.clone(),
            solver: challenge.solver.clone(),
            passed: false,
            score_bps: -10_000,
            checks: vec![PhysicsCheck {
                check_id: "domain.match".into(),
                passed: false,
                detail: format!(
                    "submission domain does not match challenge `{}` (expected solver `{}`)",
                    challenge.challenge_id, challenge.solver
                ),
            }],
            repair_hints: vec![format!(
                "Submit a JSON design whose `domain` matches challenge `{}` ({}).",
                challenge.challenge_id, challenge.solver
            )],
            solved: None,
        },
    }
}

fn evaluate_circuit_against_targets(
    challenge_id: &str,
    spec: &CircuitDesignSpec,
    target: &CircuitTargetSpec,
) -> MarcellusDesignEvaluation {
    let solved = match solve_circuit_design(spec) {
        Ok(s) => s,
        Err(err) => {
            return MarcellusDesignEvaluation {
                challenge_id: challenge_id.to_owned(),
                solver: "max".into(),
                passed: false,
                score_bps: -8_500,
                checks: vec![PhysicsCheck {
                    check_id: "max.circuit_solvable".into(),
                    passed: false,
                    detail: err.clone(),
                }],
                repair_hints: vec![
                    format!("Fix circuit topology/parameters: {err}"),
                    "Ensure every interior cell has a conducting path to at least one Dirichlet electrode and all face distances, areas, and conductivities are finite and > 0.".into(),
                ],
                solved: None,
            };
        }
    };

    let mut checks = Vec::new();
    let mut hints = Vec::new();
    let mut passed_all = true;

    // 1. Structural bounds.
    let topo_ok = spec.cell_volumes_m3.len() >= target.min_cells
        && spec.electrode_potentials_v.len() >= target.min_electrodes
        && spec.faces.len() >= target.min_faces;
    if !topo_ok {
        passed_all = false;
        hints.push(format!(
            "Provide at least {} cell(s), {} electrode(s), and {} face(s).",
            target.min_cells, target.min_electrodes, target.min_faces
        ));
    }
    checks.push(PhysicsCheck {
        check_id: "max.topology_bounds".into(),
        passed: topo_ok,
        detail: format!(
            "cells={} (min {}), electrodes={} (min {}), faces={} (min {})",
            spec.cell_volumes_m3.len(),
            target.min_cells,
            spec.electrode_potentials_v.len(),
            target.min_electrodes,
            spec.faces.len(),
            target.min_faces
        ),
    });

    // 2. Required supply electrode boundary voltages.
    for &(e_idx, req_v) in &target.required_electrode_potentials_v {
        let got = spec.electrode_potentials_v.get(e_idx).copied();
        let ok = got.is_some_and(|v| (v - req_v).abs() <= 1e-6);
        if !ok {
            passed_all = false;
            hints.push(format!(
                "Set electrode_potentials_v[{e_idx}] = {req_v:.3} V (currently {got:?})."
            ));
        }
        checks.push(PhysicsCheck {
            check_id: format!("max.electrode_boundary_{e_idx}"),
            passed: ok,
            detail: format!("electrode[{e_idx}] = {got:?} V (required {req_v:.3} V)"),
        });
    }

    // 3. Physical conservation laws (KCL + Tellegen power balance).
    let kcl_ok = solved.max_kcl_residual_a <= target.max_kcl_residual_a;
    if !kcl_ok {
        passed_all = false;
        hints.push(
            "Condition the circuit conductances so KCL residual stays within tolerance.".into(),
        );
    }
    checks.push(PhysicsCheck {
        check_id: "max.kcl_continuity".into(),
        passed: kcl_ok,
        detail: format!(
            "max KCL residual {:.3e} A <= {:.3e} A",
            solved.max_kcl_residual_a, target.max_kcl_residual_a
        ),
    });

    let power_ok = solved.power_balance_defect_w <= target.max_power_balance_defect_w;
    if !power_ok {
        passed_all = false;
        hints.push(
            "Reduce extreme conductance ratios to maintain Tellegen power balance precision."
                .into(),
        );
    }
    checks.push(PhysicsCheck {
        check_id: "max.tellegen_power_balance".into(),
        passed: power_ok,
        detail: format!(
            "power balance defect {:.3e} W <= {:.3e} W (P_boundary={:.4} W, P_emf={:.4} W, P_ohmic={:.4} W)",
            solved.power_balance_defect_w,
            target.max_power_balance_defect_w,
            solved.boundary_electrical_power_w,
            solved.motional_emf_power_w,
            solved.total_ohmic_heat_w
        ),
    });

    // 4. Target node voltages with smooth proximity credit.
    let mut continuous_penalties = Vec::new();
    for vt in &target.voltage_targets {
        let got = solved.cell_potentials_v.get(vt.cell_index).copied();
        let ok = got.is_some_and(|v| (v - vt.target_v).abs() <= vt.tolerance_v);
        if let Some(v) = got {
            let err = (v - vt.target_v).abs();
            let norm = (err / vt.target_v.abs().max(1.0)).min(2.0);
            continuous_penalties.push(norm);
            if !ok {
                passed_all = false;
                let dir = if v > vt.target_v {
                    "lower conductivity/area on supply-side faces or raise conductivity/area on ground-side faces"
                } else {
                    "raise conductivity/area on supply-side faces or lower conductivity/area on ground-side faces"
                };
                hints.push(format!(
                    "cell[{}] potential is {:.4} V vs target {:.4} V +/- {:.4} V: {dir}.",
                    vt.cell_index, v, vt.target_v, vt.tolerance_v
                ));
            }
        } else {
            passed_all = false;
            continuous_penalties.push(2.0);
            hints.push(format!(
                "Add cell {} to satisfy voltage target.",
                vt.cell_index
            ));
        }
        checks.push(PhysicsCheck {
            check_id: format!("max.voltage_cell_{}", vt.cell_index),
            passed: ok,
            detail: format!(
                "V(cell[{}]) = {:?} V (target {:.4} +/- {:.4} V)",
                vt.cell_index, got, vt.target_v, vt.tolerance_v
            ),
        });
    }

    // 5. Target electrode or face currents.
    for (idx, ct) in target.current_targets.iter().enumerate() {
        let measured = if let Some(e_idx) = ct.electrode_index {
            solved.electrode_currents_a.get(e_idx).copied()
        } else if let Some(f_idx) = ct.face_index {
            solved.faces.get(f_idx).map(|f| f.current_a)
        } else if let Some(label) = &ct.face_label {
            solved
                .faces
                .iter()
                .find(|f| f.label.as_deref() == Some(label.as_str()))
                .map(|f| f.current_a)
        } else {
            None
        };
        let value = measured.map(|v| if ct.use_magnitude { v.abs() } else { v });
        let ok = value.is_some_and(|v| (v - ct.target_a).abs() <= ct.tolerance_a);
        if let Some(v) = value {
            let err = (v - ct.target_a).abs();
            continuous_penalties.push((err / ct.target_a.abs().max(1.0)).min(2.0));
            if !ok {
                passed_all = false;
                hints.push(format!(
                    "Target current #{} measured {:.5} A vs target {:.5} A +/- {:.5} A; adjust branch conductance ratios.",
                    idx, v, ct.target_a, ct.tolerance_a
                ));
            }
        } else {
            passed_all = false;
            continuous_penalties.push(2.0);
            hints.push(format!(
                "Missing target electrode or labeled face (`{:?}`) for current check #{idx}.",
                ct.face_label
            ));
        }
        checks.push(PhysicsCheck {
            check_id: format!("max.current_target_{idx}"),
            passed: ok,
            detail: format!(
                "measured={value:?} A (target {:.5} +/- {:.5} A)",
                ct.target_a, ct.tolerance_a
            ),
        });
    }

    // 6. Thermal dissipation, current density, and MHD power extraction bounds.
    if let Some(min_p) = target.min_ohmic_heat_w {
        let ok = solved.total_ohmic_heat_w >= min_p;
        if !ok {
            passed_all = false;
            hints.push(format!(
                "Total Ohmic heat {:.4} W is below minimum active load {:.4} W; increase network conductance.",
                solved.total_ohmic_heat_w, min_p
            ));
        }
        checks.push(PhysicsCheck {
            check_id: "max.min_ohmic_heat".into(),
            passed: ok,
            detail: format!(
                "P_ohmic = {:.4} W >= {:.4} W",
                solved.total_ohmic_heat_w, min_p
            ),
        });
    }
    if let Some(max_p) = target.max_ohmic_heat_w {
        let ok = solved.total_ohmic_heat_w <= max_p;
        if !ok {
            passed_all = false;
            let over = ((solved.total_ohmic_heat_w - max_p) / max_p.max(1.0)).min(2.0);
            continuous_penalties.push(over);
            hints.push(format!(
                "Total Ohmic heat {:.4} W exceeds thermal limit {:.4} W; scale down conductivities proportionally to keep node voltages unchanged while lowering power.",
                solved.total_ohmic_heat_w, max_p
            ));
        }
        checks.push(PhysicsCheck {
            check_id: "max.thermal_budget".into(),
            passed: ok,
            detail: format!(
                "P_ohmic = {:.4} W <= {:.4} W",
                solved.total_ohmic_heat_w, max_p
            ),
        });
    }
    if let Some(max_j) = target.max_current_density_a_per_m2 {
        let ok = solved.max_current_density_a_per_m2 <= max_j;
        if !ok {
            passed_all = false;
            let over = ((solved.max_current_density_a_per_m2 - max_j) / max_j.max(1.0)).min(2.0);
            continuous_penalties.push(over);
            hints.push(format!(
                "Max face current density {:.3} A/m^2 exceeds limit {:.3} A/m^2; widen face area_m2 or split current across parallel branches.",
                solved.max_current_density_a_per_m2, max_j
            ));
        }
        checks.push(PhysicsCheck {
            check_id: "max.current_density_limit".into(),
            passed: ok,
            detail: format!(
                "max |J| = {:.3} A/m^2 <= {:.3} A/m^2",
                solved.max_current_density_a_per_m2, max_j
            ),
        });
    }
    if let Some(min_ext) = target.min_extracted_electrical_power_w {
        let extracted_w = -solved.boundary_electrical_power_w;
        let ok = extracted_w >= min_ext;
        if !ok {
            passed_all = false;
            let gap = ((min_ext - extracted_w) / min_ext.max(1.0)).clamp(0.0, 2.0);
            continuous_penalties.push(gap);
            hints.push(format!(
                "Extracted electrical power is {:.4} W vs required >= {:.4} W; align velocity_m_per_s x magnetic_induction_t along the face axis normal to drive current into the positive load electrode.",
                extracted_w, min_ext
            ));
        }
        checks.push(PhysicsCheck {
            check_id: "max.faraday_power_extraction".into(),
            passed: ok,
            detail: format!(
                "extracted electrical power = {:.4} W >= {:.4} W (motional EMF work = {:.4} W)",
                extracted_w, min_ext, solved.motional_emf_power_w
            ),
        });
    }

    let score_bps = compute_shaped_rlvr_score(passed_all, &checks, &continuous_penalties);

    MarcellusDesignEvaluation {
        challenge_id: challenge_id.to_owned(),
        solver: "max".into(),
        passed: passed_all,
        score_bps,
        checks,
        repair_hints: hints,
        solved: Some(SolvedPhysicsState::MaxCircuit(solved)),
    }
}

fn evaluate_navier_against_targets(
    challenge_id: &str,
    spec: &NavierTransportDesignSpec,
    target: &NavierTargetSpec,
) -> MarcellusDesignEvaluation {
    let solved = match solve_navier_transport(spec) {
        Ok(s) => s,
        Err(err) => {
            return MarcellusDesignEvaluation {
                challenge_id: challenge_id.to_owned(),
                solver: "navier".into(),
                passed: false,
                score_bps: -8_500,
                checks: vec![PhysicsCheck {
                    check_id: "navier.solvable".into(),
                    passed: false,
                    detail: err.clone(),
                }],
                repair_hints: vec![format!("Fix navier transport parameters: {err}")],
                solved: None,
            };
        }
    };

    let mut checks = Vec::new();
    let mut hints = Vec::new();
    let mut penalties = Vec::new();
    let mut passed_all = true;

    let stab_ok = solved.stability_number <= target.max_stability_number
        && solved.min_concentration >= -1e-12;
    if !stab_ok {
        passed_all = false;
        penalties.push((solved.stability_number - target.max_stability_number).clamp(0.1, 2.0));
        hints.push(format!(
            "Stability number {:.4} exceeds {:.4} (min concentration {:.3e}); reduce dt_s or increase dx_m.",
            solved.stability_number, target.max_stability_number, solved.min_concentration
        ));
    }
    checks.push(PhysicsCheck {
        check_id: "navier.cfl_positivity".into(),
        passed: stab_ok,
        detail: format!(
            "stability={:.4} <= {:.4} (CFL={:.4}, Fo={:.4}, min_q={:.3e})",
            solved.stability_number,
            target.max_stability_number,
            solved.advective_cfl,
            solved.diffusive_fourier,
            solved.min_concentration
        ),
    });

    let mass_ok = solved.mass_drift_kg <= target.max_mass_drift_kg;
    if !mass_ok {
        passed_all = false;
        penalties.push(1.0);
        hints.push(
            "Reduce dt_s/steps to preserve finite-volume mass conservation precision.".into(),
        );
    }
    checks.push(PhysicsCheck {
        check_id: "navier.mass_conservation".into(),
        passed: mass_ok,
        detail: format!(
            "mass drift {:.3e} kg <= {:.3e} kg",
            solved.mass_drift_kg, target.max_mass_drift_kg
        ),
    });

    let dist_ok = solved.advected_distance_m >= target.min_advected_distance_m
        && solved.advected_distance_m <= target.max_advected_distance_m;
    if !dist_ok {
        passed_all = false;
        let mid = 0.5 * (target.min_advected_distance_m + target.max_advected_distance_m);
        penalties.push(((solved.advected_distance_m - mid).abs() / mid.max(1.0)).min(2.0));
        hints.push(format!(
            "Advected distance {:.3} m is outside {:.3}..={:.3} m; adjust steps or velocity_m_per_s.",
            solved.advected_distance_m,
            target.min_advected_distance_m,
            target.max_advected_distance_m
        ));
    }
    checks.push(PhysicsCheck {
        check_id: "navier.advected_distance".into(),
        passed: dist_ok,
        detail: format!(
            "distance={:.3} m in {:.3}..={:.3} m",
            solved.advected_distance_m,
            target.min_advected_distance_m,
            target.max_advected_distance_m
        ),
    });

    let score_bps = compute_shaped_rlvr_score(passed_all, &checks, &penalties);
    MarcellusDesignEvaluation {
        challenge_id: challenge_id.to_owned(),
        solver: "navier".into(),
        passed: passed_all,
        score_bps,
        checks,
        repair_hints: hints,
        solved: Some(SolvedPhysicsState::NavierTransport(solved)),
    }
}

fn evaluate_mhd_against_targets(
    challenge_id: &str,
    spec: &MhdChannelDesignSpec,
    target: &MhdTargetSpec,
) -> MarcellusDesignEvaluation {
    let solved = match solve_mhd_channel(spec) {
        Ok(s) => s,
        Err(err) => {
            return MarcellusDesignEvaluation {
                challenge_id: challenge_id.to_owned(),
                solver: "mhd".into(),
                passed: false,
                score_bps: -8_500,
                checks: vec![PhysicsCheck {
                    check_id: "mhd.solvable".into(),
                    passed: false,
                    detail: err.clone(),
                }],
                repair_hints: vec![format!("Fix MHD channel parameters: {err}")],
                solved: None,
            };
        }
    };

    let mut checks = Vec::new();
    let mut hints = Vec::new();
    let mut penalties = Vec::new();
    let mut passed_all = true;

    let ledger_ok = solved.energy_ledger_defect_j <= target.max_energy_defect_j;
    if !ledger_ok {
        passed_all = false;
        penalties.push(1.0);
        hints.push("Energy ledger balance exceeded tolerance; adjust step scale.".into());
    }
    checks.push(PhysicsCheck {
        check_id: "mhd.energy_ledger".into(),
        passed: ledger_ok,
        detail: format!(
            "defect {:.3e} J <= {:.3e} J (E0={:.4} J -> E1={:.4} J, Q_ohmic={:.4} J, Q_visc={:.4} J)",
            solved.energy_ledger_defect_j,
            target.max_energy_defect_j,
            solved.kinetic_before_j,
            solved.kinetic_after_j,
            solved.ohmic_heat_j,
            solved.viscous_dissipation_j
        ),
    });

    let ha_ok = solved.hartmann_number >= target.min_hartmann_number;
    if !ha_ok {
        passed_all = false;
        penalties.push(
            ((target.min_hartmann_number - solved.hartmann_number)
                / target.min_hartmann_number.max(1.0))
            .clamp(0.1, 2.0),
        );
        hints.push(format!(
            "Hartmann number {:.3} < {:.3}; increase magnetic_field_t or conductivity_s_per_m.",
            solved.hartmann_number, target.min_hartmann_number
        ));
    }
    checks.push(PhysicsCheck {
        check_id: "mhd.hartmann_regime".into(),
        passed: ha_ok,
        detail: format!(
            "Ha = {:.3} >= {:.3}",
            solved.hartmann_number, target.min_hartmann_number
        ),
    });

    let damp_ok = solved.kinetic_reduction_fraction >= target.min_kinetic_reduction_fraction
        && solved.kinetic_reduction_fraction <= target.max_kinetic_reduction_fraction;
    if !damp_ok {
        passed_all = false;
        let mid =
            0.5 * (target.min_kinetic_reduction_fraction + target.max_kinetic_reduction_fraction);
        penalties.push((solved.kinetic_reduction_fraction - mid).abs().min(2.0));
        hints.push(format!(
            "Kinetic energy reduction {:.3} outside {:.3}..={:.3}; tune magnetic_field_t, dt_s, or steps.",
            solved.kinetic_reduction_fraction,
            target.min_kinetic_reduction_fraction,
            target.max_kinetic_reduction_fraction
        ));
    }
    checks.push(PhysicsCheck {
        check_id: "mhd.kinetic_damping".into(),
        passed: damp_ok,
        detail: format!(
            "reduction={:.3} in {:.3}..={:.3}",
            solved.kinetic_reduction_fraction,
            target.min_kinetic_reduction_fraction,
            target.max_kinetic_reduction_fraction
        ),
    });

    let score_bps = compute_shaped_rlvr_score(passed_all, &checks, &penalties);
    MarcellusDesignEvaluation {
        challenge_id: challenge_id.to_owned(),
        solver: "mhd".into(),
        passed: passed_all,
        score_bps,
        checks,
        repair_hints: hints,
        solved: Some(SolvedPhysicsState::MhdChannel(solved)),
    }
}

/// Computes a deterministic, shaped dense RLVR reward in `-10_000..=+10_000` bps.
///
/// Full pass always yields `+10_000` bps; partial failures smoothly reward passing conservation
/// checks and proximity to physical targets so `lupo`'s `ExactSum64` GRPO/RLOO optimizer can
/// separate strong routes from coarse ones even before 100% convergence.
fn compute_shaped_rlvr_score(
    passed_all: bool,
    checks: &[PhysicsCheck],
    continuous_penalties: &[f64],
) -> i32 {
    if passed_all {
        return 10_000;
    }
    let total = checks.len().max(1) as f64;
    let passed = checks.iter().filter(|c| c.passed).count() as f64;
    let pass_ratio = passed / total; // 0.0..1.0
    let mean_penalty = if continuous_penalties.is_empty() {
        0.5
    } else {
        continuous_penalties.iter().sum::<f64>() / (continuous_penalties.len() as f64)
    };
    // Map to -7_500..=+6_500 bps for partial solutions (strictly below full pass 10_000).
    let raw = -6_500.0 + (pass_ratio * 12_000.0) - (mean_penalty.clamp(0.0, 2.0) * 1_500.0);
    (raw.round() as i32).clamp(-9_500, 6_500)
}

/// Live [`RlvrVerifier`] evaluating model-generated JSON designs against a [`MarcellusChallenge`].
#[derive(Clone, Debug)]
pub struct MarcellusDesignVerifier {
    id: ValidatedName,
    challenge: MarcellusChallenge,
}

impl MarcellusDesignVerifier {
    /// Creates a new [`MarcellusDesignVerifier`] bound to `challenge`.
    pub fn new(id: ValidatedName, challenge: MarcellusChallenge) -> Self {
        Self { id, challenge }
    }

    /// Returns the underlying challenge definition.
    pub fn challenge(&self) -> &MarcellusChallenge {
        &self.challenge
    }
}

/// Extracts and deserializes a [`MarcellusDesignSubmission`] from model output text.
///
/// Prefers the last ```` ```json ```` fenced block when present; otherwise scans balanced
/// top-level JSON objects (respecting JSON string literals and escapes) and returns the last
/// valid [`MarcellusDesignSubmission`], supporting models that discuss schema snippets before
/// emitting their final design.
pub fn extract_design_submission(content: &str) -> Result<MarcellusDesignSubmission, String> {
    let mut last_err: Option<String> = None;

    // 1. Scan ```json fenced blocks from last to first.
    let mut rest = content;
    let mut fenced_candidates = Vec::new();
    while let Some(pos) = rest.find("```json") {
        let after = &rest[pos + 7..];
        let body = match after.find('\n') {
            Some(nl) => &after[nl + 1..],
            None => after,
        };
        if let Some(end) = body.find("```") {
            fenced_candidates.push(body[..end].trim());
            rest = &body[end + 3..];
        } else {
            break;
        }
    }
    for cand in fenced_candidates.into_iter().rev() {
        match serde_json::from_str::<MarcellusDesignSubmission>(cand) {
            Ok(sub) => return Ok(sub),
            Err(err) => last_err = Some(err.to_string()),
        }
    }

    // 2. Scan all balanced top-level `{ ... }` objects from last to first.
    let bytes = content.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let start = i;
            let mut depth = 0usize;
            let mut in_str = false;
            let mut escaped = false;
            let mut j = i;
            while j < bytes.len() {
                let b = bytes[j];
                if in_str {
                    if escaped {
                        escaped = false;
                    } else if b == b'\\' {
                        escaped = true;
                    } else if b == b'"' {
                        in_str = false;
                    }
                } else if b == b'"' {
                    in_str = true;
                } else if b == b'{' {
                    depth += 1;
                } else if b == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        spans.push((start, j + 1));
                        i = j;
                        break;
                    }
                }
                j += 1;
            }
        }
        i += 1;
    }

    for (start, end) in spans.into_iter().rev() {
        match serde_json::from_str::<MarcellusDesignSubmission>(&content[start..end]) {
            Ok(sub) => return Ok(sub),
            Err(err) => last_err = Some(err.to_string()),
        }
    }

    Err(last_err.unwrap_or_else(|| "missing JSON design object".into()))
}

impl RlvrVerifier for MarcellusDesignVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let challenge = self.challenge.clone();
        let content = response.content.clone();
        Box::pin(async move {
            let submission = match extract_design_submission(&content) {
                Ok(s) => s,
                Err(err) => {
                    return VerifierSignal::new(
                        id,
                        false,
                        -9_500,
                        1,
                        format!(
                            "invalid or missing Marcellus design JSON for `{}`: {err}",
                            challenge.challenge_id
                        ),
                    );
                }
            };
            let eval = evaluate_design_against_challenge(&challenge, &submission);
            let summary = if eval.passed {
                format!(
                    "verified `{}` ({} solver, {} checks passed)",
                    eval.challenge_id,
                    eval.solver,
                    eval.checks.len()
                )
            } else {
                let hint = eval
                    .repair_hints
                    .first()
                    .cloned()
                    .unwrap_or_else(|| "design failed physical constraints".into());
                format!(
                    "failed `{}` ({} bps): {}",
                    eval.challenge_id, eval.score_bps, hint
                )
            };
            VerifierSignal::new(id, eval.passed, eval.score_bps, 2, summary)
        })
    }
}

fn validate_node(
    face_idx: usize,
    end: &str,
    node: CircuitNode,
    n_cells: usize,
    n_elec: usize,
) -> Result<(), String> {
    match node {
        CircuitNode::Cell(c) if c < n_cells => Ok(()),
        CircuitNode::Cell(c) => Err(format!(
            "faces[{face_idx}].{end} references Cell({c}) out of bounds (n_cells={n_cells})"
        )),
        CircuitNode::Electrode(e) if e < n_elec => Ok(()),
        CircuitNode::Electrode(e) => Err(format!(
            "faces[{face_idx}].{end} references Electrode({e}) out of bounds (n_electrodes={n_elec})"
        )),
    }
}

fn cross3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// Solves a small dense linear system `A x = b` via Gaussian elimination with partial pivoting.
fn solve_linear_system_pivoted(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Result<Vec<f64>, String> {
    let n = b.len();
    for col in 0..n {
        let mut pivot_row = col;
        let mut pivot_abs = a[col][col].abs();
        for (r, row) in a.iter().enumerate().skip(col + 1) {
            let v = row[col].abs();
            if v > pivot_abs {
                pivot_abs = v;
                pivot_row = r;
            }
        }
        if !pivot_abs.is_finite() || pivot_abs < 1e-15 {
            return Err(format!(
                "singular conductance matrix at cell {col}: ensure every cell island connects to at least one Dirichlet electrode"
            ));
        }
        if pivot_row != col {
            a.swap(col, pivot_row);
            b.swap(col, pivot_row);
        }
        let pivot = a[col][col];
        let (head, tail) = a.split_at_mut(col + 1);
        let pivot_row_vals = &head[col];
        for (offset, row) in tail.iter_mut().enumerate() {
            let r = col + 1 + offset;
            let factor = row[col] / pivot;
            row[col] = 0.0;
            for (cell, &p_val) in row[(col + 1)..]
                .iter_mut()
                .zip(&pivot_row_vals[(col + 1)..])
            {
                *cell -= factor * p_val;
            }
            b[r] -= factor * b[col];
        }
    }

    let mut x = vec![0.0f64; n];
    for r in (0..n).rev() {
        let mut sum = b[r];
        for c in (r + 1)..n {
            sum -= a[r][c] * x[c];
        }
        let val = sum / a[r][r];
        if !val.is_finite() {
            return Err("non-finite nodal potential during back-substitution".into());
        }
        x[r] = val;
    }
    Ok(x)
}

/// Renders a ready-to-compile Rust snippet constructing `spec` with `marcellus::max::Circuit`.
fn render_max_rust_snippet(spec: &CircuitDesignSpec) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "use max::{{Axis, Circuit, Face, Inputs, Limits, Node, SolveOptions}};"
    );
    let _ = writeln!(out, "let circuit = Circuit::new(");
    let _ = writeln!(out, "    vec!{:?},", spec.cell_volumes_m3);
    let _ = writeln!(out, "    {},", spec.electrode_potentials_v.len());
    let _ = writeln!(out, "    vec![");
    for face in &spec.faces {
        let _ = writeln!(
            out,
            "        Face {{ tail: {}, head: {}, axis: {}, distance: {:?}, area: {:?}, conductivity: {:?} }},",
            face.tail.rust_expr(),
            face.head.rust_expr(),
            face.axis.rust_variant(),
            face.distance_m,
            face.area_m2,
            face.conductivity_s_per_m
        );
    }
    let _ = writeln!(out, "    ],");
    let _ = writeln!(
        out,
        "    Limits {{ cells: {}, electrodes: {}, faces: {} }},",
        spec.cell_volumes_m3.len(),
        spec.electrode_potentials_v.len(),
        spec.faces.len()
    );
    let _ = writeln!(out, ")?;");
    let _ = writeln!(
        out,
        "let solved = circuit.solve_potential_with_heat_certificate(&{:?}, &velocity, &magnetic_induction, SolveOptions::default())?;",
        spec.electrode_potentials_v
    );
    out
}

/// One recorded iteration of physics-guided adjoint circuit refinement.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct RefinementStep {
    /// Zero-based refinement iteration (`0` = initial submitted design).
    pub iteration: usize,
    /// Human-readable description of the physical adjustment taken to produce this design.
    pub action: String,
    /// Whether this iteration satisfied all physics conservation laws and targets.
    pub passed: bool,
    /// Shaped dense RLVR reward (`-10_000..=+10_000` bps).
    pub score_bps: i32,
    /// Complete physics evaluation at this iteration.
    pub evaluation: MarcellusDesignEvaluation,
    /// Circuit specification at this iteration.
    pub design: CircuitDesignSpec,
}

/// Complete trajectory produced by [`refine_circuit_design`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CircuitRefinementReport {
    /// Challenge or label evaluated.
    pub challenge_id: String,
    /// Whether refinement converged to a verified passing design within `max_iterations`.
    pub converged: bool,
    /// Initial RLVR score (bps).
    pub initial_score_bps: i32,
    /// Final RLVR score (bps).
    pub final_score_bps: i32,
    /// Ordered trajectory of refinement steps (`steps[0]` = initial, `steps.last()` = final).
    pub steps: Vec<RefinementStep>,
    /// Final refined circuit design ready for deployment or `marcellus::max` replay.
    pub final_design: CircuitDesignSpec,
}

/// Iteratively refines a [`CircuitDesignSpec`] toward `target` using exact analytical adjoint
/// sensitivities (`d(phi)/d(G_f)`, `d(I)/d(G_f)`, `d(P_ohmic)/d(G_f)`), damped
/// Levenberg-Marquardt steps in log-conductivity space, conductance-preserving cross-section
/// widening for current-density safety, and orthogonal Faraday magnetic-field synthesis.
pub fn refine_circuit_design(
    challenge_id: &str,
    initial: &CircuitDesignSpec,
    target: &CircuitTargetSpec,
    max_iterations: usize,
) -> Result<CircuitRefinementReport, String> {
    let max_iters = max_iterations.clamp(1, 16);
    let mut current = initial.clone();
    let mut steps = Vec::with_capacity(max_iters + 1);
    let mut next_action = String::from("initial submitted design");

    for iteration in 0..=max_iters {
        let eval = evaluate_circuit_against_targets(challenge_id, &current, target);
        let passed = eval.passed;
        let score_bps = eval.score_bps;
        steps.push(RefinementStep {
            iteration,
            action: next_action.clone(),
            passed,
            score_bps,
            evaluation: eval.clone(),
            design: current.clone(),
        });
        if passed || iteration == max_iters {
            break;
        }

        let Some(SolvedPhysicsState::MaxCircuit(solved)) = eval.solved else {
            return Err(format!(
                "cannot refine unsolvable circuit at iteration {iteration}: {}",
                eval.repair_hints.join("; ")
            ));
        };

        let mut actions = Vec::new();
        let mut candidate = current.clone();

        // 1. Align prescribed supply electrode potentials if mismatched.
        let mut aligned_electrodes = false;
        for &(e_idx, req_v) in &target.required_electrode_potentials_v {
            if let Some(slot) = candidate.electrode_potentials_v.get_mut(e_idx)
                && (*slot - req_v).abs() > 1e-6
            {
                *slot = req_v;
                aligned_electrodes = true;
            }
        }
        if aligned_electrodes {
            actions.push("aligned Dirichlet electrode boundary potentials".to_owned());
        }

        // 2. Faraday motional-EMF synthesis if net extracted electrical power falls short.
        if let Some(min_ext) = target.min_extracted_electrical_power_w {
            let extracted_w = -solved.boundary_electrical_power_w;
            if extracted_w < min_ext {
                let mut adjusted_b = false;
                let boost = if extracted_w <= 0.0 {
                    1.5
                } else {
                    (min_ext / extracted_w).sqrt().clamp(1.15, 2.0)
                };
                for (f_idx, face) in candidate.faces.iter_mut().enumerate() {
                    let n_hat = face.axis.unit_normal();
                    let u = if dot3(face.velocity_m_per_s, face.velocity_m_per_s) > 1e-12 {
                        face.velocity_m_per_s
                    } else {
                        // Pick a unit transverse velocity orthogonal to face normal.
                        match face.axis {
                            Axis3::X => [0.0, 2.0, 0.0],
                            Axis3::Y => [0.0, 0.0, 2.0],
                            Axis3::Z => [2.0, 0.0, 0.0],
                        }
                    };
                    face.velocity_m_per_s = u;
                    let b_dir = cross3(n_hat, u);
                    let b_norm = dot3(b_dir, b_dir).sqrt();
                    if b_norm > 1e-12 {
                        let cur_b_mag =
                            dot3(face.magnetic_induction_t, face.magnetic_induction_t).sqrt();
                        // Pick sign so (u x b_unit) . n_hat > 0 (drives current tail -> head).
                        let b_unit = [b_dir[0] / b_norm, b_dir[1] / b_norm, b_dir[2] / b_norm];
                        let test_emf = dot3(cross3(u, b_unit), n_hat);
                        let sign = if test_emf >= 0.0 { 1.0 } else { -1.0 };
                        let new_mag = (cur_b_mag.max(1.0) * boost).min(10.0);
                        face.magnetic_induction_t = [
                            sign * b_unit[0] * new_mag,
                            sign * b_unit[1] * new_mag,
                            sign * b_unit[2] * new_mag,
                        ];
                        adjusted_b = true;
                        let _ = f_idx;
                    }
                }
                if adjusted_b {
                    actions.push(
                        "aligned orthogonal magnetic induction B for Faraday motional EMF"
                            .to_owned(),
                    );
                }
            }
        }

        // 3. Conductance-preserving area widening for faces exceeding current density ceiling.
        if let Some(max_j) = target.max_current_density_a_per_m2 {
            let mut widened = 0usize;
            for (f_idx, sf) in solved.faces.iter().enumerate() {
                if sf.current_density_a_per_m2 > max_j {
                    let scale = (sf.current_density_a_per_m2 / (0.85 * max_j)).clamp(1.05, 100.0);
                    candidate.faces[f_idx].area_m2 *= scale;
                    // Scale conductivity inversely so conductance G = sigma * A / d is invariant.
                    candidate.faces[f_idx].conductivity_s_per_m /= scale;
                    widened += 1;
                }
            }
            if widened > 0 {
                actions.push(format!(
                    "widened {widened} face area(s) with conductance-preserving conductivity scaling"
                ));
            }
        }

        // 4. Damped Levenberg-Marquardt step in log-conductivity space using exact adjoint sensitivities.
        let active_solved = if candidate != current {
            solve_circuit_design(&candidate)?
        } else {
            solved.clone()
        };
        if let Some(lm_candidate) =
            levenberg_marquardt_log_conductivity_step(&candidate, &active_solved, target)
        {
            candidate = lm_candidate;
            actions.push("applied adjoint Levenberg-Marquardt log-conductivity step".to_owned());
        }

        if actions.is_empty() {
            break;
        }
        current = candidate;
        next_action = actions.join("; ");
    }

    let initial_score_bps = steps.first().map_or(-10_000, |s| s.score_bps);
    let final_score_bps = steps.last().map_or(-10_000, |s| s.score_bps);
    let converged = steps.last().is_some_and(|s| s.passed);
    let final_design = steps
        .last()
        .map_or_else(|| initial.clone(), |s| s.design.clone());

    Ok(CircuitRefinementReport {
        challenge_id: challenge_id.to_owned(),
        converged,
        initial_score_bps,
        final_score_bps,
        steps,
        final_design,
    })
}

fn levenberg_marquardt_log_conductivity_step(
    spec: &CircuitDesignSpec,
    solved: &SolvedCircuitState,
    target: &CircuitTargetSpec,
) -> Option<CircuitDesignSpec> {
    let n_faces = spec.faces.len();
    if n_faces == 0 {
        return None;
    }

    // Build scalar residual vector `r` and exact analytical Jacobian `J` w.r.t. theta_f = ln(sigma_f).
    // Since G_f = sigma_f * A_f / d_f, d(y)/d(theta_f) = G_f * d(y)/d(G_f).
    let mut residuals: Vec<f64> = Vec::new();
    let mut jac_rows: Vec<Vec<f64>> = Vec::new();

    // Helper: d(I_k)/d(G_f) from exact cell potential sensitivities.
    let d_face_current_d_g = |k: usize, f: usize| -> f64 {
        let face_k = &spec.faces[k];
        let g_k = solved.faces[k].conductance_s;
        let d_phi = &solved.faces[f].sensitivity.d_cell_potentials_v_per_s;
        let d_node = |n: CircuitNode| -> f64 {
            match n {
                CircuitNode::Cell(c) => d_phi[c],
                CircuitNode::Electrode(_) => 0.0,
            }
        };
        let direct = if k == f {
            let v_node = |n: CircuitNode| -> f64 {
                match n {
                    CircuitNode::Cell(c) => solved.cell_potentials_v[c],
                    CircuitNode::Electrode(e) => spec.electrode_potentials_v[e],
                }
            };
            v_node(face_k.tail) - v_node(face_k.head) + solved.faces[k].motional_emf_v
        } else {
            0.0
        };
        direct + g_k * (d_node(face_k.tail) - d_node(face_k.head))
    };

    for vt in &target.voltage_targets {
        if let Some(&v) = solved.cell_potentials_v.get(vt.cell_index) {
            let scale = vt.target_v.abs().max(1.0);
            residuals.push((v - vt.target_v) / scale);
            let mut row = vec![0.0f64; n_faces];
            for (f, sf) in solved.faces.iter().enumerate() {
                row[f] = sf.conductance_s * sf.sensitivity.d_cell_potentials_v_per_s[vt.cell_index]
                    / scale;
            }
            jac_rows.push(row);
        }
    }

    for ct in &target.current_targets {
        let scale = ct.target_a.abs().max(1.0);
        if let Some(e_idx) = ct.electrode_index
            && let Some(&i_e) = solved.electrode_currents_a.get(e_idx)
        {
            let target_signed = if ct.use_magnitude && i_e < 0.0 {
                -ct.target_a
            } else {
                ct.target_a
            };
            residuals.push((i_e - target_signed) / scale);
            let mut row = vec![0.0f64; n_faces];
            for (f, sf) in solved.faces.iter().enumerate() {
                let mut di_e_dg = 0.0;
                for (k, face_k) in spec.faces.iter().enumerate() {
                    if face_k.tail == CircuitNode::Electrode(e_idx) {
                        di_e_dg += d_face_current_d_g(k, f);
                    }
                    if face_k.head == CircuitNode::Electrode(e_idx) {
                        di_e_dg -= d_face_current_d_g(k, f);
                    }
                }
                row[f] = sf.conductance_s * di_e_dg / scale;
            }
            jac_rows.push(row);
        } else {
            let face_idx = ct.face_index.or_else(|| {
                ct.face_label.as_deref().and_then(|lbl| {
                    solved
                        .faces
                        .iter()
                        .position(|sf| sf.label.as_deref() == Some(lbl))
                })
            });
            if let Some(k) = face_idx
                && let Some(sf_k) = solved.faces.get(k)
            {
                let i_k = sf_k.current_a;
                let target_signed = if ct.use_magnitude && ct.target_a > 0.0 && i_k < 0.0 {
                    -ct.target_a
                } else {
                    ct.target_a
                };
                residuals.push((i_k - target_signed) / scale);
                let mut row = vec![0.0f64; n_faces];
                for (f, sf) in solved.faces.iter().enumerate() {
                    row[f] = sf.conductance_s * d_face_current_d_g(k, f) / scale;
                }
                jac_rows.push(row);
            }
        }
    }

    if let Some(max_p) = target.max_ohmic_heat_w
        && solved.total_ohmic_heat_w > max_p
    {
        let aim = 0.92 * max_p;
        let scale = max_p.max(1.0);
        residuals.push((solved.total_ohmic_heat_w - aim) / scale);
        let mut row = vec![0.0f64; n_faces];
        for (f, sf) in solved.faces.iter().enumerate() {
            row[f] = sf.conductance_s * sf.sensitivity.d_ohmic_heat_w_per_s / scale;
        }
        jac_rows.push(row);
    }
    if let Some(min_p) = target.min_ohmic_heat_w
        && solved.total_ohmic_heat_w < min_p
    {
        let aim = 1.08 * min_p;
        let scale = min_p.max(1.0);
        residuals.push((solved.total_ohmic_heat_w - aim) / scale);
        let mut row = vec![0.0f64; n_faces];
        for (f, sf) in solved.faces.iter().enumerate() {
            row[f] = sf.conductance_s * sf.sensitivity.d_ohmic_heat_w_per_s / scale;
        }
        jac_rows.push(row);
    }

    if residuals.is_empty() {
        return None;
    }

    let current_loss: f64 = residuals.iter().map(|r| r * r).sum();
    if current_loss < 1e-18 {
        return None;
    }

    // Normal equations: (J^T J + lambda * I) delta_theta = -J^T r
    let lambda = 1e-3;
    let mut jtj = vec![vec![0.0f64; n_faces]; n_faces];
    let mut neg_jtr = vec![0.0f64; n_faces];
    for (row_idx, row) in jac_rows.iter().enumerate() {
        let r_val = residuals[row_idx];
        for i in 0..n_faces {
            neg_jtr[i] -= row[i] * r_val;
            for j in 0..n_faces {
                jtj[i][j] += row[i] * row[j];
            }
        }
    }
    for (i, row) in jtj.iter_mut().enumerate() {
        row[i] += lambda;
    }

    let delta_theta = solve_linear_system_pivoted(jtj, neg_jtr).ok()?;

    // Backtracking line search with trust-region clamping in log-conductivity space.
    let mut best: Option<(f64, CircuitDesignSpec)> = None;
    for alpha in [1.0, 0.5, 0.25, 0.1] {
        let mut trial = spec.clone();
        for (f, face) in trial.faces.iter_mut().enumerate() {
            let step = (alpha * delta_theta[f]).clamp(-1.2, 1.2);
            let new_sigma = (face.conductivity_s_per_m * step.exp()).clamp(1e-6, 1e6);
            face.conductivity_s_per_m = new_sigma;
        }
        if let Ok(trial_solved) = solve_circuit_design(&trial) {
            let loss = evaluate_scalar_loss(&trial, &trial_solved, target);
            if loss < current_loss * 0.999 && best.as_ref().is_none_or(|(best_l, _)| loss < *best_l)
            {
                best = Some((loss, trial));
            }
        }
    }

    best.map(|(_, design)| design)
}

fn evaluate_scalar_loss(
    spec: &CircuitDesignSpec,
    solved: &SolvedCircuitState,
    target: &CircuitTargetSpec,
) -> f64 {
    let mut loss = 0.0;
    for vt in &target.voltage_targets {
        if let Some(&v) = solved.cell_potentials_v.get(vt.cell_index) {
            let r = (v - vt.target_v) / vt.target_v.abs().max(1.0);
            loss += r * r;
        }
    }
    for ct in &target.current_targets {
        let scale = ct.target_a.abs().max(1.0);
        let measured = if let Some(e_idx) = ct.electrode_index {
            solved.electrode_currents_a.get(e_idx).copied()
        } else if let Some(f_idx) = ct.face_index {
            solved.faces.get(f_idx).map(|f| f.current_a)
        } else if let Some(lbl) = &ct.face_label {
            solved
                .faces
                .iter()
                .find(|f| f.label.as_deref() == Some(lbl.as_str()))
                .map(|f| f.current_a)
        } else {
            None
        };
        if let Some(m) = measured {
            let val = if ct.use_magnitude { m.abs() } else { m };
            let r = (val - ct.target_a) / scale;
            loss += r * r;
        }
    }
    if let Some(max_p) = target.max_ohmic_heat_w
        && solved.total_ohmic_heat_w > max_p
    {
        let r = (solved.total_ohmic_heat_w - 0.92 * max_p) / max_p.max(1.0);
        loss += r * r;
    }
    if let Some(min_p) = target.min_ohmic_heat_w
        && solved.total_ohmic_heat_w < min_p
    {
        let r = (solved.total_ohmic_heat_w - 1.08 * min_p) / min_p.max(1.0);
        loss += r * r;
    }
    let _ = spec;
    loss
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn all_builtin_reference_designs_pass_and_baselines_yield_shaped_partial_rewards() {
        for ch in builtin_challenges() {
            let ref_eval = evaluate_design_against_challenge(&ch, &ch.reference_design);
            assert!(
                ref_eval.passed,
                "reference design for `{}` failed: {:?}",
                ch.challenge_id, ref_eval.checks
            );
            assert_eq!(ref_eval.score_bps, 10_000);
            assert!(ref_eval.repair_hints.is_empty());

            let base_eval = evaluate_design_against_challenge(&ch, &ch.baseline_design);
            assert!(
                !base_eval.passed,
                "baseline design for `{}` unexpectedly passed",
                ch.challenge_id
            );
            assert!(
                base_eval.score_bps < ref_eval.score_bps,
                "baseline ({}) must score strictly below reference (10000) for `{}`",
                base_eval.score_bps,
                ch.challenge_id
            );
            assert!(
                !base_eval.repair_hints.is_empty(),
                "baseline design for `{}` must produce actionable repair hints",
                ch.challenge_id
            );
        }
    }

    #[test]
    fn adjoint_refinement_converges_every_builtin_max_circuit_baseline_to_verified_pass() {
        for ch in builtin_challenges() {
            let (
                ChallengeTargets::MaxCircuit(target),
                MarcellusDesignSubmission::MaxCircuit(baseline),
            ) = (&ch.targets, &ch.baseline_design)
            else {
                continue;
            };
            let report = refine_circuit_design(&ch.challenge_id, baseline, target, 12).unwrap();
            assert!(
                report.converged,
                "refinement did not converge for `{}`: final checks = {:?}",
                ch.challenge_id,
                report.steps.last().map(|s| &s.evaluation.checks)
            );
            assert_eq!(report.final_score_bps, 10_000);
            assert!(report.final_score_bps > report.initial_score_bps);
        }
    }

    #[test]
    fn voltage_divider_and_wheatstone_and_faraday_satisfy_analytical_physics() {
        // 1. Voltage divider: V_cell = 4.0 V, P = 9.6 W, KCL & Tellegen defect < 1e-12.
        let vd = find_challenge("max-voltage-divider").unwrap();
        let eval = evaluate_design_against_challenge(&vd, &vd.reference_design);
        let Some(SolvedPhysicsState::MaxCircuit(st)) = eval.solved else {
            panic!("expected solved circuit");
        };
        assert!((st.cell_potentials_v[0] - 4.0).abs() < 1e-12);
        assert!((st.total_ohmic_heat_w - 9.6).abs() < 1e-12);
        assert!(st.ohmic_heat_bounds_w.0 <= st.total_ohmic_heat_w);
        assert!(st.ohmic_heat_bounds_w.1 >= st.total_ohmic_heat_w);
        assert!(st.max_kcl_residual_a < 1e-12);
        assert!(st.power_balance_defect_w < 1e-12);
        assert!(st.max_rust_snippet.contains("Circuit::new"));

        // 2. Faraday MHD generator extracts 9.0 W electrical power into the 3V load electrode.
        let fg = find_challenge("max-faraday-mhd-generator").unwrap();
        let fg_eval = evaluate_design_against_challenge(&fg, &fg.reference_design);
        let Some(SolvedPhysicsState::MaxCircuit(fg_st)) = fg_eval.solved else {
            panic!("expected solved generator");
        };
        assert!((-fg_st.boundary_electrical_power_w - 9.0).abs() < 1e-12);
        assert!((fg_st.motional_emf_power_w - 18.0).abs() < 1e-12);
        assert!(fg_st.power_balance_defect_w < 1e-12);

        // 3. Disconnected floating cell island fails cleanly naming cell [1].
        let floating = CircuitDesignSpec {
            name: None,
            cell_volumes_m3: vec![1.0, 1.0],
            electrode_potentials_v: vec![5.0, 0.0],
            cell_port_currents_a: Vec::new(),
            faces: vec![CircuitFaceSpec {
                label: None,
                tail: CircuitNode::Electrode(0),
                head: CircuitNode::Cell(0),
                axis: Axis3::X,
                distance_m: 1.0,
                area_m2: 1.0,
                conductivity_s_per_m: 1.0,
                velocity_m_per_s: [0.0; 3],
                magnetic_induction_t: [0.0; 3],
            }],
        };
        let err = solve_circuit_design(&floating).unwrap_err();
        assert!(err.contains("disconnected floating cell island(s) [1]"));
    }

    proptest! {
        #[test]
        fn random_wheatstone_networks_satisfy_kcl_tellegen_and_exact_adjoint_gradients(
            s0 in 0.05f64..5.0,
            s1 in 0.05f64..5.0,
            s2 in 0.05f64..5.0,
            s3 in 0.05f64..5.0,
            s4 in 0.05f64..5.0,
            v_hi in 1.0f64..24.0,
            by in -2.0f64..2.0,
        ) {
            let spec = CircuitDesignSpec {
                name: None,
                cell_volumes_m3: vec![1.0, 1.0],
                electrode_potentials_v: vec![v_hi, 0.0],
                cell_port_currents_a: Vec::new(),
                faces: vec![
                    CircuitFaceSpec {
                        label: None,
                        tail: CircuitNode::Electrode(0),
                        head: CircuitNode::Cell(0),
                        axis: Axis3::X,
                        distance_m: 1.0,
                        area_m2: 1.0,
                        conductivity_s_per_m: s0,
                        velocity_m_per_s: [0.0, 0.0, 1.0],
                        magnetic_induction_t: [0.0, by, 0.0],
                    },
                    CircuitFaceSpec {
                        label: None,
                        tail: CircuitNode::Cell(0),
                        head: CircuitNode::Electrode(1),
                        axis: Axis3::X,
                        distance_m: 1.0,
                        area_m2: 1.0,
                        conductivity_s_per_m: s1,
                        velocity_m_per_s: [0.0; 3],
                        magnetic_induction_t: [0.0; 3],
                    },
                    CircuitFaceSpec {
                        label: None,
                        tail: CircuitNode::Electrode(0),
                        head: CircuitNode::Cell(1),
                        axis: Axis3::Y,
                        distance_m: 1.0,
                        area_m2: 1.0,
                        conductivity_s_per_m: s2,
                        velocity_m_per_s: [0.0; 3],
                        magnetic_induction_t: [0.0; 3],
                    },
                    CircuitFaceSpec {
                        label: None,
                        tail: CircuitNode::Cell(1),
                        head: CircuitNode::Electrode(1),
                        axis: Axis3::Y,
                        distance_m: 1.0,
                        area_m2: 1.0,
                        conductivity_s_per_m: s3,
                        velocity_m_per_s: [0.0; 3],
                        magnetic_induction_t: [0.0; 3],
                    },
                    CircuitFaceSpec {
                        label: None,
                        tail: CircuitNode::Cell(0),
                        head: CircuitNode::Cell(1),
                        axis: Axis3::Z,
                        distance_m: 1.0,
                        area_m2: 1.0,
                        conductivity_s_per_m: s4,
                        velocity_m_per_s: [0.0; 3],
                        magnetic_induction_t: [0.0; 3],
                    },
                ],
            };
            let solved = solve_circuit_design(&spec).unwrap();
            prop_assert!(solved.max_kcl_residual_a < 1e-10);
            prop_assert!(solved.power_balance_defect_w < 1e-9);

            // Finite-difference cross-check of analytical adjoint sensitivities on face 0.
            let eps = 1e-6;
            let mut plus = spec.clone();
            plus.faces[0].conductivity_s_per_m += eps;
            let mut minus = spec.clone();
            minus.faces[0].conductivity_s_per_m -= eps;
            let sp = solve_circuit_design(&plus).unwrap();
            let sm = solve_circuit_design(&minus).unwrap();

            let fd_dv0 = (sp.cell_potentials_v[0] - sm.cell_potentials_v[0]) / (2.0 * eps);
            let adj_dv0 = solved.faces[0].sensitivity.d_cell_potentials_v_per_s[0];
            prop_assert!((fd_dv0 - adj_dv0).abs() <= 1e-5 * (1.0 + fd_dv0.abs()));

            let fd_dp = (sp.total_ohmic_heat_w - sm.total_ohmic_heat_w) / (2.0 * eps);
            let adj_dp = solved.faces[0].sensitivity.d_ohmic_heat_w_per_conductivity;
            prop_assert!((fd_dp - adj_dp).abs() <= 1e-4 * (1.0 + fd_dp.abs()));
        }

        #[test]
        fn navier_stable_steps_conserve_mass_and_preserve_tvd_and_mhd_matches_ha_squared(
            u in 0.2f64..3.0,
            diff in 0.0f64..0.1,
            b in 0.1f64..4.0,
            sigma in 0.5f64..8.0,
            mu in 0.05f64..1.0,
        ) {
            let dx = 0.5;
            let max_dt = 0.8 / (u / dx + 2.0 * diff / (dx * dx));
            let nav = solve_navier_transport(&NavierTransportDesignSpec {
                cells: 24,
                dx_m: dx,
                dt_s: max_dt,
                velocity_m_per_s: u,
                diffusivity_m2_per_s: diff,
                steps: 20,
                initial_pulse_mass_kg: 5.0,
            }).unwrap();
            prop_assert!(nav.mass_drift_kg < 1e-12);
            prop_assert!(nav.min_concentration >= -1e-12);
            prop_assert!(nav.tv_diminishing);

            let mhd = solve_mhd_channel(&MhdChannelDesignSpec {
                density_kg_per_m3: 2.0,
                viscosity_pa_s: mu,
                conductivity_s_per_m: sigma,
                magnetic_field_t: b,
                wavenumber_per_m: 1.0,
                domain_volume_m3: 1.0,
                initial_velocity_m_per_s: u,
                dt_s: 0.01,
                steps: 15,
            }).unwrap();
            prop_assert!(mhd.energy_ledger_defect_j < 1e-11);
            let expected_ratio = mhd.hartmann_number * mhd.hartmann_number;
            prop_assert!((mhd.ohmic_to_viscous_ratio - expected_ratio).abs() <= 1e-9 * (1.0 + expected_ratio));
        }
    }
}
