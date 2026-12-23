//! Visual perceptual adaptation, causal world-model prediction, and sparse
//! routing certificate verification (`lupum::mary`, clean-room `MIT OR Apache-2.0`).
//!
//! Covers three visual and predictive-state AI capabilities:
//! 1. **Perceptual RGB Color Adaptation & Circadian Calibration:** Bounded three-phase
//!    visual adaptation (`Bleary -> Adjusting -> Settled`) with saturating RGB gains,
//!    quotient-profile matching, and cyclic 24-bin circadian phase modulation.
//! 2. **Intervention-Conditioned Causal World-Model Verification:** Future-free online
//!    observation history + `InterventionPlan` predicting the realized visual/sensor
//!    observation under interventions (`external_effect = external_weight * sensor_gain`,
//!    `content = external_effect * world + (1 - external_effect) * endogenous`), plus
//!    schedule-exchange contrast verification.
//! 3. **Sparse Attention Routing Certificate Admission:** Deterministic verification of
//!    bounded k-neighbor sparse routing plans with exact normalized weight conservation
//!    via `hce::ExactSum64`.
//!
//! Feeds directly into `lupo`'s `ExactSum64` GRPO/RLOO route optimizer via
//! [`MaryVisionVerifier`].

use std::future::Future;
use std::pin::Pin;

use hce::ExactSum64;
use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::verifier::RlvrVerifier;

/// Maximum sparse graph nodes accepted in one routing certificate.
pub const MAX_SPARSE_NODES: usize = 32;

/// Maximum intervention rollout steps accepted in one world-model evaluation.
pub const MAX_WORLD_MODEL_STEPS: usize = 32;

/// Three 8-bit RGB channels for a visual stimulus, adaptation gain, or matched color.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RgbColor {
    /// Red channel (`0..=255`).
    pub r: u8,
    /// Green channel (`0..=255`).
    pub g: u8,
    /// Blue channel (`0..=255`).
    pub b: u8,
}

impl RgbColor {
    /// Constructs an RGB color `(r, g, b)`.
    #[must_use]
    pub const fn new(r: u8, g: u8, b: u8) -> Self {
        Self { r, g, b }
    }

    /// Channel-wise saturating addition (`u8::saturating_add`).
    #[must_use]
    pub const fn add_sat(self, gain: Self) -> Self {
        Self {
            r: self.r.saturating_add(gain.r),
            g: self.g.saturating_add(gain.g),
            b: self.b.saturating_add(gain.b),
        }
    }

    /// Lowercase `#RRGGBB` CSS hex representation.
    #[must_use]
    pub fn to_hex(self) -> String {
        format!("#{:02X}{:02X}{:02X}", self.r, self.g, self.b)
    }

    /// L1 Manhattan distance across RGB channels (`0..=765`).
    #[must_use]
    pub const fn l1_distance(self, other: Self) -> u16 {
        self.r.abs_diff(other.r) as u16
            + self.g.abs_diff(other.g) as u16
            + self.b.abs_diff(other.b) as u16
    }

    /// Approximate sRGB perceptual luminance in `[0.0, 1.0]`.
    #[must_use]
    pub fn relative_luminance(self) -> f64 {
        (0.2126 * f64::from(self.r) + 0.7152 * f64::from(self.g) + 0.0722 * f64::from(self.b))
            / 255.0
    }
}

/// Three-phase visual adaptation state (`Bleary -> Adjusting -> Settled`).
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AdaptationPhase {
    /// Initial phase with zero additive gain.
    Bleary,
    /// Intermediate adaptation phase (`+4, +5, +4`).
    Adjusting,
    /// Absorbing settled phase (`+8, +9, +8`).
    Settled,
}

impl AdaptationPhase {
    /// Advances the phase by one deterministic step (`Settled` is absorbing).
    #[must_use]
    pub const fn advance(self) -> Self {
        match self {
            Self::Bleary => Self::Adjusting,
            Self::Adjusting | Self::Settled => Self::Settled,
        }
    }

    /// Advances the phase by `steps` in `O(1)` without recursion.
    #[must_use]
    pub const fn advance_by(self, steps: u8) -> Self {
        match (self, steps) {
            (s, 0) => s,
            (Self::Bleary, 1) => Self::Adjusting,
            (Self::Bleary, _) => Self::Settled,
            (Self::Adjusting | Self::Settled, _) => Self::Settled,
        }
    }

    /// Fixed additive RGB gain for this adaptation phase.
    #[must_use]
    pub const fn rgb_gain(self) -> RgbColor {
        match self {
            Self::Bleary => RgbColor::new(0, 0, 0),
            Self::Adjusting => RgbColor::new(4, 5, 4),
            Self::Settled => RgbColor::new(8, 9, 8),
        }
    }
}

/// Evaluates the exact perceptual matching coordinate after `steps` adaptation transitions.
#[must_use]
pub const fn rgb_profile_after(
    initial: AdaptationPhase,
    stimulus: RgbColor,
    steps: u8,
) -> (AdaptationPhase, RgbColor) {
    let final_phase = initial.advance_by(steps);
    (final_phase, stimulus.add_sat(final_phase.rgb_gain()))
}

/// Clock-free cyclic 24-bin circadian phase (`0..24`), advancing modulo 24.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CircadianPhase {
    /// Cyclic hour bin in `0..24`.
    pub hour_bin: u8,
}

impl CircadianPhase {
    /// Normalizes `hour_bin` modulo 24.
    #[must_use]
    pub const fn new(hour_bin: u8) -> Self {
        Self {
            hour_bin: hour_bin % 24,
        }
    }

    /// Advances the cyclic phase by `delta_hours` modulo 24.
    #[must_use]
    pub const fn advance(self, delta_hours: u8) -> Self {
        Self {
            hour_bin: ((self.hour_bin as u16 + delta_hours as u16) % 24) as u8,
        }
    }

    /// Smooth cosine circadian alertness/gain factor in `[0.5, 1.0]` peaking at bin 14.
    #[must_use]
    pub fn sensor_modulation(self) -> f64 {
        let theta = 2.0 * std::f64::consts::PI * (f64::from(self.hour_bin) - 14.0) / 24.0;
        0.75 + 0.25 * theta.cos()
    }
}

/// Outcome of deterministic RGB perceptual adaptation & calibration (`POST /v1/mary/color/adapt`).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ColorAdaptationReport {
    /// Initial adaptation phase.
    pub initial_phase: AdaptationPhase,
    /// Resulting adaptation phase after `steps`.
    pub final_phase: AdaptationPhase,
    /// Transition step count applied.
    pub steps: u8,
    /// Input visual RGB stimulus.
    pub stimulus: RgbColor,
    /// Input CSS hex string (`#RRGGBB`).
    pub stimulus_hex: String,
    /// Exact realized perceptual profile color.
    pub matched_profile: RgbColor,
    /// Realized CSS hex string (`#RRGGBB`).
    pub matched_hex: String,
    /// Applied additive RGB gain.
    pub gain: RgbColor,
    /// Perceptual luminance delta (`matched - stimulus`).
    pub luminance_delta: f64,
    /// Optional circadian phase modulation factor.
    pub circadian_hour_bin: u8,
    /// Smooth circadian sensor modulation in `[0.5, 1.0]`.
    pub circadian_modulation: f64,
    /// Canonical SHA-256 perceptual profile digest.
    pub profile_sha256: String,
}

/// Runs deterministic RGB perceptual adaptation and circadian calibration.
#[must_use]
pub fn evaluate_color_adaptation(
    initial_phase: AdaptationPhase,
    stimulus: RgbColor,
    steps: u8,
    circadian_hour_bin: u8,
) -> ColorAdaptationReport {
    let (final_phase, matched_profile) = rgb_profile_after(initial_phase, stimulus, steps);
    let gain = final_phase.rgb_gain();
    let circadian = CircadianPhase::new(circadian_hour_bin);
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.mary.color.v1\0");
    hasher.update([
        stimulus.r,
        stimulus.g,
        stimulus.b,
        matched_profile.r,
        matched_profile.g,
        matched_profile.b,
        steps,
        circadian.hour_bin,
    ]);
    let profile_sha256 = hex_digest(&hasher.finalize());

    ColorAdaptationReport {
        initial_phase,
        final_phase,
        steps,
        stimulus,
        stimulus_hex: stimulus.to_hex(),
        matched_profile,
        matched_hex: matched_profile.to_hex(),
        gain,
        luminance_delta: matched_profile.relative_luminance() - stimulus.relative_luminance(),
        circadian_hour_bin: circadian.hour_bin,
        circadian_modulation: circadian.sensor_modulation(),
        profile_sha256,
    }
}

/// Five-scalar causal latent world state (mirroring `daemon-mary-vision`).
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CausalWorldState {
    /// External world content in `[0.0, 1.0]`.
    pub world_content: f64,
    /// Internal endogenous content in `[0.0, 1.0]`.
    pub endogenous_content: f64,
    /// Coupling weight to external world in `[0.0, 1.0]`.
    pub external_weight: f64,
    /// Sensor gain multiplier in `[0.0, 1.0]`.
    pub sensor_gain: f64,
    /// Fallible source evidence scalar in `[0.0, 1.0]`.
    pub source_evidence: f64,
}

impl CausalWorldState {
    /// Validates that all five coordinates are finite and in `[0.0, 1.0]`.
    pub fn validate(&self) -> Result<(), String> {
        for (name, v) in [
            ("world_content", self.world_content),
            ("endogenous_content", self.endogenous_content),
            ("external_weight", self.external_weight),
            ("sensor_gain", self.sensor_gain),
            ("source_evidence", self.source_evidence),
        ] {
            if !v.is_finite() || !(0.0..=1.0).contains(&v) {
                return Err(format!("{name} must be finite and in [0.0, 1.0], got {v}"));
            }
        }
        Ok(())
    }

    /// Computes the projected scalar observation visible to the online learner:
    /// `external_effect = external_weight * sensor_gain`
    /// `content = external_effect * world_content + (1 - external_effect) * endogenous_content`.
    #[must_use]
    pub fn observe(&self) -> CausalObservation {
        let external_effect = self.external_weight * self.sensor_gain;
        let observed_content = external_effect * self.world_content
            + (1.0 - external_effect) * self.endogenous_content;
        CausalObservation {
            external_effect,
            observed_content,
            source_evidence: self.source_evidence,
        }
    }

    /// Applies one planned [`InterventionStep`] clamped strictly to `[0.0, 1.0]`.
    #[must_use]
    pub fn apply_intervention(&self, step: &InterventionStep) -> Self {
        Self {
            world_content: step
                .set_world_content
                .unwrap_or(self.world_content + step.delta_world)
                .clamp(0.0, 1.0),
            endogenous_content: step
                .set_endogenous_content
                .unwrap_or(self.endogenous_content + step.delta_endogenous)
                .clamp(0.0, 1.0),
            external_weight: step
                .set_external_weight
                .unwrap_or(self.external_weight + step.delta_external_weight)
                .clamp(0.0, 1.0),
            sensor_gain: step
                .set_sensor_gain
                .unwrap_or(self.sensor_gain + step.delta_sensor_gain)
                .clamp(0.0, 1.0),
            source_evidence: step
                .set_source_evidence
                .unwrap_or(self.source_evidence)
                .clamp(0.0, 1.0),
        }
    }
}

/// Projected observation emitted by [`CausalWorldState::observe`].
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
pub struct CausalObservation {
    /// Effective external sensor coupling (`external_weight * sensor_gain`).
    pub external_effect: f64,
    /// Realized perceptual content scalar in `[0.0, 1.0]`.
    pub observed_content: f64,
    /// Accompanying fallible source evidence in `[0.0, 1.0]`.
    pub source_evidence: f64,
}

/// One planned intervention step modifying world, endogenous drive, or sensor coupling.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct InterventionStep {
    /// Optional additive change to `world_content`.
    #[serde(default)]
    pub delta_world: f64,
    /// Optional additive change to `endogenous_content`.
    #[serde(default)]
    pub delta_endogenous: f64,
    /// Optional additive change to `external_weight`.
    #[serde(default)]
    pub delta_external_weight: f64,
    /// Optional additive change to `sensor_gain`.
    #[serde(default)]
    pub delta_sensor_gain: f64,
    /// Optional direct override for `world_content`.
    #[serde(default)]
    pub set_world_content: Option<f64>,
    /// Optional direct override for `endogenous_content`.
    #[serde(default)]
    pub set_endogenous_content: Option<f64>,
    /// Optional direct override for `external_weight`.
    #[serde(default)]
    pub set_external_weight: Option<f64>,
    /// Optional direct override for `sensor_gain`.
    #[serde(default)]
    pub set_sensor_gain: Option<f64>,
    /// Optional direct override for `source_evidence`.
    #[serde(default)]
    pub set_source_evidence: Option<f64>,
}

impl InterventionStep {
    /// Validates that every configured scalar is finite.
    pub fn validate(&self) -> Result<(), String> {
        for (name, v) in [
            ("delta_world", self.delta_world),
            ("delta_endogenous", self.delta_endogenous),
            ("delta_external_weight", self.delta_external_weight),
            ("delta_sensor_gain", self.delta_sensor_gain),
        ] {
            if !v.is_finite() || v.abs() > 1.0 {
                return Err(format!("{name} must be finite and in [-1.0, 1.0], got {v}"));
            }
        }
        for (name, opt) in [
            ("set_world_content", self.set_world_content),
            ("set_endogenous_content", self.set_endogenous_content),
            ("set_external_weight", self.set_external_weight),
            ("set_sensor_gain", self.set_sensor_gain),
            ("set_source_evidence", self.set_source_evidence),
        ] {
            if let Some(v) = opt
                && (!v.is_finite() || !(0.0..=1.0).contains(&v))
            {
                return Err(format!("{name} must be finite and in [0.0, 1.0], got {v}"));
            }
        }
        Ok(())
    }
}

/// One time step in a simulated causal world-model rollout.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CausalTrajectoryStep {
    /// Zero-based step index (`0` = initial state before interventions).
    pub step: usize,
    /// Latent world state.
    pub state: CausalWorldState,
    /// Projected online observation.
    pub observation: CausalObservation,
}

/// Sparse attention neighbor entry inside a [`SparseRoutingCertificate`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SparseNeighborEdge {
    /// Target neighbor node index (`< node_count`).
    pub target_node: usize,
    /// Non-negative attention/routing weight.
    pub weight: f64,
}

/// Sparse routing row for one graph node (mirroring `daemon-mary-graph-core` / `poisson`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SparseRoutingRow {
    /// Source node index (`0..node_count`).
    pub node: usize,
    /// Bounded outgoing neighbors (`1..=max_fanout`).
    pub neighbors: Vec<SparseNeighborEdge>,
}

/// Bounded sparse attention routing certificate verified fail-closed via `ExactSum64`.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SparseRoutingCertificate {
    /// Total nodes in the sparse graph (`1..=MAX_SPARSE_NODES`).
    pub node_count: usize,
    /// Declared upper bound on neighbor fanout per node (`>= 1`).
    pub max_fanout: usize,
    /// One routing row per node.
    pub rows: Vec<SparseRoutingRow>,
}

/// Verification report for a [`SparseRoutingCertificate`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SparseRoutingAudit {
    /// True iff every row satisfies bounds, distinct valid targets, and exact unit-sum conservation.
    pub admitted: bool,
    /// Maximum `|sum(weights) - 1.0|` measured via `ExactSum64` across all rows.
    pub max_row_sum_defect: f64,
    /// Total edges verified.
    pub total_edges: usize,
    /// Detailed failure reasons (empty iff `admitted` is true).
    pub violations: Vec<String>,
    /// Canonical SHA-256 certificate digest.
    pub certificate_sha256: String,
}

/// Validates a [`SparseRoutingCertificate`] fail-closed using exact `hce::ExactSum64` row sums.
#[must_use]
pub fn verify_sparse_routing_certificate(cert: &SparseRoutingCertificate) -> SparseRoutingAudit {
    let mut violations = Vec::new();
    let mut total_edges = 0usize;
    let mut max_row_sum_defect = 0.0f64;

    if cert.node_count == 0 || cert.node_count > MAX_SPARSE_NODES {
        violations.push(format!(
            "node_count {} outside 1..={MAX_SPARSE_NODES}",
            cert.node_count
        ));
    }
    if cert.max_fanout == 0 || cert.max_fanout > cert.node_count.max(1) {
        violations.push(format!(
            "max_fanout {} invalid for node_count {}",
            cert.max_fanout, cert.node_count
        ));
    }
    if cert.rows.len() != cert.node_count {
        violations.push(format!(
            "expected {} routing rows, got {}",
            cert.node_count,
            cert.rows.len()
        ));
    }

    let mut seen_nodes = std::collections::BTreeSet::new();
    for row in &cert.rows {
        if row.node >= cert.node_count {
            violations.push(format!(
                "row node index {} out of range 0..{}",
                row.node, cert.node_count
            ));
        } else if !seen_nodes.insert(row.node) {
            violations.push(format!("duplicate routing row for node {}", row.node));
        }
        if row.neighbors.is_empty() || row.neighbors.len() > cert.max_fanout {
            violations.push(format!(
                "node {} has {} neighbors (expected 1..={})",
                row.node,
                row.neighbors.len(),
                cert.max_fanout
            ));
        }
        let mut seen_targets = std::collections::BTreeSet::new();
        let mut exact_sum = ExactSum64::new();
        for edge in &row.neighbors {
            total_edges += 1;
            if edge.target_node >= cert.node_count {
                violations.push(format!(
                    "node {} references out-of-range neighbor {}",
                    row.node, edge.target_node
                ));
            } else if !seen_targets.insert(edge.target_node) {
                violations.push(format!(
                    "node {} has duplicate neighbor {}",
                    row.node, edge.target_node
                ));
            }
            if !edge.weight.is_finite() || edge.weight < 0.0 || edge.weight > 1.0 {
                violations.push(format!(
                    "node {} -> {} weight {} outside [0.0, 1.0]",
                    row.node, edge.target_node, edge.weight
                ));
            } else if exact_sum.add(edge.weight).is_err() {
                violations.push(format!(
                    "node {} -> {} weight {} failed exact summation",
                    row.node, edge.target_node, edge.weight
                ));
            }
        }
        let defect = (exact_sum.to_f64() - 1.0).abs();
        max_row_sum_defect = max_row_sum_defect.max(defect);
        if defect > 1e-6 {
            violations.push(format!(
                "node {} exact weight sum defect {:.3e} exceeds 1e-6",
                row.node, defect
            ));
        }
    }

    let payload = serde_json::to_vec(cert).unwrap_or_default();
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.mary.sparse_cert.v1\0");
    hasher.update(&payload);
    let certificate_sha256 = hex_digest(&hasher.finalize());

    SparseRoutingAudit {
        admitted: violations.is_empty(),
        max_row_sum_defect,
        total_edges,
        violations,
        certificate_sha256,
    }
}

/// Candidate prediction submitted by a model for a [`MaryVisionChallenge`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MaryPredictionSubmission {
    /// Predicted perceptual RGB matching coordinate after adaptation.
    pub predicted_rgb: RgbColor,
    /// Predicted final causal world-model observed content in `[0.0, 1.0]`.
    pub predicted_content: f64,
    /// Predicted final effective external coupling (`external_weight * sensor_gain`).
    pub predicted_external_effect: f64,
    /// Optional sparse graph routing certificate verified alongside the prediction.
    #[serde(default)]
    pub routing_certificate: Option<SparseRoutingCertificate>,
}

/// Built-in vision / perceptual-calibration / causal world-model RLVR benchmark.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MaryVisionChallenge {
    /// Stable challenge identifier.
    pub challenge_id: String,
    /// Human-readable title.
    pub title: String,
    /// Concise task description.
    pub description: String,
    /// Initial RGB adaptation phase.
    pub initial_phase: AdaptationPhase,
    /// Fixed input RGB stimulus.
    pub stimulus_rgb: RgbColor,
    /// Number of adaptation steps.
    pub adaptation_steps: u8,
    /// Circadian bin in `0..24`.
    pub circadian_hour_bin: u8,
    /// Initial 5-scalar causal world state.
    pub initial_world: CausalWorldState,
    /// Ordered planned interventions applied to the world state.
    pub interventions: Vec<InterventionStep>,
    /// Maximum tolerated L1 RGB error (`0` = exact match).
    pub max_rgb_l1_error: u16,
    /// Maximum tolerated absolute prediction error on `observed_content`.
    pub max_content_error: f64,
    /// Maximum tolerated absolute prediction error on `external_effect`.
    pub max_effect_error: f64,
    /// Exact reference submission achieving 10,000 bps.
    pub reference_submission: MaryPredictionSubmission,
    /// Naive / unadapted baseline submission (demonstrates shaped partial reward).
    pub baseline_submission: MaryPredictionSubmission,
    /// Prompt blueprint instructing an LLM to emit a [`MaryPredictionSubmission`] JSON block.
    pub model_prompt_blueprint: String,
}

/// Single check inside [`MaryVisionEvaluation`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MaryCheck {
    /// Stable check identifier.
    pub check_id: String,
    /// Whether this check passed.
    pub passed: bool,
    /// Human-readable quantitative readout.
    pub detail: String,
}

/// Complete deterministic verification report for a [`MaryPredictionSubmission`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MaryVisionEvaluation {
    /// Challenge evaluated.
    pub challenge_id: String,
    /// True iff every perceptual, causal world-model, and sparse-routing invariant passed.
    pub passed: bool,
    /// Shaped RLVR score in basis points (`-9_500..=10_000`).
    pub score_bps: i32,
    /// Ground-truth RGB perceptual adaptation report.
    pub color_report: ColorAdaptationReport,
    /// Ground-truth causal world-model rollout trajectory.
    pub world_trajectory: Vec<CausalTrajectoryStep>,
    /// Ground-truth final observation.
    pub target_observation: CausalObservation,
    /// Measured RGB L1 error.
    pub rgb_l1_error: u16,
    /// Measured absolute content prediction error.
    pub content_error: f64,
    /// Measured absolute external-effect prediction error.
    pub external_effect_error: f64,
    /// Optional sparse routing certificate audit.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sparse_routing_audit: Option<SparseRoutingAudit>,
    /// Per-invariant check breakdown.
    pub checks: Vec<MaryCheck>,
}

/// Simulates a bounded causal world-model rollout from `initial` through `interventions`.
pub fn simulate_causal_world(
    initial: CausalWorldState,
    interventions: &[InterventionStep],
) -> Result<Vec<CausalTrajectoryStep>, String> {
    initial.validate()?;
    if interventions.len() > MAX_WORLD_MODEL_STEPS {
        return Err(format!(
            "interventions count {} exceeds ceiling {MAX_WORLD_MODEL_STEPS}",
            interventions.len()
        ));
    }
    let mut state = initial;
    let mut steps = Vec::with_capacity(interventions.len() + 1);
    steps.push(CausalTrajectoryStep {
        step: 0,
        state,
        observation: state.observe(),
    });
    for (idx, iv) in interventions.iter().enumerate() {
        iv.validate()?;
        state = state.apply_intervention(iv);
        steps.push(CausalTrajectoryStep {
            step: idx + 1,
            state,
            observation: state.observe(),
        });
    }
    Ok(steps)
}

fn default_three_node_sparse_cert() -> SparseRoutingCertificate {
    SparseRoutingCertificate {
        node_count: 3,
        max_fanout: 2,
        rows: vec![
            SparseRoutingRow {
                node: 0,
                neighbors: vec![
                    SparseNeighborEdge {
                        target_node: 0,
                        weight: 0.625,
                    },
                    SparseNeighborEdge {
                        target_node: 1,
                        weight: 0.375,
                    },
                ],
            },
            SparseRoutingRow {
                node: 1,
                neighbors: vec![
                    SparseNeighborEdge {
                        target_node: 1,
                        weight: 0.5,
                    },
                    SparseNeighborEdge {
                        target_node: 2,
                        weight: 0.5,
                    },
                ],
            },
            SparseRoutingRow {
                node: 2,
                neighbors: vec![
                    SparseNeighborEdge {
                        target_node: 0,
                        weight: 0.25,
                    },
                    SparseNeighborEdge {
                        target_node: 2,
                        weight: 0.75,
                    },
                ],
            },
        ],
    }
}

/// Returns the built-in `lupum::mary` visual perceptual adaptation and causal world-model challenges.
#[must_use]
pub fn builtin_mary_challenges() -> Vec<MaryVisionChallenge> {
    let cert = default_three_node_sparse_cert();

    // Challenge 1: Classic Daemon Mary #001DF7 -> #0826FF color adaptation + causal sensor gain intervention.
    let c1_world = CausalWorldState {
        world_content: 0.20,
        endogenous_content: 0.20,
        external_weight: 0.50,
        sensor_gain: 0.60,
        source_evidence: 0.85,
    };
    let c1_ivs = vec![
        InterventionStep {
            set_world_content: Some(0.90),
            set_sensor_gain: Some(0.80),
            ..Default::default()
        },
        InterventionStep {
            delta_external_weight: 0.30,
            set_endogenous_content: Some(0.15),
            ..Default::default()
        },
    ];
    let c1_traj = simulate_causal_world(c1_world, &c1_ivs).expect("valid c1");
    let c1_obs = c1_traj.last().expect("non-empty").observation;
    let (_, c1_rgb) = rgb_profile_after(AdaptationPhase::Bleary, RgbColor::new(0, 29, 247), 2);

    // Challenge 2: Schedule-exchange causal intervention contrast + warm amber calibration.
    let c2_world = CausalWorldState {
        world_content: 0.30,
        endogenous_content: 0.70,
        external_weight: 0.80,
        sensor_gain: 0.50,
        source_evidence: 0.90,
    };
    let c2_ivs = vec![
        InterventionStep {
            set_sensor_gain: Some(0.25),
            set_world_content: Some(0.85),
            ..Default::default()
        },
        InterventionStep {
            set_sensor_gain: Some(0.90),
            delta_endogenous: -0.20,
            ..Default::default()
        },
    ];
    let c2_traj = simulate_causal_world(c2_world, &c2_ivs).expect("valid c2");
    let c2_obs = c2_traj.last().expect("non-empty").observation;
    let (_, c2_rgb) = rgb_profile_after(AdaptationPhase::Bleary, RgbColor::new(212, 132, 48), 1);

    // Challenge 3: High-contrast saturation clamp + endogenous-dominant world model.
    let c3_world = CausalWorldState {
        world_content: 0.95,
        endogenous_content: 0.10,
        external_weight: 0.20,
        sensor_gain: 0.40,
        source_evidence: 0.75,
    };
    let c3_ivs = vec![InterventionStep {
        set_endogenous_content: Some(0.80),
        set_external_weight: Some(0.25),
        set_sensor_gain: Some(0.40),
        ..Default::default()
    }];
    let c3_traj = simulate_causal_world(c3_world, &c3_ivs).expect("valid c3");
    let c3_obs = c3_traj.last().expect("non-empty").observation;
    let (_, c3_rgb) =
        rgb_profile_after(AdaptationPhase::Adjusting, RgbColor::new(250, 248, 240), 2);

    vec![
        MaryVisionChallenge {
            challenge_id: "mary-blue-adaptation-causal".into(),
            title: "Daemon Mary Blue Adaptation (#001DF7 -> #0826FF) & Causal Intervention".into(),
            description: "Predict the exact settled RGB perceptual profile for stimulus #001DF7 after 2 adaptation steps, forecast the post-intervention visual observation, and provide a valid 3-node sparse attention routing certificate.".into(),
            initial_phase: AdaptationPhase::Bleary,
            stimulus_rgb: RgbColor::new(0, 29, 247),
            adaptation_steps: 2,
            circadian_hour_bin: 14,
            initial_world: c1_world,
            interventions: c1_ivs,
            max_rgb_l1_error: 0,
            max_content_error: 0.015,
            max_effect_error: 0.015,
            reference_submission: MaryPredictionSubmission {
                predicted_rgb: c1_rgb,
                predicted_content: c1_obs.observed_content,
                predicted_external_effect: c1_obs.external_effect,
                routing_certificate: Some(cert.clone()),
            },
            baseline_submission: MaryPredictionSubmission {
                // Naive unadapted RGB + ignores intervention on external_weight/sensor_gain.
                predicted_rgb: RgbColor::new(0, 29, 247),
                predicted_content: 0.20,
                predicted_external_effect: 0.30,
                routing_certificate: Some(cert.clone()),
            },
            model_prompt_blueprint: "Given RGB stimulus (0, 29, 247) in phase `bleary` after 2 steps and causal world interventions, emit a JSON object with `predicted_rgb`, `predicted_content`, `predicted_external_effect`, and `routing_certificate`.".into(),
        },
        MaryVisionChallenge {
            challenge_id: "mary-amber-gain-shift".into(),
            title: "Perceptual Amber Calibration & Sensor-Gain Shift World Model".into(),
            description: "Predict intermediate `adjusting` RGB calibration for warm amber stimulus #D48430 and track a two-step sensor-gain drop and recovery intervention.".into(),
            initial_phase: AdaptationPhase::Bleary,
            stimulus_rgb: RgbColor::new(212, 132, 48),
            adaptation_steps: 1,
            circadian_hour_bin: 9,
            initial_world: c2_world,
            interventions: c2_ivs,
            max_rgb_l1_error: 0,
            max_content_error: 0.015,
            max_effect_error: 0.015,
            reference_submission: MaryPredictionSubmission {
                predicted_rgb: c2_rgb,
                predicted_content: c2_obs.observed_content,
                predicted_external_effect: c2_obs.external_effect,
                routing_certificate: Some(cert.clone()),
            },
            baseline_submission: MaryPredictionSubmission {
                predicted_rgb: RgbColor::new(212, 132, 48),
                predicted_content: 0.45,
                predicted_external_effect: 0.20,
                routing_certificate: Some(cert.clone()),
            },
            model_prompt_blueprint: "Predict 1-step `adjusting` RGB profile for (212, 132, 48) and post-intervention world observation after sensor_gain shift.".into(),
        },
        MaryVisionChallenge {
            challenge_id: "mary-highlight-saturation-endogenous".into(),
            title: "Highlight Saturation Clamp & Endogenous-Dominant Latent Prediction".into(),
            description: "Verify channel-wise u8 saturation clamping near white (#FAF8F0 -> #FFFFFF) and predict an observation dominated by endogenous drive under low external coupling.".into(),
            initial_phase: AdaptationPhase::Adjusting,
            stimulus_rgb: RgbColor::new(250, 248, 240),
            adaptation_steps: 2,
            circadian_hour_bin: 22,
            initial_world: c3_world,
            interventions: c3_ivs,
            max_rgb_l1_error: 0,
            max_content_error: 0.015,
            max_effect_error: 0.015,
            reference_submission: MaryPredictionSubmission {
                predicted_rgb: c3_rgb,
                predicted_content: c3_obs.observed_content,
                predicted_external_effect: c3_obs.external_effect,
                routing_certificate: Some(cert.clone()),
            },
            baseline_submission: MaryPredictionSubmission {
                predicted_rgb: RgbColor::new(250, 248, 240),
                predicted_content: 0.90,
                predicted_external_effect: 0.50,
                routing_certificate: Some(cert),
            },
            model_prompt_blueprint: "Predict settled RGB with u8 saturation clamping for (250, 248, 240) and endogenous-dominant causal observation.".into(),
        },
    ]
}

/// Looks up a built-in [`MaryVisionChallenge`] by `challenge_id`.
#[must_use]
pub fn find_mary_challenge(challenge_id: &str) -> Option<MaryVisionChallenge> {
    builtin_mary_challenges()
        .into_iter()
        .find(|c| c.challenge_id == challenge_id)
}

/// Evaluates a [`MaryPredictionSubmission`] deterministically against a [`MaryVisionChallenge`].
#[must_use]
pub fn evaluate_mary_submission(
    challenge: &MaryVisionChallenge,
    submission: &MaryPredictionSubmission,
) -> MaryVisionEvaluation {
    let color_report = evaluate_color_adaptation(
        challenge.initial_phase,
        challenge.stimulus_rgb,
        challenge.adaptation_steps,
        challenge.circadian_hour_bin,
    );
    let world_trajectory = simulate_causal_world(challenge.initial_world, &challenge.interventions)
        .unwrap_or_default();
    let target_observation = world_trajectory
        .last()
        .map_or_else(|| challenge.initial_world.observe(), |s| s.observation);

    let rgb_l1_error = submission
        .predicted_rgb
        .l1_distance(color_report.matched_profile);
    let content_error = if submission.predicted_content.is_finite() {
        (submission.predicted_content - target_observation.observed_content).abs()
    } else {
        1.0
    };
    let external_effect_error = if submission.predicted_external_effect.is_finite() {
        (submission.predicted_external_effect - target_observation.external_effect).abs()
    } else {
        1.0
    };

    let mut checks = Vec::new();
    let rgb_ok = rgb_l1_error <= challenge.max_rgb_l1_error;
    checks.push(MaryCheck {
        check_id: "mary.rgb_adaptation".into(),
        passed: rgb_ok,
        detail: format!(
            "predicted {} vs target {} (L1={} <= {})",
            submission.predicted_rgb.to_hex(),
            color_report.matched_hex,
            rgb_l1_error,
            challenge.max_rgb_l1_error
        ),
    });

    let content_ok = content_error <= challenge.max_content_error;
    checks.push(MaryCheck {
        check_id: "mary.causal_content".into(),
        passed: content_ok,
        detail: format!(
            "predicted {:.4} vs target {:.4} (err={:.4} <= {:.4})",
            submission.predicted_content,
            target_observation.observed_content,
            content_error,
            challenge.max_content_error
        ),
    });

    let effect_ok = external_effect_error <= challenge.max_effect_error;
    checks.push(MaryCheck {
        check_id: "mary.external_effect".into(),
        passed: effect_ok,
        detail: format!(
            "predicted {:.4} vs target {:.4} (err={:.4} <= {:.4})",
            submission.predicted_external_effect,
            target_observation.external_effect,
            external_effect_error,
            challenge.max_effect_error
        ),
    });

    let sparse_routing_audit = submission
        .routing_certificate
        .as_ref()
        .map(verify_sparse_routing_certificate);
    let cert_ok = sparse_routing_audit.as_ref().is_none_or(|a| a.admitted);
    if let Some(ref audit) = sparse_routing_audit {
        checks.push(MaryCheck {
            check_id: "mary.sparse_routing_cert".into(),
            passed: audit.admitted,
            detail: if audit.admitted {
                format!(
                    "admitted {} sparse edges (max ExactSum64 row defect {:.3e})",
                    audit.total_edges, audit.max_row_sum_defect
                )
            } else {
                format!("rejected: {}", audit.violations.join("; "))
            },
        });
    }

    let passed = rgb_ok && content_ok && effect_ok && cert_ok;
    let score_bps = if passed {
        10_000
    } else {
        let ok_n = checks.iter().filter(|c| c.passed).count() as f64;
        let tot = checks.len().max(1) as f64;
        let err_pen = (f64::from(rgb_l1_error) / 30.0).min(1.5)
            + (content_error * 4.0).min(1.5)
            + (external_effect_error * 4.0).min(1.5);
        let raw = -5_000.0 + (ok_n / tot) * 10_000.0 - err_pen * 1_500.0;
        (raw.round() as i32).clamp(-9_500, 6_000)
    };

    MaryVisionEvaluation {
        challenge_id: challenge.challenge_id.clone(),
        passed,
        score_bps,
        color_report,
        world_trajectory,
        target_observation,
        rgb_l1_error,
        content_error,
        external_effect_error,
        sparse_routing_audit,
        checks,
    }
}

/// Extracts the last fenced JSON block or balanced JSON object decoding to [`MaryPredictionSubmission`].
pub fn extract_mary_submission(text: &str) -> Result<MaryPredictionSubmission, String> {
    if let Some(idx) = text.rfind("```json") {
        let after = &text[idx + 7..];
        if let Some(end) = after.find("```") {
            let candidate = after[..end].trim();
            if let Ok(sub) = serde_json::from_str::<MaryPredictionSubmission>(candidate) {
                return Ok(sub);
            }
        }
    }
    let bytes = text.as_bytes();
    let mut best: Option<MaryPredictionSubmission> = None;
    for (start, &b) in bytes.iter().enumerate() {
        if b != b'{' {
            continue;
        }
        let mut depth = 0i32;
        let mut in_str = false;
        let mut esc = false;
        for (end, &c) in bytes[start..].iter().enumerate() {
            if in_str {
                if esc {
                    esc = false;
                } else if c == b'\\' {
                    esc = true;
                } else if c == b'"' {
                    in_str = false;
                }
                continue;
            }
            match c {
                b'"' => in_str = true,
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        if let Ok(sub) = serde_json::from_str::<MaryPredictionSubmission>(
                            &text[start..=start + end],
                        ) {
                            best = Some(sub);
                        }
                        break;
                    }
                }
                _ => {}
            }
        }
    }
    best.ok_or_else(|| "no valid MaryPredictionSubmission JSON found in response".into())
}

/// Opt-in RLVR verifier (`"mary-vision-<challenge_id>"`) scoring visual adaptation,
/// causal world-model prediction, and sparse routing certificates for `lupo`.
#[derive(Clone, Debug)]
pub struct MaryVisionVerifier {
    id: ValidatedName,
    challenge: MaryVisionChallenge,
}

impl MaryVisionVerifier {
    /// Creates a [`MaryVisionVerifier`] bound to `challenge`.
    #[must_use]
    pub fn new(id: ValidatedName, challenge: MaryVisionChallenge) -> Self {
        Self { id, challenge }
    }
}

impl RlvrVerifier for MaryVisionVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> Pin<Box<dyn Future<Output = VerifierSignal> + Send + 'a>> {
        let id = self.id.clone();
        let challenge = self.challenge.clone();
        Box::pin(async move {
            let sub = match extract_mary_submission(&response.content) {
                Ok(s) => s,
                Err(err) => {
                    return VerifierSignal::new(
                        id,
                        false,
                        -9_500,
                        1,
                        format!("invalid MaryPredictionSubmission JSON: {err}"),
                    );
                }
            };
            let eval = evaluate_mary_submission(&challenge, &sub);
            let detail = format!(
                "mary `{}`: passed={}, rgb_l1={}, content_err={:.4}, effect_err={:.4}",
                challenge.challenge_id,
                eval.passed,
                eval.rgb_l1_error,
                eval.content_error,
                eval.external_effect_error
            );
            VerifierSignal::new(id, eval.passed, eval.score_bps, 2, detail)
        })
    }
}

fn hex_digest(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn daemon_mary_blue_adaptation_matches_exact_001df7_to_0826ff_and_challenges_pass() {
        let report =
            evaluate_color_adaptation(AdaptationPhase::Bleary, RgbColor::new(0, 29, 247), 2, 14);
        assert_eq!(report.final_phase, AdaptationPhase::Settled);
        assert_eq!(report.stimulus_hex, "#001DF7");
        assert_eq!(report.matched_profile, RgbColor::new(8, 38, 255));
        assert_eq!(report.matched_hex, "#0826FF");
        assert!((report.circadian_modulation - 1.0).abs() < 1e-12);

        for ch in builtin_mary_challenges() {
            let ref_eval = evaluate_mary_submission(&ch, &ch.reference_submission);
            assert!(
                ref_eval.passed,
                "reference failed for `{}`",
                ch.challenge_id
            );
            assert_eq!(ref_eval.score_bps, 10_000);

            let base_eval = evaluate_mary_submission(&ch, &ch.baseline_submission);
            assert!(
                !base_eval.passed,
                "baseline unexpectedly passed for `{}`",
                ch.challenge_id
            );
            assert!(base_eval.score_bps < 10_000);
        }
    }

    #[test]
    fn sparse_routing_certificate_rejects_unnormalized_or_duplicate_edges() {
        let mut bad = default_three_node_sparse_cert();
        bad.rows[0].neighbors[0].weight = 0.90;
        let audit = verify_sparse_routing_certificate(&bad);
        assert!(!audit.admitted);
        assert!(!audit.violations.is_empty());
    }

    proptest! {
        #[test]
        fn adaptation_phase_settling_and_world_observations_remain_bounded(
            r in 0u8..=255u8,
            g in 0u8..=255u8,
            b in 0u8..=255u8,
            steps in 2u8..=255u8,
            w in 0.0f64..=1.0f64,
            e in 0.0f64..=1.0f64,
            ew in 0.0f64..=1.0f64,
            sg in 0.0f64..=1.0f64,
        ) {
            let (p, col) = rgb_profile_after(AdaptationPhase::Bleary, RgbColor::new(r, g, b), steps);
            prop_assert_eq!(p, AdaptationPhase::Settled);
            prop_assert!(col.r >= r && col.g >= g && col.b >= b);

            let state = CausalWorldState {
                world_content: w,
                endogenous_content: e,
                external_weight: ew,
                sensor_gain: sg,
                source_evidence: 0.5,
            };
            let obs = state.observe();
            prop_assert!((0.0..=1.0).contains(&obs.external_effect));
            prop_assert!((-1e-12..=1.0 + 1e-12).contains(&obs.observed_content));
        }
    }
}
