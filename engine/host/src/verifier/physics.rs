//! Marcellus deterministic physics receipt RLVR verifier (`navier`, `max`, `mhd`).

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};

use super::{RlvrVerifier, VerifierFuture, extract_json_object};

/// Supported Marcellus physics solver environments for RLVR receipt verification.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PhysicsSolverKind {
    /// `navier`: conservative periodic transport, incompressible Stokes flow, and hybrid episodes.
    Navier,
    /// `max`: conservative electric currents, steady potential solves, and Ohmic heat certificates.
    Max,
    /// `mhd`: coupled quasi-static magnetohydrodynamics (Navier staggered Stokes + Max circuits + Hall CT).
    Mhd,
}

impl PhysicsSolverKind {
    /// Stable lowercase solver label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Navier => "navier",
            Self::Max => "max",
            Self::Mhd => "mhd",
        }
    }
}

/// Numerical acceptance tolerances enforced by [`MarcellusPhysicsVerifier`].
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PhysicsReceiptBounds {
    /// Maximum allowed absolute mass/amount conservation drift (`navier`).
    #[serde(default = "default_physics_tol")]
    pub max_mass_drift: f64,
    /// Maximum allowed incompressible velocity divergence residual (`navier`, `mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_divergence_residual: f64,
    /// Maximum allowed Stokes momentum residual (`mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_momentum_residual: f64,
    /// Maximum allowed steady-circuit current residual in amperes (`max`, `mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_current_residual_amperes: f64,
    /// Maximum allowed absolute energy/heat balance defect (`max` watts, `mhd` joules).
    #[serde(default = "default_physics_tol")]
    pub max_energy_balance_defect: f64,
}

const fn default_physics_tol() -> f64 {
    1e-6
}

impl Default for PhysicsReceiptBounds {
    fn default() -> Self {
        Self {
            max_mass_drift: default_physics_tol(),
            max_divergence_residual: default_physics_tol(),
            max_momentum_residual: default_physics_tol(),
            max_current_residual_amperes: default_physics_tol(),
            max_energy_balance_defect: default_physics_tol(),
        }
    }
}

impl PhysicsReceiptBounds {
    /// Validates that every configured tolerance is finite and non-negative.
    pub fn validate(&self) -> Result<(), &'static str> {
        let fields = [
            self.max_mass_drift,
            self.max_divergence_residual,
            self.max_momentum_residual,
            self.max_current_residual_amperes,
            self.max_energy_balance_defect,
        ];
        if fields.iter().all(|v| v.is_finite() && *v >= 0.0) {
            Ok(())
        } else {
            Err("physics verifier tolerances must be finite and >= 0.0")
        }
    }
}

/// Configuration for [`MarcellusPhysicsVerifier`].
#[derive(Clone, Debug)]
pub struct MarcellusPhysicsConfig {
    /// Validated verifier ID (for example `"marcellus-navier"`, `"marcellus-max"`, `"marcellus-mhd"`).
    pub id: ValidatedName,
    /// Required Marcellus solver family.
    pub solver: PhysicsSolverKind,
    /// Conservation and residual bounds checked against each step receipt.
    pub bounds: PhysicsReceiptBounds,
}

/// Structured simulation step receipt emitted by `navier`, `max`, or `mhd` RL environments.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MarcellusPhysicsReceipt {
    /// Solver family that generated this receipt.
    pub solver: PhysicsSolverKind,
    /// Whether the solver accepted the candidate action/step rather than refusing or cancelling.
    pub accepted: bool,
    /// Simulation timestep in seconds (must be finite and > 0 when present).
    #[serde(default)]
    pub dt_seconds: Option<f64>,
    /// Conservative transport mass/amount drift (`navier`).
    #[serde(default)]
    pub mass_drift: Option<f64>,
    /// Measured discrete velocity divergence residual (`navier`, `mhd`).
    #[serde(default)]
    pub divergence_residual: Option<f64>,
    /// Measured Stokes momentum residual (`mhd`).
    #[serde(default)]
    pub momentum_residual: Option<f64>,
    /// Measured circuit charge-continuity residual in amperes (`max`, `mhd`).
    #[serde(default)]
    pub current_residual_amperes: Option<f64>,
    /// Measured Ohmic dissipation (`max` watts or `mhd` joules, must be finite and >= 0).
    #[serde(default)]
    pub ohmic_heat: Option<f64>,
    /// Measured viscous dissipation (`navier` or `mhd`, must be finite and >= 0).
    #[serde(default)]
    pub viscous_loss: Option<f64>,
    /// Signed full-step energy or port-heat balance defect (`max` watts, `mhd` joules).
    #[serde(default)]
    pub energy_balance_defect: Option<f64>,
}

/// Deterministic RLVR verifier scoring `navier`, `max`, and `mhd` simulation receipts against
/// physical conservation, residual, and energy-ledger gates.
#[derive(Clone, Debug)]
pub struct MarcellusPhysicsVerifier {
    config: MarcellusPhysicsConfig,
}

impl MarcellusPhysicsVerifier {
    /// Validates tolerance bounds and constructs a [`MarcellusPhysicsVerifier`].
    pub fn new(config: MarcellusPhysicsConfig) -> Result<Self, &'static str> {
        config.bounds.validate()?;
        Ok(Self { config })
    }

    /// Evaluates a raw model or environment reply synchronously.
    pub fn evaluate_text(&self, content: &str) -> VerifierSignal {
        let Some(json_slice) = extract_json_object(content) else {
            return VerifierSignal::new(
                self.config.id.clone(),
                false,
                -10_000,
                1,
                "no marcellus physics receipt JSON object found",
            );
        };
        let receipt: MarcellusPhysicsReceipt = match serde_json::from_str(json_slice) {
            Ok(parsed) => parsed,
            Err(err) => {
                return VerifierSignal::new(
                    self.config.id.clone(),
                    false,
                    -10_000,
                    1,
                    format!("invalid physics receipt JSON: {err}"),
                );
            }
        };
        self.evaluate_receipt(&receipt)
    }

    /// Evaluates a parsed [`MarcellusPhysicsReceipt`] against the configured solver gates.
    pub fn evaluate_receipt(&self, r: &MarcellusPhysicsReceipt) -> VerifierSignal {
        let id = self.config.id.clone();
        if r.solver != self.config.solver {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                format!(
                    "solver mismatch: expected {}, got {}",
                    self.config.solver.as_str(),
                    r.solver.as_str()
                ),
            );
        }
        if !r.accepted {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                format!("{} step refused by solver", r.solver.as_str()),
            );
        }
        if let Some(dt) = r.dt_seconds
            && (!dt.is_finite() || dt <= 0.0)
        {
            return VerifierSignal::new(id, false, -10_000, 1, "dt_seconds must be finite and > 0");
        }
        if let Some(heat) = r.ohmic_heat
            && (!heat.is_finite() || heat < 0.0)
        {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                "ohmic_heat must be finite and >= 0",
            );
        }
        if let Some(visc) = r.viscous_loss
            && (!visc.is_finite() || visc < 0.0)
        {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                "viscous_loss must be finite and >= 0",
            );
        }

        let b = self.config.bounds;
        let check_bound = |name: &str, val: Option<f64>, max_abs: f64| -> Result<(), String> {
            let v = val.ok_or_else(|| format!("missing required field '{name}'"))?;
            if !v.is_finite() {
                return Err(format!("field '{name}' is non-finite"));
            }
            if v.abs() > max_abs {
                return Err(format!(
                    "field '{name}' |{v:.3e}| exceeds tolerance {max_abs:.3e}"
                ));
            }
            Ok(())
        };

        let gate_result = match self.config.solver {
            PhysicsSolverKind::Navier => check_bound("mass_drift", r.mass_drift, b.max_mass_drift)
                .and_then(|()| {
                    check_bound(
                        "divergence_residual",
                        r.divergence_residual,
                        b.max_divergence_residual,
                    )
                }),
            PhysicsSolverKind::Max => check_bound(
                "current_residual_amperes",
                r.current_residual_amperes,
                b.max_current_residual_amperes,
            )
            .and_then(|()| {
                if r.ohmic_heat.is_none() {
                    return Err("missing required field 'ohmic_heat'".to_owned());
                }
                check_bound(
                    "energy_balance_defect",
                    r.energy_balance_defect,
                    b.max_energy_balance_defect,
                )
            }),
            PhysicsSolverKind::Mhd => check_bound(
                "momentum_residual",
                r.momentum_residual,
                b.max_momentum_residual,
            )
            .and_then(|()| {
                check_bound(
                    "divergence_residual",
                    r.divergence_residual,
                    b.max_divergence_residual,
                )
            })
            .and_then(|()| {
                check_bound(
                    "current_residual_amperes",
                    r.current_residual_amperes,
                    b.max_current_residual_amperes,
                )
            })
            .and_then(|()| {
                if r.ohmic_heat.is_none() {
                    return Err("missing required field 'ohmic_heat'".to_owned());
                }
                if r.viscous_loss.is_none() {
                    return Err("missing required field 'viscous_loss'".to_owned());
                }
                check_bound(
                    "energy_balance_defect",
                    r.energy_balance_defect,
                    b.max_energy_balance_defect,
                )
            }),
        };

        match gate_result {
            Ok(()) => VerifierSignal::new(
                id,
                true,
                10_000,
                2,
                format!("{} physics conservation gates certified", r.solver.as_str()),
            ),
            Err(reason) => VerifierSignal::new(id, false, -10_000, 2, reason),
        }
    }
}

impl RlvrVerifier for MarcellusPhysicsVerifier {
    fn id(&self) -> &ValidatedName {
        &self.config.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let signal = self.evaluate_text(&response.content);
        Box::pin(async move { signal })
    }
}
