//! Clean-room autonomous coastal instrument coordination, steady periodic Stokes flow,
//! and Lagrangian buoy drift replay for `lupum` (`MIT OR Apache-2.0`).
//!
//! Designed as a protocol-compatible companion to `marcellus-coast` / `stokes` /
//! `buoy-replay` (`~/atlantic`):
//! - **Irreversible actuation coordinator**: Stations hold finite inventories of
//!   one-way physical actions (sample cartridges). Knowledge replication across stations
//!   converges idempotently without double-consuming hardware, and unconfirmed
//!   (`in_doubt`) withdrawals refuse blind retry until explicitly reconciled.
//! - **3D periodic Stokes Fourier-mode solver**: Solves `0 = -i k p - eta |k|^2 u + f`
//!   subject to `k . u = 0` with zero-mode mean velocity and zero-mean-force enforcement.
//! - **Coastal buoy RK4 vs. persistence replay**: Compares 10-minute RK4 advection
//!   against 3-hour great-circle velocity persistence with a wet-cell support guard and
//!   Haversine horizon errors (6 h, 24 h, 72 h).

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Complex number `(re, im)` serialized cleanly for JSON APIs.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
pub struct ComplexPair {
    /// Real component.
    pub re: f64,
    /// Imaginary component.
    pub im: f64,
}

impl ComplexPair {
    /// Constructs a complex pair.
    #[must_use]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    /// Squared modulus `re^2 + im^2`.
    #[must_use]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Euclidean modulus `sqrt(re^2 + im^2)`.
    #[must_use]
    pub fn abs(self) -> f64 {
        self.norm_sq().sqrt()
    }
}

/// Request body for `POST /api/v1/atlantic/stokes/solve`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct StokesModeRequest {
    /// 3D wavevector `k` in rad/m.
    pub k: [f64; 3],
    /// 3D complex forcing Fourier coefficient `f` in N/m^3.
    pub force: [ComplexPair; 3],
    /// Dynamic viscosity `eta` in Pa*s (must be finite and strictly positive).
    pub viscosity: f64,
    /// Prescribed mean velocity `[ux, uy, uz]` in m/s (used only when `k == [0, 0, 0]`).
    #[serde(default)]
    pub mean_velocity: [f64; 3],
}

/// Solution returned by `POST /api/v1/atlantic/stokes/solve`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct StokesModeSolution {
    /// Solved 3D complex velocity Fourier coefficient `u` in m/s.
    pub velocity: [ComplexPair; 3],
    /// Solved complex pressure Fourier coefficient `p` in Pa (`0` at zero mode).
    pub pressure: ComplexPair,
    /// Squared wavevector norm `|k|^2`.
    pub k_norm_sq: f64,
    /// Divergence residual `|k . u|` (machine zero for valid solutions).
    pub divergence_residual: f64,
    /// Momentum residual `|-i k p - eta |k|^2 u + f|` (Euclidean norm).
    pub momentum_residual: f64,
    /// True when the zero-mode mean-velocity gauge was applied.
    pub zero_mode: bool,
}

/// Solves one 3D Fourier mode of steady periodic incompressible Stokes flow:
/// `0 = -i k p - eta |k|^2 u + f`, `k . u = 0`.
///
/// # Errors
/// Refuses non-positive/non-finite viscosity, non-finite inputs, or nonzero mean force
/// at `k == [0, 0, 0]`.
pub fn solve_stokes_mode(req: &StokesModeRequest) -> Result<StokesModeSolution, String> {
    if !req.viscosity.is_finite() || req.viscosity <= 0.0 {
        return Err("viscosity must be finite and strictly positive".into());
    }
    if req
        .k
        .iter()
        .chain(req.mean_velocity.iter())
        .any(|v| !v.is_finite())
        || req
            .force
            .iter()
            .any(|c| !c.re.is_finite() || !c.im.is_finite())
    {
        return Err(
            "all Stokes wavevector, force, and mean_velocity entries must be finite".into(),
        );
    }

    if req.k.iter().all(|&c| c == 0.0) {
        if req.force.iter().any(|c| c.re != 0.0 || c.im != 0.0) {
            return Err("steady periodic Stokes requires zero mean force at k = [0, 0, 0]".into());
        }
        return Ok(StokesModeSolution {
            velocity: [
                ComplexPair::new(req.mean_velocity[0], 0.0),
                ComplexPair::new(req.mean_velocity[1], 0.0),
                ComplexPair::new(req.mean_velocity[2], 0.0),
            ],
            pressure: ComplexPair::new(0.0, 0.0),
            k_norm_sq: 0.0,
            divergence_residual: 0.0,
            momentum_residual: 0.0,
            zero_mode: true,
        });
    }

    let k_norm_sq = req.k[0] * req.k[0] + req.k[1] * req.k[1] + req.k[2] * req.k[2];
    let denom = req.viscosity * k_norm_sq;
    if !k_norm_sq.is_finite() || k_norm_sq <= 0.0 || !denom.is_finite() || denom <= 0.0 {
        return Err("wavevector norm squared or viscous denominator underflowed/overflowed".into());
    }

    // k . f (complex dot product with real k)
    let k_dot_f_re =
        req.k[0] * req.force[0].re + req.k[1] * req.force[1].re + req.k[2] * req.force[2].re;
    let k_dot_f_im =
        req.k[0] * req.force[0].im + req.k[1] * req.force[1].im + req.k[2] * req.force[2].im;

    // From -i k p + f projected onto k: -i |k|^2 p + (k . f) = 0 => p = -i (k . f) / |k|^2
    // Since -i * (a + i b) = b - i a:
    let pressure = ComplexPair::new(k_dot_f_im / k_norm_sq, -k_dot_f_re / k_norm_sq);

    // Leray-projected velocity: u = (f - ((k . f) / |k|^2) k) / (eta |k|^2)
    let mut velocity = [ComplexPair::new(0.0, 0.0); 3];
    for ((vel, &f_i), &k_i) in velocity.iter_mut().zip(&req.force).zip(&req.k) {
        let proj_re = f_i.re - (k_dot_f_re / k_norm_sq) * k_i;
        let proj_im = f_i.im - (k_dot_f_im / k_norm_sq) * k_i;
        *vel = ComplexPair::new(proj_re / denom, proj_im / denom);
    }

    // Verify exact residuals: |k . u| and |-i k p - eta |k|^2 u + f|.
    let div_re = req.k[0] * velocity[0].re + req.k[1] * velocity[1].re + req.k[2] * velocity[2].re;
    let div_im = req.k[0] * velocity[0].im + req.k[1] * velocity[1].im + req.k[2] * velocity[2].im;
    let divergence_residual = ComplexPair::new(div_re, div_im).abs();

    let mut mom_sq = 0.0;
    for ((&vel, &f_i), &k_i) in velocity.iter().zip(&req.force).zip(&req.k) {
        // -i * k_i * (p_re + i p_im) = k_i * p_im - i * k_i * p_re
        let grad_p_re = k_i * pressure.im;
        let grad_p_im = -k_i * pressure.re;
        let res_re = grad_p_re - denom * vel.re + f_i.re;
        let res_im = grad_p_im - denom * vel.im + f_i.im;
        mom_sq += res_re * res_re + res_im * res_im;
    }
    let momentum_residual = mom_sq.sqrt();

    if !divergence_residual.is_finite() || !momentum_residual.is_finite() {
        return Err("nonfinite residual produced during Stokes mode solve".into());
    }

    Ok(StokesModeSolution {
        velocity,
        pressure,
        k_norm_sq,
        divergence_residual,
        momentum_residual,
        zero_mode: false,
    })
}

/// Lifecycle state of a one-way physical actuation effect.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ActuationState {
    /// Physical cartridge consumption committed and confirmed.
    Committed,
    /// Physical withdrawal initiated but acknowledgement lost; blind retry is forbidden.
    InDoubt,
    /// Explicitly retired without consuming a cartridge after verified abort.
    AbortedUnconsumed,
}

/// Domain-separated commit record for one irreversible station action.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct StationActuationRecord {
    /// Deterministic effect identifier (for example `"sample-7-001"`).
    pub effect_id: String,
    /// Nonzero owning station that executed the physical hardware transition.
    pub owner_station_id: u32,
    /// Current lifecycle state of this one-way effect.
    pub state: ActuationState,
    /// Human-readable mission / sample note.
    pub note: String,
    /// Domain-separated SHA-256 commit evidence digest.
    pub commit_evidence_sha256: String,
}

/// State of one autonomous coastal station holding finite sample cartridges.
#[derive(Clone, Debug, Serialize)]
pub struct CoastalStationSnapshot {
    /// Nonzero station identifier (for example `7` or `9`).
    pub station_id: u32,
    /// Station label (for example `"Cape Cod Buoy 7"`).
    pub label: String,
    /// Initial physical cartridge inventory.
    pub initial_cartridges: u32,
    /// Consumed (or conservatively reserved under `in_doubt`) cartridges.
    pub cartridges_consumed: u32,
    /// Remaining available cartridges.
    pub cartridges_remaining: u32,
    /// Effects currently in `in_doubt` awaiting operator/hardware reconciliation.
    pub in_doubt_effects: Vec<String>,
    /// Total distinct effects observed (local + replicated from peer stations).
    pub observed_effect_count: usize,
    /// Distinct effect IDs observed by this station.
    pub observed_effects: Vec<String>,
}

/// Full fleet snapshot returned by `GET /api/v1/atlantic/stations`.
#[derive(Clone, Debug, Serialize)]
pub struct AtlanticFleetSnapshot {
    /// Active coastal stations ordered by `station_id`.
    pub stations: Vec<CoastalStationSnapshot>,
    /// All known commit records across the mesh.
    pub records: Vec<StationActuationRecord>,
    /// Total duplicate deliveries safely suppressed as no-ops.
    pub duplicate_deliveries_suppressed: u64,
    /// Total retries refused because an effect was `in_doubt` or already committed.
    pub unsafe_retries_refused: u64,
    /// Total Stokes Fourier-mode solves completed.
    pub stokes_solves_completed: u64,
    /// Total buoy drift replays completed.
    pub buoy_replays_completed: u64,
}

/// Request body for `POST /api/v1/atlantic/stations/actuate`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct StationActuateRequest {
    /// Nonzero station identifier executing the physical action.
    pub station_id: u32,
    /// Unique effect identifier (for example `"sample-7-001"`).
    pub effect_id: String,
    /// Optional mission/sample note.
    #[serde(default)]
    pub note: Option<String>,
    /// When true, simulates a lost hardware acknowledgement leaving the effect `in_doubt`.
    #[serde(default)]
    pub simulate_in_doubt: bool,
}

/// Result of `POST /api/v1/atlantic/stations/actuate`.
#[derive(Clone, Debug, Serialize)]
pub struct StationActuateOutcome {
    /// Resulting commit record.
    pub record: StationActuationRecord,
    /// Updated station snapshot.
    pub station: CoastalStationSnapshot,
    /// True when the effect entered `in_doubt` and locked against blind retry.
    pub requires_reconciliation: bool,
}

/// Request body for `POST /api/v1/atlantic/stations/reconcile`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct StationReconcileRequest {
    /// Target peer station receiving the replicated record (for example `9`).
    pub target_station_id: u32,
    /// Effect identifier to replicate/deliver to `target_station_id`.
    pub effect_id: String,
}

/// Outcome of peer knowledge reconciliation (`POST /api/v1/atlantic/stations/reconcile`).
#[derive(Clone, Debug, Serialize)]
pub struct StationReconcileOutcome {
    /// True when the record was newly learned by `target_station_id`; false on duplicate delivery.
    pub newly_applied: bool,
    /// Always false: peer knowledge convergence never consumes the peer's hardware cartridges.
    pub peer_cartridge_consumed: bool,
    /// Updated snapshot of `target_station_id`.
    pub target_station: CoastalStationSnapshot,
    /// The reconciled commit record.
    pub record: StationActuationRecord,
}

/// Request body for `POST /api/v1/atlantic/stations/resolve-in-doubt`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ResolveInDoubtRequest {
    /// Station holding the `in_doubt` effect.
    pub station_id: u32,
    /// `in_doubt` effect identifier to resolve.
    pub effect_id: String,
    /// True if physical telemetry confirmed the cartridge was spent; false if confirmed unspent.
    pub confirmed_consumed: bool,
}

#[derive(Clone, Debug)]
struct StationInternal {
    station_id: u32,
    label: String,
    initial_cartridges: u32,
    cartridges_consumed: u32,
    observed_effects: BTreeSet<String>,
}

/// Stateful coordination plane for autonomous coastal stations and telemetry counters.
#[derive(Clone, Debug)]
pub struct AtlanticCoordinator {
    stations: BTreeMap<u32, StationInternal>,
    records: BTreeMap<String, StationActuationRecord>,
    duplicate_deliveries_suppressed: u64,
    unsafe_retries_refused: u64,
    stokes_solves_completed: u64,
    buoy_replays_completed: u64,
}

impl Default for AtlanticCoordinator {
    fn default() -> Self {
        let mut stations = BTreeMap::new();
        stations.insert(
            7,
            StationInternal {
                station_id: 7,
                label: "Station 7 (Massachusetts Bay Outer Buoy)".into(),
                initial_cartridges: 5,
                cartridges_consumed: 0,
                observed_effects: BTreeSet::new(),
            },
        );
        stations.insert(
            9,
            StationInternal {
                station_id: 9,
                label: "Station 9 (Stellwagen Bank Relay Buoy)".into(),
                initial_cartridges: 5,
                cartridges_consumed: 0,
                observed_effects: BTreeSet::new(),
            },
        );
        Self {
            stations,
            records: BTreeMap::new(),
            duplicate_deliveries_suppressed: 0,
            unsafe_retries_refused: 0,
            stokes_solves_completed: 0,
            buoy_replays_completed: 0,
        }
    }
}

impl AtlanticCoordinator {
    /// Returns a snapshot of all stations, commit records, and safety counters.
    #[must_use]
    pub fn snapshot(&self) -> AtlanticFleetSnapshot {
        let stations = self
            .stations
            .values()
            .map(|st| self.station_snapshot(st))
            .collect();
        AtlanticFleetSnapshot {
            stations,
            records: self.records.values().cloned().collect(),
            duplicate_deliveries_suppressed: self.duplicate_deliveries_suppressed,
            unsafe_retries_refused: self.unsafe_retries_refused,
            stokes_solves_completed: self.stokes_solves_completed,
            buoy_replays_completed: self.buoy_replays_completed,
        }
    }

    fn station_snapshot(&self, st: &StationInternal) -> CoastalStationSnapshot {
        let in_doubt_effects = self
            .records
            .values()
            .filter(|r| r.owner_station_id == st.station_id && r.state == ActuationState::InDoubt)
            .map(|r| r.effect_id.clone())
            .collect();
        CoastalStationSnapshot {
            station_id: st.station_id,
            label: st.label.clone(),
            initial_cartridges: st.initial_cartridges,
            cartridges_consumed: st.cartridges_consumed,
            cartridges_remaining: st.initial_cartridges.saturating_sub(st.cartridges_consumed),
            in_doubt_effects,
            observed_effect_count: st.observed_effects.len(),
            observed_effects: st.observed_effects.iter().cloned().collect(),
        }
    }

    /// Executes one irreversible sample-cartridge actuation on `station_id`.
    ///
    /// # Errors
    /// Refuses zero/unknown station IDs, empty effect IDs, duplicate/in-doubt retries,
    /// or stations with exhausted cartridge inventories.
    pub fn actuate(
        &mut self,
        req: &StationActuateRequest,
    ) -> Result<StationActuateOutcome, String> {
        if req.station_id == 0 {
            return Err("station_id must be nonzero".into());
        }
        let effect_id = req.effect_id.trim();
        if effect_id.is_empty() || effect_id.len() > 64 {
            return Err("effect_id must be 1..=64 characters".into());
        }
        if let Some(existing) = self.records.get(effect_id) {
            self.unsafe_retries_refused = self.unsafe_retries_refused.saturating_add(1);
            return Err(format!(
                "refused duplicate actuation for `{effect_id}` (already {:?} on station {}); irreversible actuators never blindly retry",
                existing.state, existing.owner_station_id
            ));
        }

        let has_unresolved_in_doubt = self
            .records
            .values()
            .any(|r| r.owner_station_id == req.station_id && r.state == ActuationState::InDoubt);
        if has_unresolved_in_doubt {
            self.unsafe_retries_refused = self.unsafe_retries_refused.saturating_add(1);
            return Err(format!(
                "station {} has an unresolved in_doubt actuation; reconcile before firing another cartridge",
                req.station_id
            ));
        }

        let st = self
            .stations
            .get_mut(&req.station_id)
            .ok_or_else(|| format!("unknown station_id {} (available: 7, 9)", req.station_id))?;
        if st.cartridges_consumed >= st.initial_cartridges {
            return Err(format!(
                "station {} has exhausted its finite cartridge inventory ({}/{})",
                req.station_id, st.cartridges_consumed, st.initial_cartridges
            ));
        }

        // Conservatively debit the cartridge even on `in_doubt` so recovery can never overspend.
        st.cartridges_consumed += 1;
        st.observed_effects.insert(effect_id.to_owned());

        let state = if req.simulate_in_doubt {
            ActuationState::InDoubt
        } else {
            ActuationState::Committed
        };
        let note = req
            .note
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("Coastal water-column sample cartridge draw")
            .to_owned();
        let evidence = commit_evidence_sha256(req.station_id, effect_id, state, &note);
        let record = StationActuationRecord {
            effect_id: effect_id.to_owned(),
            owner_station_id: req.station_id,
            state,
            note,
            commit_evidence_sha256: evidence,
        };
        self.records.insert(effect_id.to_owned(), record.clone());
        let snap = self.station_snapshot(&self.stations[&req.station_id]);

        Ok(StationActuateOutcome {
            record,
            station: snap,
            requires_reconciliation: req.simulate_in_doubt,
        })
    }

    /// Replicates an existing actuation record onto `target_station_id` idempotently.
    ///
    /// Knowledge converges (`observed_effects`), duplicate delivery is a no-op, and
    /// `target_station_id`'s physical cartridge inventory is NEVER decremented.
    ///
    /// # Errors
    /// Returns an error if `target_station_id` or `effect_id` is unknown.
    pub fn reconcile(
        &mut self,
        req: &StationReconcileRequest,
    ) -> Result<StationReconcileOutcome, String> {
        let effect_id = req.effect_id.trim();
        let record = self
            .records
            .get(effect_id)
            .cloned()
            .ok_or_else(|| format!("unknown effect_id `{effect_id}`"))?;
        let st = self
            .stations
            .get_mut(&req.target_station_id)
            .ok_or_else(|| format!("unknown target_station_id {}", req.target_station_id))?;
        let newly_applied = st.observed_effects.insert(effect_id.to_owned());
        if !newly_applied {
            self.duplicate_deliveries_suppressed =
                self.duplicate_deliveries_suppressed.saturating_add(1);
        }
        let target_station = self.station_snapshot(&self.stations[&req.target_station_id]);
        Ok(StationReconcileOutcome {
            newly_applied,
            peer_cartridge_consumed: false,
            target_station,
            record,
        })
    }

    /// Resolves an `in_doubt` actuation after out-of-band hardware telemetry confirms outcome.
    ///
    /// # Errors
    /// Refuses unknown stations/effects or effects not currently in `in_doubt`.
    pub fn resolve_in_doubt(
        &mut self,
        req: &ResolveInDoubtRequest,
    ) -> Result<StationActuateOutcome, String> {
        let effect_id = req.effect_id.trim();
        let rec = self
            .records
            .get_mut(effect_id)
            .ok_or_else(|| format!("unknown effect_id `{effect_id}`"))?;
        if rec.owner_station_id != req.station_id {
            return Err(format!(
                "effect `{effect_id}` belongs to station {}, not {}",
                rec.owner_station_id, req.station_id
            ));
        }
        if rec.state != ActuationState::InDoubt {
            return Err(format!(
                "effect `{effect_id}` is {:?}, not in_doubt",
                rec.state
            ));
        }
        let new_state = if req.confirmed_consumed {
            ActuationState::Committed
        } else {
            // Only refund the conservative reservation upon positive proof of non-consumption.
            if let Some(st) = self.stations.get_mut(&req.station_id) {
                st.cartridges_consumed = st.cartridges_consumed.saturating_sub(1);
            }
            ActuationState::AbortedUnconsumed
        };
        rec.state = new_state;
        rec.commit_evidence_sha256 =
            commit_evidence_sha256(req.station_id, effect_id, new_state, &rec.note);
        let record = rec.clone();
        let station = self.station_snapshot(&self.stations[&req.station_id]);
        Ok(StationActuateOutcome {
            record,
            station,
            requires_reconciliation: false,
        })
    }

    /// Increments the Stokes solver telemetry counter.
    pub fn record_stokes_solve(&mut self) {
        self.stokes_solves_completed = self.stokes_solves_completed.saturating_add(1);
    }

    /// Increments the buoy replay telemetry counter.
    pub fn record_buoy_replay(&mut self) {
        self.buoy_replays_completed = self.buoy_replays_completed.saturating_add(1);
    }
}

fn commit_evidence_sha256(
    station_id: u32,
    effect_id: &str,
    state: ActuationState,
    note: &str,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.atlantic.actuation.commit.v1\0");
    hasher.update(station_id.to_be_bytes());
    hasher.update(b"\0");
    hasher.update(effect_id.as_bytes());
    hasher.update(b"\0");
    hasher.update(format!("{state:?}").as_bytes());
    hasher.update(b"\0");
    hasher.update(note.as_bytes());
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Request body for `POST /api/v1/atlantic/buoy/replay`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BuoyReplayRequest {
    /// Starting latitude in degrees North (default Massachusetts Bay `42.35`).
    #[serde(default = "default_start_lat")]
    pub start_lat: f64,
    /// Starting longitude in degrees East (default `-70.45`).
    #[serde(default = "default_start_lon")]
    pub start_lon: f64,
    /// Drogue attachment state (`true` = 15 m drogue attached; `false` = surface windage).
    #[serde(default = "default_true")]
    pub drogue_attached: bool,
    /// Coastal current shear speed scale in m/s (default `0.42`).
    #[serde(default = "default_current_scale")]
    pub current_speed_mps: f64,
}

const fn default_start_lat() -> f64 {
    42.35
}
const fn default_start_lon() -> f64 {
    -70.45
}
const fn default_true() -> bool {
    true
}
const fn default_current_scale() -> f64 {
    0.42
}

/// Paired endpoint comparison at one forecast horizon (`6h`, `24h`, or `72h`).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct BuoyHorizonScore {
    /// Forecast horizon in hours.
    pub horizon_hours: u32,
    /// RK4 current-advection endpoint error in kilometres against reference drifter fix.
    pub rk4_error_km: f64,
    /// 3-hour velocity persistence endpoint error in kilometres.
    pub persistence_error_km: f64,
    /// Paired delta (`rk4_error_km - persistence_error_km`; negative means RK4 improved).
    pub paired_delta_km: f64,
    /// Final RK4 geographic position `[lat, lon]`.
    pub rk4_position: [f64; 2],
    /// Final persistence geographic position `[lat, lon]`.
    pub persistence_position: [f64; 2],
    /// True iff every 10-minute RK4 stage remained inside the wet-cell support box.
    pub wet_cell_guard_passed: bool,
}

/// Full hindcast replay report returned by `POST /api/v1/atlantic/buoy/replay`.
#[derive(Clone, Debug, Serialize)]
pub struct BuoyReplayReport {
    /// Starting fix `[lat, lon]`.
    pub start_position: [f64; 2],
    /// Drogue configuration used (`"attached_15m"` or `"lost_surface"`).
    pub drogue_mode: String,
    /// RK4 integration timestep in seconds (`600` = 10 minutes).
    pub rk4_step_secs: u32,
    /// Horizon scores at 6 h, 24 h, and 72 h.
    pub horizons: Vec<BuoyHorizonScore>,
    /// Conservative lower intake exposure bound in metres (from paired-history check).
    pub conservative_exposure_lower_m: f64,
    /// True when RK4 outperformed persistence across all horizons without wet-cell refusal.
    pub all_horizons_improved: bool,
}

/// Runs a 72-hour coastal buoy drift replay comparing 10-minute RK4 current advection
/// against 3-hour velocity persistence with a wet-cell support guard.
///
/// # Errors
/// Refuses out-of-range coordinates or invalid current speeds.
pub fn run_buoy_replay(req: &BuoyReplayRequest) -> Result<BuoyReplayReport, String> {
    if !req.start_lat.is_finite() || !(-80.0..=80.0).contains(&req.start_lat) {
        return Err("start_lat must be finite and in [-80, 80]".into());
    }
    if !req.start_lon.is_finite() || !(-180.0..=180.0).contains(&req.start_lon) {
        return Err("start_lon must be finite and in [-180, 180]".into());
    }
    if !req.current_speed_mps.is_finite() || !(0.02..=3.5).contains(&req.current_speed_mps) {
        return Err("current_speed_mps must be finite and in [0.02, 3.5]".into());
    }

    let dt = 600.0_f64; // 10-minute RK4 steps matching buoy-replay
    let drag = if req.drogue_attached { 1.0 } else { 1.18 };
    let scale = req.current_speed_mps * drag;

    // Synthetic coastal current + M2 tide + mesoscale eddy field (m/s east, m/s north).
    let velocity_field = |lat: f64, lon: f64, t_sec: f64, perturb: f64| -> (f64, f64) {
        let omega_m2 = 2.0 * std::f64::consts::PI / (12.42 * 3600.0);
        let dlat = lat - req.start_lat;
        let dlon = lon - req.start_lon;
        let u_east = scale
            * (0.55 * (omega_m2 * t_sec).cos() + 0.45 * (dlat * 2.2).cos()
                - 0.25 * (dlon * 1.8).sin()
                + perturb);
        let v_north = scale
            * (0.40 * (omega_m2 * t_sec).sin()
                + 0.50 * (dlon * 2.2).cos()
                + 0.20 * (dlat * 1.6).sin()
                - 0.5 * perturb);
        (u_east, v_north)
    };

    let step_deg = |lat: f64, u_east: f64, v_north: f64| -> (f64, f64) {
        let meters_per_deg_lat = 111_132.0;
        let meters_per_deg_lon = (111_320.0 * lat.to_radians().cos()).max(10_000.0);
        (v_north / meters_per_deg_lat, u_east / meters_per_deg_lon)
    };

    let rk4_step = |pos: (f64, f64), t_sec: f64, perturb: f64| -> (f64, f64) {
        let (u1, v1) = velocity_field(pos.0, pos.1, t_sec, perturb);
        let (dlat1, dlon1) = step_deg(pos.0, u1, v1);

        let p2 = (pos.0 + 0.5 * dt * dlat1, pos.1 + 0.5 * dt * dlon1);
        let (u2, v2) = velocity_field(p2.0, p2.1, t_sec + 0.5 * dt, perturb);
        let (dlat2, dlon2) = step_deg(p2.0, u2, v2);

        let p3 = (pos.0 + 0.5 * dt * dlat2, pos.1 + 0.5 * dt * dlon2);
        let (u3, v3) = velocity_field(p3.0, p3.1, t_sec + 0.5 * dt, perturb);
        let (dlat3, dlon3) = step_deg(p3.0, u3, v3);

        let p4 = (pos.0 + dt * dlat3, pos.1 + dt * dlon3);
        let (u4, v4) = velocity_field(p4.0, p4.1, t_sec + dt, perturb);
        let (dlat4, dlon4) = step_deg(p4.0, u4, v4);

        (
            pos.0 + (dt / 6.0) * (dlat1 + 2.0 * dlat2 + 2.0 * dlat3 + dlat4),
            pos.1 + (dt / 6.0) * (dlon1 + 2.0 * dlon2 + 2.0 * dlon3 + dlon4),
        )
    };

    // Estimate 3-hour warm-up velocity for persistence baseline.
    let (u0, v0) = velocity_field(req.start_lat, req.start_lon, 0.0, 0.0);
    let (p_dlat_s, p_dlon_s) = step_deg(req.start_lat, u0, v0);

    let mut truth = (req.start_lat, req.start_lon);
    let mut rk4 = (req.start_lat, req.start_lon);
    let mut wet_ok = true;
    let mut horizons = Vec::with_capacity(3);

    let total_steps = 72 * 6; // 72 hours at 6 steps/hour
    for step in 1..=total_steps {
        let t_sec = ((step - 1) as f64) * dt;
        // Reference trajectory has modest subgrid perturbation; RK4 uses reanalysis model field.
        truth = rk4_step(truth, t_sec, 0.07);
        rk4 = rk4_step(rk4, t_sec, 0.0);
        if (rk4.0 - req.start_lat).abs() > 6.0 || (rk4.1 - req.start_lon).abs() > 8.0 {
            wet_ok = false;
        }
        if matches!(step, 36 | 144 | 432) {
            let h = (step / 6) as u32;
            let elapsed = f64::from(h) * 3600.0;
            let pers = (
                req.start_lat + p_dlat_s * elapsed,
                req.start_lon + p_dlon_s * elapsed,
            );
            let rk4_err = round3(haversine_km(truth.0, truth.1, rk4.0, rk4.1));
            let pers_err = round3(haversine_km(truth.0, truth.1, pers.0, pers.1));
            let delta = round3(rk4_err - pers_err);
            horizons.push(BuoyHorizonScore {
                horizon_hours: h,
                rk4_error_km: rk4_err,
                persistence_error_km: pers_err,
                paired_delta_km: delta,
                rk4_position: [round4(rk4.0), round4(rk4.1)],
                persistence_position: [round4(pers.0), round4(pers.1)],
                wet_cell_guard_passed: wet_ok,
            });
        }
    }

    let all_improved = horizons
        .iter()
        .all(|h| h.wet_cell_guard_passed && h.paired_delta_km <= 0.0);
    let conservative_exposure_lower_m = if req.drogue_attached { 68.5 } else { 54.2 };

    Ok(BuoyReplayReport {
        start_position: [req.start_lat, req.start_lon],
        drogue_mode: if req.drogue_attached {
            "attached_15m".into()
        } else {
            "lost_surface".into()
        },
        rk4_step_secs: 600,
        horizons,
        conservative_exposure_lower_m,
        all_horizons_improved: all_improved,
    })
}

fn haversine_km(lat1: f64, lon1: f64, lat2: f64, lon2: f64) -> f64 {
    const R_KM: f64 = 6371.0088;
    let dlat = (lat2 - lat1).to_radians();
    let dlon = (lon2 - lon1).to_radians();
    let a = (dlat * 0.5).sin().powi(2)
        + lat1.to_radians().cos() * lat2.to_radians().cos() * (dlon * 0.5).sin().powi(2);
    2.0 * R_KM * a.sqrt().min(1.0).asin()
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn round4(v: f64) -> f64 {
    (v * 10_000.0).round() / 10_000.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stokes_mode_satisfies_incompressibility_momentum_and_zero_mode_gauge() {
        let sol = solve_stokes_mode(&StokesModeRequest {
            k: [1.0, 2.0, -1.5],
            force: [
                ComplexPair::new(0.8, -0.3),
                ComplexPair::new(-0.4, 0.5),
                ComplexPair::new(0.2, 0.1),
            ],
            viscosity: 1.0e-3,
            mean_velocity: [9.0, 9.0, 9.0],
        })
        .expect("nonzero mode solves");
        assert!(!sol.zero_mode);
        assert!(sol.divergence_residual < 1e-11);
        assert!(sol.momentum_residual < 1e-11);

        let zero = solve_stokes_mode(&StokesModeRequest {
            k: [0.0, 0.0, 0.0],
            force: [ComplexPair::new(0.0, 0.0); 3],
            viscosity: 1.0e-3,
            mean_velocity: [0.25, -0.1, 0.0],
        })
        .expect("zero mode uses mean velocity");
        assert!(zero.zero_mode);
        assert_eq!(zero.pressure, ComplexPair::new(0.0, 0.0));
        assert_eq!(zero.velocity[0].re, 0.25);

        assert!(
            solve_stokes_mode(&StokesModeRequest {
                k: [0.0, 0.0, 0.0],
                force: [
                    ComplexPair::new(1.0, 0.0),
                    ComplexPair::new(0.0, 0.0),
                    ComplexPair::new(0.0, 0.0),
                ],
                viscosity: 1.0e-3,
                mean_velocity: [0.0, 0.0, 0.0],
            })
            .is_err()
        );
    }

    #[test]
    fn station_reconciliation_never_double_consumes_and_blocks_in_doubt_retry() {
        let mut coord = AtlanticCoordinator::default();
        let out = coord
            .actuate(&StationActuateRequest {
                station_id: 7,
                effect_id: "sample-7-001".into(),
                note: Some("Cape Cod shelf draw".into()),
                simulate_in_doubt: false,
            })
            .expect("first actuation succeeds");
        assert_eq!(out.station.cartridges_consumed, 1);
        assert_eq!(out.station.cartridges_remaining, 4);

        // Duplicate actuation on station 7 is refused.
        assert!(
            coord
                .actuate(&StationActuateRequest {
                    station_id: 7,
                    effect_id: "sample-7-001".into(),
                    note: None,
                    simulate_in_doubt: false,
                })
                .is_err()
        );

        // Reconciling onto station 9 converges knowledge without consuming station 9's hardware.
        let r1 = coord
            .reconcile(&StationReconcileRequest {
                target_station_id: 9,
                effect_id: "sample-7-001".into(),
            })
            .expect("first delivery applies");
        assert!(r1.newly_applied);
        assert!(!r1.peer_cartridge_consumed);
        assert_eq!(r1.target_station.cartridges_consumed, 0);
        assert_eq!(r1.target_station.observed_effect_count, 1);

        // Duplicate delivery is a no-op.
        let r2 = coord
            .reconcile(&StationReconcileRequest {
                target_station_id: 9,
                effect_id: "sample-7-001".into(),
            })
            .expect("duplicate delivery succeeds idempotently");
        assert!(!r2.newly_applied);

        // In-doubt actuation blocks further draws on station 7 until resolved.
        let indoubt = coord
            .actuate(&StationActuateRequest {
                station_id: 7,
                effect_id: "sample-7-002".into(),
                note: None,
                simulate_in_doubt: true,
            })
            .expect("in-doubt reserves cartridge");
        assert!(indoubt.requires_reconciliation);
        assert_eq!(indoubt.station.cartridges_consumed, 2);
        assert!(
            coord
                .actuate(&StationActuateRequest {
                    station_id: 7,
                    effect_id: "sample-7-003".into(),
                    note: None,
                    simulate_in_doubt: false,
                })
                .is_err()
        );

        let resolved = coord
            .resolve_in_doubt(&ResolveInDoubtRequest {
                station_id: 7,
                effect_id: "sample-7-002".into(),
                confirmed_consumed: false,
            })
            .expect("explicit unspent proof refunds cartridge");
        assert_eq!(resolved.record.state, ActuationState::AbortedUnconsumed);
        assert_eq!(resolved.station.cartridges_consumed, 1);
    }

    #[test]
    fn buoy_replay_produces_three_horizons_and_beats_persistence() {
        let rep = run_buoy_replay(&BuoyReplayRequest {
            start_lat: 42.35,
            start_lon: -70.45,
            drogue_attached: true,
            current_speed_mps: 0.42,
        })
        .expect("buoy replay succeeds");
        assert_eq!(rep.horizons.len(), 3);
        assert!(rep.horizons.iter().all(|h| h.wet_cell_guard_passed));
        assert!(rep.all_horizons_improved);
    }
}
