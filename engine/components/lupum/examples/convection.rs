//! A periodic 128 x 64 x 128 advection-diffusion environment.
//! Each committed step swaps two solver grids. Only the viewer allocates
//! a display field or projects a pair of time slices.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::{boxed::Box, vec::Vec};
use core::mem;
use lupum::{
    CancelSignal, Candidate, EnvApp, EnvAppBuilder, EnvPlugin, Environment, Limits, Presentation,
    Proposal, Reset, ScheduleError, StepContext, StepError, VerifyAction,
    rlvr::{Canonical, Encoder},
    viewport::{
        BoundaryMode, CubicalLattice, FieldChannel, FieldKind, FieldLayout, FieldSite, MaskChannel,
        MaskFormat, MeshSource, RenderLayer, SceneError, SceneFrame, ShaderMask, Telemetry,
        TelemetryValue, ViewId, ViewRequest, ViewportControl, ViewportPolicy, ViewportScene,
    },
};

const X: usize = 128;
const Y: usize = 64;
const Z: usize = 128;
const CELLS: usize = X * Y * Z;
const PIXELS: u32 = (X * Y) as u32;
const CELL_JOULES: f64 = 1e-60;
const STEP_WORK: u64 = CELLS as u64 * 8;
const VIEW_WORK: u64 = CELLS as u64 * 3;

fn index(x: usize, y: usize, z: usize) -> usize {
    (x * Y + y) * Z + z
}

// A translated 16 x 8 x 16 hot block, with a known total heat.
fn initial(seed: u64, x: usize, y: usize, z: usize) -> f32 {
    let hot = (x + X - seed as usize % X) % X < 16 && (28..36).contains(&y) && (8..24).contains(&z);
    if hot { 1.0 } else { 0.0 }
}

/// Positive vertical advection in sixteenths of a cell per step.
pub struct Lift(pub u8);

impl Canonical for Lift {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&self.0);
    }
}

/// Volume integral and peak normalized temperature.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Reading {
    /// Heat in joules, kept separate from the binary32 display.
    pub heat: f64,
    /// Maximum over the committed grid.
    pub peak: f32,
}

impl Canonical for Reading {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&self.heat);
        out.field(&self.peak);
    }
}

/// Exactly one grid in native Z-fastest order.
pub struct Buffer(Box<[f32]>);

impl Buffer {
    fn blank() -> Result<Self, Failure> {
        let mut grid = Vec::new();
        grid.try_reserve_exact(CELLS)
            .map_err(|_| Failure::Storage)?;
        grid.resize(CELLS, 0.0);
        Ok(Self(grid.into_boxed_slice()))
    }
}

/// The grid and its integral always advance together.
pub struct Fluid {
    grid: Buffer,
    reading: Reading,
    seed: u64,
    advanced: bool,
}

/// Failures abort the entire transition. An unstable input is a scored refusal.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Failure {
    /// The solver grid or display buffers could not be reserved.
    Storage,
    /// The attempt ran out of credits or was cancelled.
    Interrupted,
    /// Heat changed beyond the binary32 rounding allowance.
    Conservation,
    /// The extractor only supports the full recording.
    Framing,
    /// Invalid atlas geometry.
    Mask(SceneError),
}

/// A fixed-size solver with one reusable workspace.
pub struct Convection;

impl Reset for Convection {
    fn reset(
        seed: u64,
        _: &mut Buffer,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Fluid, Reading), Failure> {
        ctx.work()
            .charge(CELLS as u64)
            .map_err(|_| Failure::Interrupted)?;
        let mut grid = Buffer::blank()?;
        for x in 0..X {
            ctx.checkpoint().map_err(|_| Failure::Interrupted)?;
            for y in 0..Y {
                for z in 0..Z {
                    grid.0[index(x, y, z)] = initial(seed, x, y, z);
                }
            }
        }
        let reading = Reading {
            heat: 2048.0 * CELL_JOULES,
            peak: 1.0,
        };
        Ok((
            Fluid {
                grid,
                reading,
                seed,
                advanced: false,
            },
            reading,
        ))
    }
}

impl Environment for Convection {
    type State = Fluid;
    type Scratch = Buffer;
    type Action = Lift;
    type Delta = Reading;
    type Observation = Reading;
    type Certificate = f64;
    type Refusal = ();
    type Error = Failure;

    fn step(
        state: &Fluid,
        lift: &Lift,
        next: &mut Buffer,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Failure> {
        // Six diffusion weights of 1/16 leave at most 10/16 for transport.
        if lift.0 > 10 {
            return Ok(Proposal::Refused {
                reason: (),
                observation: state.reading,
            });
        }
        let (work, mut check) = ctx.split();
        let reservation = work.reserve(STEP_WORK).map_err(|_| Failure::Interrupted)?;
        let sample = |x, y, z| f64::from(state.grid.0[index(x, y, z)]);
        let upwind = f64::from(lift.0);
        let (mut sum, mut peak) = (0.0, 0.0f32);
        for x in 0..X {
            check().map_err(|_| Failure::Interrupted)?;
            for y in 0..Y {
                for z in 0..Z {
                    let value = (10.0 - upwind) * sample(x, y, z)
                        + (1.0 + upwind) * sample(x, y, (z + Z - 1) % Z)
                        + sample(x, y, (z + 1) % Z)
                        + sample(x, (y + Y - 1) % Y, z)
                        + sample(x, (y + 1) % Y, z)
                        + sample((x + X - 1) % X, y, z)
                        + sample((x + 1) % X, y, z);
                    let temperature = (value / 16.0) as f32;
                    next.0[index(x, y, z)] = temperature;
                    sum += f64::from(temperature);
                    peak = peak.max(temperature);
                }
            }
        }
        reservation
            .settle(STEP_WORK)
            .map_err(|_| Failure::Interrupted)?;
        let reading = Reading {
            heat: sum * CELL_JOULES,
            peak,
        };
        Ok(Proposal::accept(reading, reading, state.reading.heat))
    }

    fn commit(state: &mut Fluid, next: &mut Buffer, reading: Reading) {
        mem::swap(&mut state.grid, next);
        state.reading = reading;
        state.advanced = true;
    }
}

struct Conservation;

impl EnvPlugin<Convection> for Conservation {
    fn build(&self, app: &mut EnvAppBuilder<Convection>) {
        // Registration errors poison the builder.
        let _ = app.on_verify(audit);
    }
}

fn audit(
    candidate: &Candidate<'_, Convection>,
    ctx: &mut StepContext<'_>,
) -> Result<VerifyAction<Convection>, Failure> {
    let Proposal::Accepted {
        certificate,
        observation,
        ..
    } = candidate.proposal
    else {
        return Ok(VerifyAction::Keep);
    };
    ctx.work().charge(1).map_err(|_| Failure::Interrupted)?;
    let drift = (observation.heat - certificate).abs();
    if !drift.is_finite() || drift > certificate * 1e-6 {
        return Err(Failure::Conservation);
    }
    Ok(VerifyAction::Accept)
}

/// Setup can fail before any step is possible.
#[derive(Debug)]
#[non_exhaustive]
pub enum StartError {
    /// Failed to allocate the reusable solver workspace.
    Scratch(Failure),
    /// Failed to initialize the solver.
    Seed(StepError<Failure>),
    /// Failed to install all systems.
    Schedule(ScheduleError),
}

/// Create both solver buffers once and register the optional viewer.
pub fn start(
    seed: u64,
    limits: Limits,
    cancel: CancelSignal<'_>,
) -> Result<(EnvApp<Convection>, Reading), StartError> {
    let scratch = Buffer::blank().map_err(StartError::Scratch)?;
    let (mut builder, reading) =
        EnvAppBuilder::from_seed(seed, scratch, limits, 2, cancel).map_err(StartError::Seed)?;
    builder
        .add_plugin(Conservation)
        .map_err(StartError::Schedule)?
        .add_view(ViewId::DEFAULT, extract)
        .map_err(StartError::Schedule)?;
    Ok((builder.build().map_err(StartError::Schedule)?, reading))
}

// Maximum-intensity projection along Z with the first peak as depth.
fn project(
    bytes: &mut Vec<u8>,
    at: impl Fn(usize, usize, usize) -> f32,
    ctx: &mut StepContext<'_>,
) -> Result<(), Failure> {
    for y in 0..Y {
        ctx.checkpoint().map_err(|_| Failure::Interrupted)?;
        for x in 0..X {
            let (mut peak, mut slope, mut depth) = (0.0f32, 0.0f32, 0);
            let mut previous = at(x, y, Z - 1);
            for z in 0..Z {
                let t = at(x, y, z);
                if t > peak {
                    peak = t;
                    depth = z;
                }
                slope = slope.max((t - previous).abs());
                previous = t;
            }
            bytes.extend_from_slice(&[
                if peak > 0.0 { 255 } else { 0 },
                (peak * 255.0) as u8,
                (slope * 255.0) as u8,
                (255 * depth / (Z - 1)) as u8,
            ]);
        }
    }
    Ok(())
}

fn extract(
    input: Presentation<'_, Convection>,
    request: &ViewRequest,
    ctx: &mut StepContext<'_>,
) -> Result<SceneFrame, Failure> {
    request
        .require_default_framing()
        .map_err(|_| Failure::Framing)?;
    use MaskChannel::*;
    let (state, grid, reading, advanced) = match input {
        Presentation::Committed(s) | Presentation::Refused { current: s, .. } => {
            (s, &s.grid, s.reading, s.advanced)
        }
        Presentation::Pending {
            current,
            scratch,
            observation,
            ..
        } => (current, scratch, *observation, true),
    };
    ctx.work()
        .charge(VIEW_WORK)
        .map_err(|_| Failure::Interrupted)?;
    let frames = if advanced { 2 } else { 1 };
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact((4 * PIXELS * frames) as usize)
        .map_err(|_| Failure::Storage)?;
    if advanced {
        // Reconstruct time zero only on demand. Dirty scratch is never history.
        project(&mut bytes, |x, y, z| initial(state.seed, x, y, z), ctx)?;
    }
    project(&mut bytes, |x, y, z| grid.0[index(x, y, z)], ctx)?;
    let mask = ShaderMask::new(
        X as u32,
        Y as u32,
        frames,
        MaskFormat::Rgba8([Opacity, Thermal, Ridges, Depth]),
        bytes.into(),
    )
    .map_err(Failure::Mask)?;
    let mut samples = Vec::new();
    samples
        .try_reserve_exact(CELLS)
        .map_err(|_| Failure::Storage)?;
    samples.extend_from_slice(&grid.0);
    let mut frame = SceneFrame::new(
        MeshSource::Cubical(CubicalLattice {
            boundary: [BoundaryMode::Periodic; 3],
            extents: [X as u32, Y as u32, Z as u32],
            spacing: [1.0; 3],
            mask: None,
        }),
        Box::new([FieldChannel {
            name: "temperature".into(),
            unit: "1".into(),
            scale_to_si: 1.0,
            kind: FieldKind::Scalar,
            site: FieldSite::Cell,
            layout: FieldLayout::ZFastest,
            range: [0.0, 1.0],
            exact_zero: true,
            samples: samples.into(),
        }]),
        Box::new([
            RenderLayer::Volume {
                density: 0,
                tint: None,
                steps: Z as u16,
            },
            RenderLayer::ShaderMask(mask),
        ]),
    );
    frame.telemetry = Box::new([Telemetry {
        lane: None,
        name: "heat".into(),
        unit: "J".into(),
        value: TelemetryValue::F64(reading.heat),
    }]);
    frame.controls = Box::new([ViewportControl::Timeline {
        time_base: None,
        frames,
        saved_times: Box::new([]),
    }]);
    Ok(frame)
}

/// Match the viewer's exact ledger against the trusted solver observation.
pub fn admit(frame: SceneFrame, expected: Reading) -> Result<ViewportScene, SceneError> {
    if !matches!(
        &*frame.layers,
        [RenderLayer::Volume { .. }, RenderLayer::ShaderMask(_)]
    ) || frame.telemetry.len() != 1
    {
        return Err(SceneError::Layer);
    }
    ViewportScene::decode(frame, &viewer_policy(expected))
}

fn viewer_policy(expected: Reading) -> ViewportPolicy {
    ViewportPolicy::new(5 << 20, 2 << 20)
        .max_cells(CELLS)
        .allow_volume(PIXELS)
        .allow_shader_mask(PIXELS)
        .allow_controls()
        .verify_telemetry(move |_, entry| {
            entry.lane.is_none()
                && &*entry.name == "heat"
                && &*entry.unit == "J"
                && entry.value == TelemetryValue::F64(expected.heat)
        })
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use allocation_counter::measure;
    use core::{
        num::NonZeroU32,
        sync::atomic::{AtomicUsize, Ordering},
    };
    use dogfood::service::sweep;
    use lupum::{
        Outcome, StepOutcome,
        rlvr::{Episode, Transcript, ValidatedName, Verdict, Verifier},
    };

    const RUN: CancelSignal<'static> = CancelSignal::NEVER;
    const SEED: u64 = 123;
    const RESET: u64 = CELLS as u64 + 1;

    struct Judge;

    impl Verifier<Convection> for Judge {
        type Memory = ();
        type Error = ();

        fn verify(
            &self,
            _: &Lift,
            outcome: &Outcome<Convection>,
            _: &Transcript,
            _: &(),
            _: &mut lupum::rlvr::Rubric<'_>,
            ctx: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), ()> {
            ctx.work().charge(1).map_err(|_| ())?;
            let passed = matches!(outcome, StepOutcome::Accepted { observation, .. }
                if (observation.heat / CELL_JOULES - 2048.0).abs() < 0.01
                && (0.0..=1.0).contains(&observation.peak));
            Verdict::new(
                passed,
                if passed { 10000 } else { 0 },
                outcome.spent_work() + ctx.spent_work(),
            )
            .map(|verdict| (verdict, ()))
            .map_err(|_| ())
        }
    }

    fn app(credits: u64) -> EnvApp<Convection> {
        let limits = Limits::new(16, RESET + credits, 4096).unwrap();
        start(SEED, limits, RUN).unwrap().0
    }

    #[test]
    fn measured_headless_episode_and_explicit_temporal_capture() {
        let mut new = None;
        let setup = measure(|| {
            new = Some(Episode::new(
                app(4 * STEP_WORK),
                &ValidatedName::new("convection.v1").unwrap(),
                SEED,
                &Judge,
                NonZeroU32::new(512).unwrap(),
            ));
        });
        let mut episode = new.unwrap();
        let mut expected = episode.app().state().reading;
        let headless = measure(|| {
            for input in [6, 4, 2] {
                let result = episode.step(&Lift(input), RUN).unwrap();
                let StepOutcome::Accepted { observation, .. } = result else {
                    panic!("stable input refused");
                };
                assert!(episode.latest().unwrap().passed);
                expected = observation;
            }
        });
        assert_eq!((headless.count_total, headless.bytes_total), (0, 0));
        assert_eq!(episode.transcript().steps(), 3);
        assert_eq!(expected.heat as f32, 0.0);
        assert!(expected.heat > 0.0);
        let before = (*episode.transcript(), episode.app().work_left());
        let mut frame = None;
        let mut credits = VIEW_WORK + 1;
        let display = measure(|| {
            frame = Some(
                episode
                    .present(&ViewRequest::default(), &mut credits, RUN)
                    .unwrap(),
            )
        });
        assert!(display.bytes_total >= 4 * CELLS as u64);
        assert_eq!(credits, 0);
        assert_eq!(before, (*episode.transcript(), episode.app().work_left()));
        let scene = admit(frame.unwrap(), expected).unwrap();
        let field = &scene.frame().channels[0];
        assert_eq!(field.samples, episode.app().state().grid.0);
        let blocks = scene.field_blocks(0).unwrap();
        assert_eq!(
            blocks.as_slice()[0].strides(),
            [(Y * Z) as u32, Z as u32, 1]
        );
        let RenderLayer::ShaderMask(atlas) = &scene.frame().layers[1] else {
            panic!("expected temporal mask");
        };
        assert_eq!(atlas.dimensions(), [X as u32, Y as u32, 2]);
        let mut viewer = VIEW_WORK + 1;
        let initial = app(STEP_WORK)
            .present(&ViewRequest::default(), &mut viewer, RUN)
            .unwrap();
        let RenderLayer::ShaderMask(first) = &initial.layers[1] else {
            panic!("missing time zero");
        };
        assert_eq!(atlas.frame(0).unwrap(), first.bytes());
        // In the plume interior the three vertical stencils give a maximum
        // slope of 1631/4096. The first unit-temperature sample is at Z=11.
        let pixel = 4 * (31 * X);
        assert_eq!(
            &atlas.frame(1).unwrap()[pixel..pixel + 4],
            &[255, 255, 101, 22]
        );
        std::println!(
            "{CELLS} cells, setup {} allocations / {} bytes, 3 headless steps {} allocations / {} bytes, Present {} allocations / {} bytes, payload {} bytes.",
            setup.count_total,
            setup.bytes_total,
            headless.count_total,
            headless.bytes_total,
            display.count_total,
            display.bytes_total,
            scene.payload_bytes()
        );
    }

    #[test]
    fn reset_mask_matches_the_known_hot_block_even_across_the_periodic_seam() {
        use MaskChannel::*;
        let solver = app(STEP_WORK);
        let mut credits = 2 * (VIEW_WORK + 1);
        let frame = solver
            .present(&ViewRequest::default(), &mut credits, RUN)
            .unwrap();
        // The reset block spans X=123..127 and 0..10. The first peak is Z=8.
        let mut pixels = alloc::vec![0; 4 * PIXELS as usize];
        for y in 28..36 {
            for x in (123..128).chain(0..11) {
                let i = 4 * (y * X + x);
                pixels[i..i + 4].copy_from_slice(&[255, 255, 255, 16]);
            }
        }
        let format = MaskFormat::Rgba8([Opacity, Thermal, Ridges, Depth]);
        let reference =
            ShaderMask::new(X as u32, Y as u32, 1, format, pixels.clone().into()).unwrap();
        let strict = viewer_policy(solver.state().reading)
            .require_verified_mask(true)
            .verify_mask(move |_, index, mask| index == 1 && *mask == reference);
        ViewportScene::decode(frame, &strict).unwrap();
        let mut tampered = solver
            .present(&ViewRequest::default(), &mut credits, RUN)
            .unwrap();
        assert_eq!(credits, 0);
        pixels[4 * 31 * X + 3] ^= 1;
        tampered.layers[1] = RenderLayer::ShaderMask(
            ShaderMask::new(X as u32, Y as u32, 1, format, pixels.into()).unwrap(),
        );
        assert_eq!(
            ViewportScene::decode(tampered, &strict).unwrap_err(),
            SceneError::Provenance
        );
    }

    #[test]
    fn global_heat_cannot_be_reassigned_to_a_valid_lane() {
        use lupum::viewport::ViewLane;
        let solver = app(STEP_WORK);
        let grouped = |lane| {
            let mut credits = VIEW_WORK + 1;
            let mut frame = solver
                .present(&ViewRequest::default(), &mut credits, RUN)
                .unwrap();
            let mut layers = frame.layers.into_vec();
            let mask = layers.pop().unwrap();
            let mut group = SceneFrame::grouped(
                frame.mesh,
                Box::new([
                    ViewLane {
                        title: "Volume".into(),
                        channels: frame.channels,
                        layers: layers.into(),
                        telemetry: Box::new([]),
                    },
                    ViewLane {
                        title: "Projection".into(),
                        channels: Box::new([]),
                        layers: Box::new([mask]),
                        telemetry: Box::new([]),
                    },
                ]),
            )
            .unwrap();
            frame.telemetry[0].lane = lane;
            group.telemetry = frame.telemetry;
            group.controls = frame.controls;
            group
        };
        let heat = solver.state().reading;
        admit(grouped(None), heat).unwrap();
        for lane in [0, 1] {
            assert_eq!(
                admit(grouped(Some(lane)), heat).unwrap_err(),
                SceneError::Provenance
            );
        }
    }

    #[test]
    fn unsupported_framing_never_runs_the_volume_pass() {
        let solver = app(STEP_WORK);
        let mut request = ViewRequest::default();
        request.frame_range = Some([0, 1]);
        let mut credits = 1;
        assert!(matches!(
            solver.present(&request, &mut credits, RUN),
            Err(StepError::Environment(Failure::Framing))
        ));
        assert_eq!(credits, 0);
    }

    #[test]
    fn a_rejected_preview_leaves_both_committed_views_at_time_zero() {
        let mut solver = app(2 * STEP_WORK);
        let mut credits = VIEW_WORK;
        let denied = measure(|| {
            assert!(matches!(
                solver.present(&ViewRequest::default(), &mut credits, RUN),
                Err(StepError::Budget)
            ));
        });
        assert_eq!(denied.count_total, 0);
        let mut credits = 2 * (VIEW_WORK + 1);
        {
            let step = solver.prepare(&Lift(6), RUN).unwrap();
            let mut preview = step
                .present(&ViewRequest::default(), &mut credits, RUN)
                .unwrap();
            assert_eq!(preview.channels[0].samples[index(0, 30, 24)], 7.0 / 16.0);
            let Proposal::Accepted { observation, .. } = step.proposal() else {
                panic!("expected stable candidate");
            };
            preview.telemetry[0].value = TelemetryValue::F64(0.0);
            assert_eq!(
                admit(preview, *observation).unwrap_err(),
                SceneError::Provenance
            );
        }
        let current = solver
            .present(&ViewRequest::default(), &mut credits, RUN)
            .unwrap();
        let scene = admit(current, solver.state().reading).unwrap();
        assert_eq!(scene.frame().channels[0].samples[index(0, 30, 24)], 0.0);
        let RenderLayer::ShaderMask(mask) = &scene.frame().layers[1] else {
            panic!("missing initial mask");
        };
        assert_eq!(mask.dimensions()[2], 1);
        assert_eq!(credits, 0);
    }

    #[test]
    fn dogfood_never_publishes_a_partial_grid() {
        let mut clean = app(2 * STEP_WORK);
        clean.step(&Lift(2), RUN).unwrap();
        let report = sweep(1, 32, |faults| {
            let fault = faults.fault(4);
            // Fault 1 exhausts work in the conservation check after a full stencil.
            let mut app = app(if fault == Some(1) {
                STEP_WORK + 1
            } else {
                3 * STEP_WORK
            });
            let before = app.state().reading;
            let polls = AtomicUsize::new(0);
            let cancelled = || {
                let poll = polls.fetch_add(1, Ordering::Relaxed);
                fault == Some(2) && poll == 63
            };
            let lift = if fault == Some(0) { Lift(11) } else { Lift(6) };
            match (fault, app.prepare(&lift, CancelSignal::new(&cancelled))) {
                (None, Ok(step)) => {
                    assert!(matches!(step.commit(), StepOutcome::Accepted { .. }));
                    return Ok(());
                }
                (Some(0), Ok(step)) => {
                    assert!(matches!(step.commit(), StepOutcome::Refused { .. }))
                }
                (Some(1), Err(StepError::Budget)) | (Some(2), Err(StepError::Cancelled)) => (),
                (Some(3), Ok(step)) => drop(step),
                _ => return Err("unexpected outcome"),
            }
            let fluid = app.state();
            if fluid.advanced || fluid.reading != before {
                return Err("published metadata");
            }
            for (i, &t) in fluid.grid.0.iter().enumerate() {
                if t != initial(SEED, i / (Y * Z), (i / Z) % Y, i % Z) {
                    return Err("published data");
                }
            }
            if fault != Some(1) {
                let accepted = app.step(&Lift(2), RUN).map_err(|_| "retry")?;
                assert!(matches!(accepted, StepOutcome::Accepted { .. }));
                assert_eq!(app.state().reading, clean.state().reading);
                if app.state().grid.0 != clean.state().grid.0 {
                    return Err("stale scratch after retry");
                }
            }
            Ok(())
        })
        .unwrap();
        assert!(report.faults() >= 4);
        std::println!(
            "full-grid dogfood: {} runs, {} faults",
            report.runs(),
            report.faults()
        );
    }
}
