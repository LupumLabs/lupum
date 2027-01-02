//! Lane-local references, cross-lane comparison and immutable partitions.
#![cfg(feature = "viewport")]

use lupum::viewport::*;
use proptest::prelude::*;

fn grid() -> MeshSource {
    MeshSource::Cubical(CubicalLattice {
        boundary: [BoundaryMode::Bounded; 3],
        extents: [3, 2, 2],
        spacing: [1.0; 3],
        mask: None,
    })
}

fn lane(id: usize) -> ViewLane {
    let scalar = |name: &str| FieldChannel {
        name: format!("{name} {id}").into(),
        unit: "1".into(),
        scale_to_si: 1.0,
        kind: FieldKind::Scalar,
        site: FieldSite::Cell,
        layout: FieldLayout::ZFastest,
        range: [0.0, 1.0],
        exact_zero: true,
        samples: Box::new([0.5; 12]),
    };
    ViewLane {
        telemetry: Box::new([]),
        title: format!("Lane {id}").into(),
        channels: Box::new([scalar("density"), scalar("color")]),
        layers: Box::new([
            RenderLayer::Volume {
                density: 0,
                tint: Some(1),
                steps: 8,
            },
            RenderLayer::MarchingTetrahedra {
                channel: 0,
                color: Some(1),
                threshold: 0.5,
            },
        ]),
    }
}

fn policy() -> ViewportPolicy {
    grant(8192)
}

fn grant(bytes: u32) -> ViewportPolicy {
    ViewportPolicy::new(bytes, 8192)
        .extensions(Extensions {
            cell_shells: true,
            shell_color: true,
            ..Extensions::default()
        })
        .allow_volume(16)
        .allow_controls()
}

fn density(lane: u8) -> LaneField {
    LaneField { lane, channel: 0 }
}

fn three() -> SceneFrame {
    SceneFrame::grouped(grid(), Box::new([lane(0), lane(1), lane(2)])).unwrap()
}

#[test]
fn a_ledger_cannot_shadow_another_lanes_field() {
    let mut frame = three();
    frame.telemetry = Box::new([Telemetry {
        lane: None,
        name: frame.channels[2].name.clone(),
        unit: "1".into(),
        value: TelemetryValue::U64(0),
    }]);
    let grant = policy().verify_telemetry(|_, _| panic!("ambiguous evidence"));
    assert_eq!(
        ViewportScene::decode(frame, &grant).unwrap_err(),
        SceneError::Labels
    );
}

#[test]
fn a_shared_timeline_must_address_every_mask() {
    use MaskChannel::*;
    let mask = |n: u32| {
        ShaderMask::new(
            1,
            1,
            n,
            MaskFormat::Rgba8([Thermal, Depth, Opacity, Ridges]),
            vec![0; 4 * n as usize].into(),
        )
    };
    assert_eq!(mask(MAX_OPTIONS + 1), Err(SceneError::Atlas));
    assert!(mask(MAX_OPTIONS).is_ok());
    let make = |title: &str, n| ViewLane {
        telemetry: Box::new([]),
        title: title.into(),
        channels: Box::new([]),
        layers: Box::new([RenderLayer::ShaderMask(mask(n).unwrap())]),
    };
    let grant = policy().allow_shader_mask(4);
    for n in [1, 2, 3] {
        let mut frame = PairedView {
            left: make("Base", 2),
            right: make("Treatment", n),
        }
        .into_frame(MeshSource::Screen)
        .unwrap();
        frame.controls = Box::new([ViewportControl::Timeline {
            time_base: None,
            frames: 2,
            saved_times: Box::new([]),
        }]);
        let admitted = ViewportScene::decode(frame, &grant).map(|_| ());
        assert_eq!(
            admitted,
            if n == 2 {
                Ok(())
            } else {
                Err(SceneError::Control)
            }
        );
    }
}

#[test]
fn local_channels_and_control_indices_resolve_without_split_arithmetic() {
    let mut frame = three();
    let layer = frame
        .compare_lanes(density(2), density(0), CompareMode::SideBySide)
        .unwrap();
    let threshold = frame.layout.lanes()[1].layer(1).unwrap();
    frame.controls = Box::new([
        ViewportControl::Comparison(layer),
        ViewportControl::Threshold {
            layer: threshold,
            level: 0,
        },
    ]);
    let scene = ViewportScene::decode(frame, &policy()).unwrap();
    let frame = scene.frame();
    assert_eq!(
        scene.labels().take(3).collect::<Vec<_>>(),
        ["Lane 0", "Lane 1", "Lane 2"]
    );
    assert_eq!(layer, 6);
    assert_eq!(scene.shared_layers(), &frame.layers[6..]);
    assert!(matches!(
        frame.layers[6],
        RenderLayer::DualCompare {
            left: 4,
            right: 0,
            ..
        }
    ));
    scene
        .interaction(0, Action::Compare(CompareMode::SignedDifference))
        .unwrap();
    scene.interaction(1, Action::Threshold(0.9)).unwrap();
    for (i, lane) in frame.layout.lanes().iter().enumerate() {
        let density = lane.channel(0).unwrap();
        let color = lane.channel(1).unwrap();
        assert_eq!(lane.title(), format!("Lane {i}"));
        assert_eq!(lane.channel(2), None);
        assert_eq!(lane.layer(u8::MAX), None);
        assert_eq!(frame.channels[lane.channels()].len(), 2);
        assert_eq!(
            frame.layers[lane.layers()],
            [
                RenderLayer::Volume {
                    density,
                    tint: Some(color),
                    steps: 8
                },
                RenderLayer::MarchingTetrahedra {
                    channel: density,
                    color: Some(color),
                    threshold: 0.5
                },
            ]
        );
    }
}

#[test]
fn admission_rechecks_a_public_frame_after_packing() {
    for problem in 0..6 {
        let mut frame = three();
        frame
            .compare_lanes(density(0), density(1), CompareMode::SideBySide)
            .unwrap();
        let expected = match problem {
            0 => {
                frame.layers = frame.layers.into_vec().into_iter().take(5).collect();
                SceneError::Layers
            }
            1 => {
                frame.channels = frame.channels.into_vec().into_iter().take(5).collect();
                SceneError::Channels
            }
            2 | 3 => {
                let RenderLayer::Volume { density, tint, .. } = &mut frame.layers[0] else {
                    unreachable!()
                };
                if problem == 2 {
                    *density = 4;
                } else {
                    *tint = Some(3);
                }
                SceneError::Layer
            }
            4 => {
                frame.layers[6] = frame.layers[0].clone();
                SceneError::Layer
            }
            _ => {
                frame.layers[6] = RenderLayer::DualCompare {
                    left: 2,
                    right: 3,
                    mode: CompareMode::SideBySide,
                };
                SceneError::Layer
            }
        };
        assert_eq!(
            ViewportScene::decode(frame, &policy()).unwrap_err(),
            expected
        );
    }
}

#[test]
fn invalid_group_or_comparison_never_produces_a_partial_stack() {
    let bad = |right| {
        PairedView {
            left: lane(0),
            right,
        }
        .into_frame(grid())
        .err()
    };
    assert_eq!(bad(lane(0)), Some(SceneError::Labels));
    let mut other = lane(1);
    other.layers = Box::new([]);
    assert_eq!(bad(other), Some(SceneError::Layers));
    let mut other = lane(1);
    other.layers[0] = RenderLayer::Volume {
        density: 2,
        tint: None,
        steps: 1,
    };
    assert_eq!(bad(other), Some(SceneError::Layer));
    let mut frame = three();
    for invalid in [
        density(0),
        density(u8::MAX),
        LaneField {
            lane: 1,
            channel: 2,
        },
    ] {
        assert_eq!(
            frame.compare_lanes(density(0), invalid, CompareMode::SideBySide),
            Err(SceneError::Layer)
        );
        assert_eq!(frame.layers.len(), 6);
    }
    assert!(matches!(
        SceneFrame::grouped(grid(), Box::new([lane(0)])),
        Err(SceneError::Layers)
    ));
    let mut full = SceneFrame::grouped(grid(), (0..8).map(lane).collect()).unwrap();
    assert_eq!(
        full.compare_lanes(density(0), density(1), CompareMode::SideBySide),
        Err(SceneError::Layers)
    );
    ViewportScene::decode(full, &policy()).unwrap();
}

#[test]
fn asymmetric_lanes_charge_titles_and_reject_incompatible_units_before_editing() {
    let make = || {
        let mut left = lane(0);
        left.channels = left.channels.into_vec().into_iter().take(1).collect();
        left.layers = Box::new([RenderLayer::Volume {
            density: 0,
            tint: None,
            steps: 8,
        }]);
        let mut frame = PairedView {
            left,
            right: lane(1),
        }
        .into_frame(grid())
        .unwrap();
        let [left, right] = frame.layout.lanes() else {
            unreachable!()
        };
        assert_eq!((left.channels(), left.layers()), (0..1, 0..1));
        assert_eq!((right.channels(), right.layers()), (1..3, 1..3));
        let right_density = usize::from(right.channel(0).unwrap());
        frame.channels[right_density].unit = "K".into();
        let before = frame.layers.clone();
        let compare = |frame: &mut SceneFrame| {
            frame.compare_lanes(density(0), density(1), CompareMode::SignedDifference)
        };
        assert_eq!(compare(&mut frame), Err(SceneError::Layer));
        assert_eq!(frame.layers, before);
        frame.channels[right_density].unit = "1".into();
        assert_eq!(compare(&mut frame), Ok(3));
        frame
    };
    // Three fields with 12 samples each, four layers and two six-byte titles.
    let fields = 3 * (25 + 12 * 4 + 1) + 9 + 9 + 7;
    let bytes = 72 + 44 + 3 + fields + 4 * 12 + 2 * (4 + 6);
    let scene = ViewportScene::decode(make(), &grant(bytes)).unwrap();
    assert_eq!(scene.payload_bytes(), u64::from(bytes));
    assert!(matches!(
        scene.shared_layers(),
        [RenderLayer::DualCompare {
            left: 0,
            right: 1,
            ..
        }]
    ));
    assert_eq!(
        ViewportScene::decode(make(), &grant(bytes - 1)).unwrap_err(),
        SceneError::Bytes
    );
}

proptest! {
    #[test]
    fn arbitrary_local_references_never_spill_into_an_adjacent_lane(
        count in 2usize..=8, index in 0usize..8, source in prop_oneof![0..=3u8, any::<u8>()]
    ) {
        let mut lanes: Vec<_> = (0..count).map(lane).collect();
        let target = index % count;
        lanes[target].layers[0] = RenderLayer::Volume { density: source, tint: None, steps: 1 };
        let packed = SceneFrame::grouped(grid(), lanes.into());
        prop_assert_eq!(packed.is_ok(), source < 2);
        if let Ok(frame) = packed {
            let scene = ViewportScene::decode(frame, &policy()).unwrap();
            let lane = &scene.frame().layout.lanes()[target];
            let expected = lane.channel(source).unwrap();
            let RenderLayer::Volume { density, .. } = scene.frame().layers[lane.layers().start] else {
                unreachable!()
            };
            prop_assert_eq!(density, expected);
        }
    }
}

#[cfg(feature = "rlvr")]
mod paired_replay {
    use super::*;
    use core::{
        cell::Cell,
        num::{NonZeroU16, NonZeroU32},
    };
    use lupum::rlvr::{ForkGroup, ForkSpec, Transcript, ValidatedName, Verdict, Verifier};
    use lupum::{Presentation, prelude::*};
    use std::rc::Rc;

    #[derive(Default)]
    struct Probe {
        created: Cell<u32>,
        dropped: Cell<u32>,
        presented: Cell<u32>,
        inputs: Cell<[u64; 5]>,
        commits: Cell<[u64; 5]>,
    }

    struct Reading {
        value: u64,
        // Test instrumentation only. No solver decision reads this probe.
        probe: Rc<Probe>,
    }

    impl Forkable for Reading {
        type Error = ();
        fn try_fork(&self) -> Result<Self, ()> {
            Ok(Self {
                value: self.value,
                probe: self.probe.clone(),
            })
        }
    }

    struct Workspace(Rc<Probe>, usize);

    impl Workspace {
        fn acquire(base: &Reading) -> Result<Self, ()> {
            let probe = &base.probe;
            let created = probe.created.get();
            // The base plus two original lanes have been created. Only
            // the base may still hold a workspace during replay setup.
            if created >= 3 {
                assert_eq!(probe.dropped.get(), created - 1);
            }
            probe.created.set(created + 1);
            Ok(Self(probe.clone(), created as usize))
        }
    }

    impl Drop for Workspace {
        fn drop(&mut self) {
            self.0.dropped.set(self.0.dropped.get() + 1);
        }
    }

    struct Meter;

    impl Environment for Meter {
        type State = Reading;
        type Scratch = Workspace;
        type Action = u64;
        type Observation = u64;
        type Delta = u64;
        type Certificate = u64;
        type Error = ();
        type Refusal = ();

        fn step(
            current: &Reading,
            amount: &u64,
            scratch: &mut Workspace,
            ctx: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            ctx.work().charge(1).map_err(|_| ())?;
            let mut inputs = scratch.0.inputs.get();
            inputs[scratch.1] = *amount;
            scratch.0.inputs.set(inputs);
            let next = current.value.checked_add(*amount).ok_or(())?;
            Ok(Proposal::accept(next, next, current.value))
        }

        fn commit(state: &mut Reading, scratch: &mut Workspace, next: u64) {
            let mut commits = scratch.0.commits.get();
            commits[scratch.1] = next;
            scratch.0.commits.set(commits);
            state.value = next;
        }
    }

    impl Verifier<Meter> for Meter {
        type Memory = ();
        type Error = ();

        fn verify(
            &self,
            action: &u64,
            outcome: &Outcome<Meter>,
            _: &Transcript,
            _: &(),
            _: &mut lupum::rlvr::Rubric<'_>,
            ctx: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), ()> {
            ctx.work().charge(1).map_err(|_| ())?;
            let StepOutcome::Accepted {
                observation,
                certificate,
                ..
            } = outcome
            else {
                return Err(());
            };
            let passed = certificate.checked_add(*action) == Some(*observation);
            Verdict::new(passed, 100, outcome.spent_work() + ctx.spent_work())
                .map(|verdict| (verdict, ()))
                .map_err(|_| ())
        }
    }

    #[test]
    fn paired_display_does_not_retain_training_scratch_or_extract_during_replay() {
        let probe = Rc::<Probe>::default();
        let state = Reading {
            value: 10,
            probe: probe.clone(),
        };
        let scratch = Workspace::acquire(&state).unwrap();
        let mut base =
            EnvAppBuilder::<Meter>::new(state, scratch, Limits::new(1, 4, 64).unwrap(), 1);
        base.add_view(ViewId::DEFAULT, |source, _, ctx| {
            let Presentation::Committed(state) = source else {
                return Err(());
            };
            ctx.work().charge(1).map_err(|_| ())?;
            state.probe.presented.set(state.probe.presented.get() + 1);
            let reading = Telemetry {
                lane: None,
                name: format!("reading {}", state.value).into(),
                unit: "1".into(),
                value: TelemetryValue::U64(state.value),
            };
            let mut frame = SceneFrame::new(MeshSource::Screen, Box::new([]), Box::new([]));
            frame.telemetry = Box::new([reading]);
            Ok(frame)
        })
        .unwrap();
        let base = base.build().unwrap();
        let spec = ForkSpec {
            task: ValidatedName::new("meter").unwrap(),
            seed: 7,
            lanes: NonZeroU16::new(2).unwrap(),
            gate_mode: lupum::rlvr::GateMode::LatestStep,
            max_record_bytes: NonZeroU32::new(128).unwrap(),
        };
        let run = CancelSignal::NEVER;
        let mut group =
            ForkGroup::new_with_factory(&base, spec, &Meter, Workspace::acquire, run).unwrap();
        group.step(0, &1, run).unwrap();
        group.step(1, &2, run).unwrap();
        assert_eq!(probe.presented.get(), 0);
        let mut credits = 4;
        let mut request = |index, title: &str| {
            let frame = group
                .present(index, &ViewRequest::default(), &mut credits, run)
                .unwrap();
            ViewLane {
                telemetry: frame.telemetry,
                title: title.into(),
                channels: frame.channels,
                layers: frame.layers,
            }
        };
        let pair = PairedView {
            left: request(0, "Control"),
            right: request(1, "Driven"),
        };
        let frame = pair.into_frame(MeshSource::Screen).unwrap();
        let policy = policy().verify_telemetry(|_, entry| {
            matches!(
                (entry.lane, entry.name.as_ref(), entry.value),
                (Some(0), "reading 11", TelemetryValue::U64(11))
                    | (Some(1), "reading 12", TelemetryValue::U64(12))
            )
        });
        let scene = ViewportScene::decode(frame, &policy).unwrap();
        let batch = group.finish(&[&[1], &[2]], run).unwrap();
        assert_eq!(batch.lanes().len(), scene.frame().layout.lanes().len());
        assert_eq!(probe.presented.get(), 2);
        assert_eq!(probe.inputs.get(), [0, 1, 2, 1, 2]);
        assert_eq!(probe.commits.get(), [0, 11, 12, 11, 12]);
        assert_eq!(credits, 0);
        assert_eq!((probe.created.get(), probe.dropped.get()), (5, 4));
        drop(base);
        assert_eq!(probe.dropped.get(), 5);
    }

    fn meter() -> (EnvApp<Meter>, ForkSpec, Rc<Probe>) {
        let probe = Rc::<Probe>::default();
        let state = Reading {
            value: 10,
            probe: probe.clone(),
        };
        let scratch = Workspace::acquire(&state).unwrap();
        let base = EnvAppBuilder::new(state, scratch, Limits::new(1, 4, 64).unwrap(), 0)
            .build()
            .unwrap();
        let spec = ForkSpec {
            task: ValidatedName::new("meter").unwrap(),
            seed: 7,
            lanes: NonZeroU16::new(16).unwrap(),
            gate_mode: lupum::rlvr::GateMode::AllSteps,
            max_record_bytes: NonZeroU32::new(128).unwrap(),
        };
        (base, spec, probe)
    }

    #[test]
    fn sixteen_lanes_share_one_scratch_through_every_replay() {
        let (base, spec, probe) = meter();
        let run = CancelSignal::NEVER;
        let scratch = Workspace::acquire(base.state()).unwrap();
        let mut lanes = ForkGroup::new(&base, spec, &Meter, scratch, run).unwrap();
        let actions = core::array::from_fn::<_, 16, _>(|i| [i as u64 + 1]);
        let training = allocation_counter::measure(|| {
            for (i, action) in actions.iter().enumerate().rev() {
                lanes.step(i as u16, &action[0], run).unwrap();
                assert_eq!(
                    lanes.lane(i as u16).unwrap().app().state().value,
                    11 + i as u64
                );
            }
        });
        assert_eq!((training.count_total, training.bytes_total), (0, 0));
        assert_eq!((probe.created.get(), probe.dropped.get()), (2, 0));

        let logs = actions.each_ref().map(|log| log.as_slice());
        let mut batch = None;
        let replay = allocation_counter::measure(|| {
            batch = Some(lanes.finish(&logs, run).unwrap());
        });
        let batch = batch.unwrap();
        assert_eq!(batch.lanes().len(), 16);
        assert_eq!(
            replay.bytes_total,
            core::mem::size_of_val(batch.lanes()) as u64
        );
        assert_eq!((probe.created.get(), probe.dropped.get()), (2, 1));
        assert_eq!(base.state().value, 10);
        drop(base);
        assert_eq!(probe.dropped.get(), 2);
    }

    #[test]
    fn capturing_factory_releases_all_work_on_partial_failure() {
        let (base, spec, probe) = meter();
        let mut calls = 0;
        let group = ForkGroup::new_with_factory(
            &base,
            spec,
            &Meter,
            |state| {
                calls += 1;
                if calls == 3 {
                    return Err(());
                }
                Workspace::acquire(state)
            },
            CancelSignal::NEVER,
        );
        assert!(matches!(
            group.err(),
            Some(lupum::rlvr::BatchError::Scratch { lane: 2, cause: () })
        ));
        assert_eq!(calls, 3);
        assert_eq!((probe.created.get(), probe.dropped.get()), (3, 2));
        assert_eq!(base.steps_left(), 1);
    }
}

fn reading(id: usize, lane: Option<u8>) -> Telemetry {
    Telemetry {
        lane,
        name: format!("heat {id}").into(),
        unit: "J".into(),
        value: TelemetryValue::U64(id as u64),
    }
}

#[test]
fn eighty_unique_names_and_all_sixteen_layers_fit_without_admission_allocations() {
    let mut frame = SceneFrame::grouped(grid(), (0..8).map(lane).collect()).unwrap();
    frame.telemetry = (0..MAX_TELEMETRY)
        .rev()
        .map(|id| reading(id, Some((id % 8) as u8)))
        .collect();
    let host = grant(16_384).verify_telemetry(
        |_, t| matches!(t.value, TelemetryValue::U64(id) if t.lane == Some((id % 8) as u8)),
    );
    let allocations = allocation_counter::measure(|| {
        let scene = ViewportScene::decode(frame, &host).unwrap();
        let frame = scene.frame();
        assert_eq!(frame.channels.len(), MAX_CHANNELS);
        assert_eq!(frame.layers.len(), MAX_LAYERS);
        assert_eq!(frame.telemetry.len(), MAX_TELEMETRY);
        assert_eq!(frame.telemetry[0].value, TelemetryValue::U64(63));
    });
    assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
}

#[test]
fn assigning_telemetry_to_a_local_lane_cannot_override_packing() {
    let group = |lane| {
        let lane = |title: &str, id| ViewLane {
            title: title.into(),
            channels: Box::new([]),
            layers: Box::new([]),
            telemetry: Box::new([reading(id, lane)]),
        };
        PairedView {
            left: lane("alpha", 0),
            right: lane("beta", 1),
        }
        .into_frame(MeshSource::Screen)
    };
    assert_eq!(group(Some(0)).err(), Some(SceneError::Telemetry));
    let mut missing = group(None).unwrap();
    missing.telemetry[1].lane = Some(0);
    let host = policy().verify_telemetry(|_, _| panic!("invalid grouping"));
    assert_eq!(
        ViewportScene::decode(missing, &host).unwrap_err(),
        SceneError::Layers
    );
}

#[test]
fn a_shared_overlay_cannot_backfill_a_truncated_lane() {
    let mut frame = three();
    let mut layers = frame.layers.into_vec();
    layers.pop();
    frame.layers = layers.into_boxed_slice();
    let prior = frame.layers.clone();
    let overlay = RenderLayer::Series1D(Series1D {
        name: "track".into(),
        x_unit: "s".into(),
        y_unit: "1".into(),
        x_origin: 0.0,
        x_stride: 1.0,
        scale_to_si: 1.0,
        y_offset_si: 0.0,
        range: [0.0, 1.0],
        exact_zero: true,
        time_base: None,
        style: SeriesStyle::Bars,
        data: SeriesData::Samples(Box::new([1.0])),
    });
    assert_eq!(frame.overlay(overlay), Err(SceneError::Layers));
    assert!(frame.layers == prior);
}

#[test]
fn shared_overlays_do_not_gain_access_to_lane_channels() {
    let mut frame = three();
    frame
        .compare_lanes(density(0), density(2), CompareMode::SideBySide)
        .unwrap();
    let mask = ShaderMask::new(
        1,
        1,
        1,
        MaskFormat::Rgba8([
            MaskChannel::Opacity,
            MaskChannel::Thermal,
            MaskChannel::Ridges,
            MaskChannel::Depth,
        ]),
        Box::new([0; 4]),
    )
    .unwrap();
    frame.overlay(RenderLayer::ShaderMask(mask)).unwrap();
    frame
        .overlay(RenderLayer::Series1D(Series1D {
            name: "trace".into(),
            x_unit: "s".into(),
            y_unit: "1".into(),
            x_origin: 0.0,
            x_stride: 1.0,
            scale_to_si: 1.0,
            y_offset_si: 0.0,
            range: [0.0, 2.0],
            exact_zero: true,
            time_base: None,
            style: SeriesStyle::Line,
            data: SeriesData::Samples(Box::new([0.0, 1.0])),
        }))
        .unwrap();
    assert_eq!(
        frame.overlay(frame.layers[0].clone()),
        Err(SceneError::Layer)
    );
    let scene = ViewportScene::decode(frame, &policy().allow_shader_mask(4)).unwrap();
    assert!(matches!(
        scene.shared_layers(),
        [
            RenderLayer::DualCompare { .. },
            RenderLayer::ShaderMask(_),
            RenderLayer::Series1D(_)
        ]
    ));
}

proptest! {
    #[test]
    fn evidence_must_reference_a_real_lane_and_have_a_unique_name(
        count in 1..=65usize, owner in prop::option::of(0..=4u8), duplicate in 0..66usize,
    ) {
        let mut frame = three();
        frame.telemetry = (0..count).map(|id| reading(id, owner)).collect();
        frame.telemetry[count - 1].name = format!("heat {duplicate}").into();
        let ok = count <= MAX_TELEMETRY && owner.is_none_or(|lane| lane < 3) && duplicate >= count - 1;
        let host = grant(16_384).verify_telemetry(move |_, _| {
            assert!(ok);
            true
        });
        prop_assert_eq!(ViewportScene::decode(frame, &host).is_ok(), ok);
    }
}

#[test]
fn grouped_builders_retain_the_partition_and_return_stable_global_indices() {
    let mut builder = SceneBuilder::from_frame(three()).unwrap();
    assert_eq!(builder.add_layer(RenderLayer::Mesh), Err(SceneError::Layer));
    assert_eq!(
        builder.add_channel(lane(7).channels.into_vec().pop().unwrap()),
        Err(SceneError::Channels)
    );
    assert_eq!(
        builder.add_telemetry(reading(3, Some(3))),
        Err(SceneError::Telemetry)
    );
    assert_eq!(builder.add_telemetry(reading(2, Some(2))), Ok(0));
    assert_eq!(
        builder.compare_lanes(density(0), density(0), CompareMode::SideBySide),
        Err(SceneError::Layer)
    );
    let layer = builder
        .compare_lanes(density(0), density(1), CompareMode::SideBySide)
        .unwrap();
    assert_eq!(layer, 6);
    let id = builder
        .add_control(ViewportControl::Comparison(layer))
        .unwrap();
    let host = policy().verify_telemetry(|_, e| *e == reading(2, Some(2)));
    let scene = ViewportScene::decode(builder.build().unwrap(), &host).unwrap();
    assert_eq!(scene.frame().layout.lanes()[2].layers(), 4..6);
    scene
        .interaction(id, Action::Compare(CompareMode::SignedDifference))
        .unwrap();
}
