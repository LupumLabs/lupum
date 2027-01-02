//! Ordinary geometry and typed controls share the viewport policy.
#![cfg(feature = "viewport")]

use lupum::viewport::*;
use proptest::prelude::*;

fn triangle() -> Mesh {
    let mut mesh = Mesh::new(
        PrimitiveTopology::TriangleList,
        Box::new([
            Vec3::ZERO,
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
        ]),
    );
    mesh.indices = Some(Indices::U16(Box::new([0, 1, 2])));
    mesh.normals = Some(Box::new([Vec3::new(0.0, 0.0, 1.0); 3]));
    mesh.uv_0 = Some(Box::new([
        Vec2::new(0.0, 0.0),
        Vec2::new(1.0, 0.0),
        Vec2::new(0.0, 1.0),
    ]));
    mesh.colors = Some(Box::new([LinearRgba::new(1.0, 0.5, 0.0, 1.0); 3]));
    mesh
}

fn interactive() -> SceneFrame {
    let mut frame = SceneFrame::from_mesh(triangle());
    frame.controls = Box::new([
        ViewportControl::Camera,
        ViewportControl::Layers,
        ViewportControl::Timeline {
            time_base: None,
            frames: 10,
            saved_times: Box::new([0.0, 0.25, 0.5]),
        },
        ViewportControl::Parameter {
            name: "eta".into(),
            unit: "m^2/s".into(),
            range: [0.0, 2.0],
            value: 0.5,
        },
    ]);
    frame
}

fn policy() -> ViewportPolicy {
    ViewportPolicy::new(4096, 32).allow_controls()
}

#[test]
fn the_last_attribute_label_and_saved_time_must_fit_the_grant() {
    // Frame and layer, controls and their payloads, mesh and typed buffers.
    let bytes =
        (72 + 44 + 12) + (4 * 20 + 3 * 4 + 3 + 5 + 3 * 8) + (48 + 3 * (12 + 12 + 8 + 16 + 2));
    let admit = |bytes| {
        ViewportScene::decode(
            interactive(),
            &ViewportPolicy::new(bytes, 1).allow_controls(),
        )
    };
    assert_eq!(admit(bytes).unwrap().payload_bytes(), u64::from(bytes));
    assert_eq!(admit(bytes - 1).unwrap_err(), SceneError::Bytes);
}

#[test]
fn attributes_and_indices_are_checked_even_when_hidden() {
    let scene = ViewportScene::decode(SceneFrame::from_mesh(triangle()), &policy()).unwrap();
    assert_eq!(scene.display_items(), 1);
    let mut wide = triangle();
    wide.indices = Some(Indices::U32(Box::new([0, 1, 2])));
    let wide = ViewportScene::decode(SceneFrame::from_mesh(wide), &policy()).unwrap();
    assert_eq!(wide.payload_bytes(), scene.payload_bytes() + 6);
    for case in 0..7 {
        let mut mesh = triangle();
        let error = match case {
            0 => {
                mesh.normals = Some(Box::new([Vec3::ONE; 3]));
                SceneError::Attribute
            }
            1 => {
                mesh.colors = Some(Box::new([]));
                SceneError::Attribute
            }
            2 => {
                mesh.uv_0.as_mut().unwrap()[0].x = f32::NAN;
                SceneError::Attribute
            }
            3 => {
                mesh.indices = Some(Indices::U16(Box::new([0, 1])));
                SceneError::MeshLimit
            }
            4 => {
                mesh.indices = Some(Indices::U32(Box::new([0, 1, u32::MAX])));
                SceneError::Index
            }
            5 => {
                mesh.positions[1] = Vec3::ZERO;
                SceneError::Simplex
            }
            _ => {
                mesh.positions[2].z = f32::INFINITY;
                SceneError::Vertices
            }
        };
        let mut frame = SceneFrame::from_mesh(mesh);
        frame.spatial.visibility = Visibility::Hidden;
        assert_eq!(ViewportScene::decode(frame, &policy()).unwrap_err(), error);
    }
}

#[test]
fn control_declarations_fail_closed_before_display() {
    let baseline = ViewportPolicy::new(4096, 32);
    assert_eq!(
        ViewportScene::decode(interactive(), &baseline).unwrap_err(),
        SceneError::Unsupported
    );
    for bad in [
        ViewportControl::Slice(0),
        ViewportControl::Comparison(0),
        ViewportControl::Threshold { layer: 2, level: 0 },
        ViewportControl::Timeline {
            time_base: None,
            frames: 0,
            saved_times: Box::new([]),
        },
        ViewportControl::Timeline {
            time_base: None,
            frames: 8,
            saved_times: Box::new([1.0, 1.0]),
        },
        ViewportControl::Timeline {
            time_base: None,
            frames: 8,
            saved_times: Box::new([0.5, f64::NAN]),
        },
        ViewportControl::Parameter {
            name: "eta".into(),
            unit: "m".into(),
            range: [0.0, 1.0],
            value: 0.2,
        },
    ] {
        let mut frame = interactive();
        frame.controls[0] = bad;
        assert_eq!(
            ViewportScene::decode(frame, &policy()).unwrap_err(),
            SceneError::Control
        );
    }
}

#[test]
fn camera_playback_saved_times_and_parameters_have_disjoint_domains() {
    use Action::*;
    let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
    for (id, action) in [
        (0, Reset),
        (
            0,
            Orbit {
                yaw: 1.0,
                pitch: -0.5,
            },
        ),
        (1, LayerMask(1)),
        (2, Play),
        (2, Pause),
        (2, Step),
        (2, Seek(9)),
        (2, SavedFrame(2)),
        (2, SavedTime(0.25)),
        (3, Parameter(0.0)),
        (3, Parameter(2.0)),
    ] {
        let event = scene.interaction(id, action).unwrap();
        assert_eq!((event.control(), event.action()), (id, action));
    }
    for (id, action) in [
        (
            0,
            Orbit {
                yaw: f32::NAN,
                pitch: 0.0,
            },
        ),
        (
            0,
            Orbit {
                yaw: 0.0,
                pitch: 2.0,
            },
        ),
        (1, LayerMask(2)),
        (2, Seek(10)),
        (2, SavedFrame(3)),
        (2, SavedTime(0.26)),
        (2, SavedTime(f64::NAN)),
        (3, Parameter(2.1)),
        (3, Play),
        (4, Reset),
    ] {
        assert_eq!(scene.interaction(id, action), Err(SceneError::Control));
    }
}

#[test]
fn a_saved_time_accepted_by_the_scene_can_still_exceed_the_solver_horizon() {
    let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
    let binding = ControlBinding::Timeline {
        frames: 2,
        map: Box::new(Some),
    };
    for action in [Action::SavedFrame(2), Action::SavedTime(0.5)] {
        assert!(scene.interaction(2, action).is_ok());
        assert_eq!(scene.bind(2, action, &binding), Err(SceneError::Control));
    }
}

#[test]
fn the_timeline_maps_only_supported_commands_and_exact_saved_samples() {
    let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
    let binding = ControlBinding::Timeline {
        frames: 3,
        map: Box::new(|command| (!matches!(command, Playback::Play)).then_some(command)),
    };
    assert_eq!(binding.resolve(Action::Step), Ok(Playback::Step));
    assert_eq!(
        scene.bind(2, Action::Seek(2), &binding),
        Ok(Playback::Seek(2))
    );
    for action in [Action::SavedTime(0.5), Action::SavedFrame(2)] {
        assert_eq!(binding.resolve(action), Err(SceneError::Control));
        assert_eq!(
            scene.bind(2, action, &binding),
            Ok(Playback::Saved {
                index: 2,
                seconds: 0.5
            })
        );
    }
    for action in [
        Action::Play,
        Action::Seek(3),
        Action::SavedTime(0.1),
        Action::SavedFrame(3),
    ] {
        assert_eq!(scene.bind(2, action, &binding), Err(SceneError::Control));
    }
    assert_eq!(
        scene.bind(3, Action::Step, &binding),
        Err(SceneError::Control)
    );
}

#[test]
fn a_parameter_cannot_be_retargeted_by_reordering_or_changing_units() {
    let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
    for (name, unit) in [("power", "m^2/s"), ("eta", "cm^2/s")] {
        let binding = ControlBinding::Parameter {
            name,
            unit,
            range: [0.0, 1.0],
            map: Box::new(|_| panic!("wrong quantity")),
        };
        assert_eq!(
            scene.bind(3, Action::Parameter(0.5), &binding),
            Err(SceneError::Control)
        );
    }
}

proptest! {
    #[test]
    fn bindings_intersect_solver_and_display_ranges(bits in any::<u64>()) {
        #[derive(Debug, PartialEq)]
        enum Command { Diffusivity(f64) }
        let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
        let binding = ControlBinding::Parameter {
            name: "eta", unit: "m^2/s", range: [-1.0, 1.0], map: Box::new(Command::Diffusivity),
        };
        let value = f64::from_bits(bits);
        let input = Action::Parameter(value);
        let expected = |range: core::ops::RangeInclusive<f64>| range.contains(&value)
            .then_some(Command::Diffusivity(value)).ok_or(SceneError::Control);
        prop_assert_eq!(binding.resolve(input), expected(-1.0..=1.0));
        prop_assert_eq!(scene.bind(3, input, &binding), expected(0.0..=1.0));
    }

    #[test]
    fn invalid_parameter_declarations_never_dispatch(lo in any::<u64>(), hi in any::<u64>()) {
        let (lo, hi) = (f64::from_bits(lo), f64::from_bits(hi));
        let binding = ControlBinding::Parameter {
            name: "power", unit: "W", range: [lo, hi], map: Box::new(|x| x),
        };
        prop_assert_eq!(binding.resolve(Action::Parameter(lo)).is_ok(), lo < hi && (hi-lo).is_finite());
    }

    #[test]
    fn line_and_point_lists_require_in_range_indices(line in any::<bool>(), ids in prop::collection::vec(0u16..4,0..12)) {
        let topology = if line { PrimitiveTopology::LineList } else { PrimitiveTopology::PointList };
        let mut mesh = triangle();
        mesh.primitive_topology = topology;
        let valid = !ids.is_empty() && ids.iter().all(|&v| v<3)
            && (!line || (ids.len().is_multiple_of(2) && ids.chunks(2).all(|s| s[0]!=s[1])));
        mesh.indices = Some(Indices::U16(ids.into()));
        prop_assert_eq!(ViewportScene::decode(SceneFrame::from_mesh(mesh), &policy()).is_ok(),valid);
    }

    #[test]
    fn arbitrary_binary64_parameters_never_bypass_range(bits in any::<u64>()) {
        let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
        let value = f64::from_bits(bits);
        prop_assert_eq!(scene.interaction(3,Action::Parameter(value)).is_ok(),(0.0..=2.0).contains(&value));
    }
}

#[cfg(feature = "host")]
mod host {
    use super::*;
    use lupum::HostPolicy;
    use lupum::{
        CancelSignal, Capability, CapabilitySet, DefinitionError, EnvAppBuilder, Environment,
        Limits, Manifest, Operation, Presentation, Proposal, Rollout, RolloutError, StepContext,
    };
    use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};

    const NAME: &str = "demo.spin";
    struct Demo;

    #[derive(serde::Deserialize)]
    enum Request {
        Start,
    }

    enum Command {
        Start,
        Advance,
    }

    impl From<Request> for Command {
        fn from(_: Request) -> Self {
            Self::Start
        }
    }

    impl Environment for Demo {
        type State = u8;
        type Scratch = ();
        type Action = Command;
        type Delta = u8;
        type Observation = u8;
        type Certificate = ();
        type Refusal = ();
        type Error = ();

        fn step(
            current: &u8,
            command: &Command,
            _: &mut (),
            _: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            let next = match command {
                Command::Start => 0,
                Command::Advance => current.checked_add(1).ok_or(())?,
            };
            Ok(Proposal::accept(next, next, ()))
        }

        fn commit(current: &mut u8, _: &mut (), next: u8) {
            *current = next;
        }
    }

    fn extract(
        source: Presentation<'_, Demo>,
        request: &ViewRequest,
        ctx: &mut StepContext<'_>,
    ) -> Result<SceneFrame, ()> {
        ctx.work().charge(1).map_err(|_| ())?;
        let next = match source {
            Presentation::Committed(current) | Presentation::Refused { current, .. } => current,
            Presentation::Pending { delta, .. } => delta,
        };
        let mut frame = interactive();
        let MeshSource::Mesh(mesh) = &mut frame.mesh else {
            return Err(());
        };
        mesh.positions[0].z = f32::from(*next) + f32::from(request.view.0);
        Ok(frame)
    }

    impl Operation for Demo {
        type Input = Request;

        fn manifest() -> Result<Manifest, DefinitionError> {
            Manifest::new(NAME, CapabilitySet::EMPTY, Limits::new(16, 100, 256)?)
        }
    }

    fn session(policy: ViewportPolicy) -> Rollout<Demo> {
        bound_session(policy, ViewId::DEFAULT, playback())
    }

    fn playback() -> ControlBinding<Command> {
        let permitted = Playback::Step;
        ControlBinding::Timeline {
            frames: 10,
            map: Box::new(move |event| (event == permitted).then_some(Command::Advance)),
        }
    }

    fn bound_session(
        policy: ViewportPolicy,
        bound: ViewId,
        binding: ControlBinding<Command>,
    ) -> Rollout<Demo> {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("display").unwrap());
        grant.capabilities =
            CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]);
        grant.tool_policy = ToolPolicy::allow_only([NAME], 256).unwrap();
        let host = HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap();
        let limits = Demo::manifest().unwrap().limits();
        let mut app = EnvAppBuilder::<Demo>::new(0, (), limits, 2);
        app.add_view(ViewId::DEFAULT, extract).unwrap();
        app.add_view(ViewId(1), extract).unwrap();
        let app = app.build().unwrap();
        let mut bindings = ControlBindings::for_view(bound);
        bindings.insert(2, binding).unwrap();
        Rollout::trusted_native_with_viewport(NAME, app, &host, limits, policy, bindings).unwrap()
    }

    #[test]
    fn identical_controls_in_another_extractor_cannot_invoke_the_grant() {
        let forbidden = ControlBinding::Timeline {
            frames: 10,
            map: Box::new(|_| panic!("called the other view's mapping")),
        };
        let mut run = bound_session(policy(), ViewId(1), forbidden);
        let revision = run
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert!(matches!(
            run.interact(&revision, 2, Action::Step),
            Err(RolloutError::Control)
        ));
        assert_eq!(run.receipt().unwrap().revision(), &revision);
    }

    #[test]
    fn renderer_interactions_need_the_exact_current_owner_and_cannot_be_replayed_as_json() {
        let mut run = session(policy());
        let a = run
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let other = session(policy())
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert!(matches!(run.capture(&a), Err(RolloutError::Capture)));
        assert!(
            run.displayed()
                .unwrap()
                .interaction(2, Action::Play)
                .is_ok()
        );
        assert!(matches!(
            run.interact(&a, 2, Action::Play),
            Err(RolloutError::Control)
        ));
        assert_eq!(run.receipt().unwrap().revision(), &a);
        assert!(matches!(
            run.interact(&other, 2, Action::Step),
            Err(RolloutError::Stale)
        ));
        assert!(matches!(
            run.interact(&a, 3, Action::Step),
            Err(RolloutError::Control)
        ));
        assert!(matches!(
            run.prepare(r#"{"Renderer":{"control":2,"action":"Step"}}"#),
            Err(RolloutError::Input)
        ));
        assert!(matches!(
            run.prepare(r#""Advance""#),
            Err(RolloutError::Input)
        ));
        drop(run.interact(&a, 2, Action::Step).unwrap());
        assert_eq!(
            run.interact(&a, 2, Action::Step)
                .unwrap()
                .commit()
                .unwrap()
                .json(),
            "1"
        );
        assert!(matches!(
            run.interact(&a, 2, Action::Step),
            Err(RolloutError::Stale)
        ));
        assert_eq!(run.steps_left(), 7);
    }

    #[test]
    fn previews_are_read_only_and_another_view_cannot_reuse_a_control_grant() {
        let mut run = session(policy().allow_capture(1));
        let mut credits = 12;
        let primary = ViewRequest::default();
        let other = ViewRequest::new(ViewId(1));
        let pending = run.prepare(r#""Start""#).unwrap();
        let cancel = CancelSignal::NEVER;
        for request in [&primary, &other, &primary] {
            pending.present(request, &mut credits, cancel).unwrap();
            assert!(pending.staged_scene().is_none());
        }
        let staged = pending
            .stage_presentation(&other, &mut credits, cancel)
            .unwrap();
        let revision = staged.commit().unwrap().revision().clone();
        let remaining = (run.steps_left(), run.work_left());
        for request in [&other, &primary] {
            run.present(request, &mut credits, cancel).unwrap();
        }
        assert_eq!(credits, 0);
        assert_eq!((run.steps_left(), run.work_left()), remaining);
        assert_eq!(run.receipt().unwrap().revision(), &revision);
        assert!(matches!(
            run.interact(&revision, 2, Action::Step),
            Err(RolloutError::Control)
        ));
        assert!(run.capture(&revision).is_ok());
    }

    fn height(scene: &ViewportScene) -> f32 {
        let MeshSource::Mesh(mesh) = &scene.frame().mesh else {
            panic!("expected triangle")
        };
        mesh.positions[0].z
    }

    #[test]
    fn matching_view_authorizes_its_displayed_controls() {
        let other = ViewRequest::new(ViewId(1));
        let mut run = bound_session(policy(), other.view, playback()).require_presentation(other);
        let mut credits = 6;
        let cancel = CancelSignal::NEVER;
        let first = run
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&other, &mut credits, cancel)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let preview = run
            .present(&ViewRequest::default(), &mut credits, cancel)
            .unwrap();
        assert_eq!(height(&preview), 0.0);
        assert_eq!(height(run.displayed().unwrap()), 1.0);
        let next = run
            .interact(&first, 2, Action::Step)
            .unwrap()
            .stage_presentation(&other, &mut credits, cancel)
            .unwrap();
        assert_eq!(height(next.staged_scene().unwrap()), 2.0);
        next.commit().unwrap();
        assert_eq!(height(run.displayed().unwrap()), 2.0);
        assert_eq!(credits, 0);
    }

    #[test]
    fn commit_requires_the_exact_staged_view_even_after_a_successful_preview() {
        let mut required = ViewRequest::default();
        required.frame_range = Some([0, 1]);
        let mut run = session(policy()).require_presentation(required);
        let cancel = CancelSignal::NEVER;
        let input = r#""Start""#;
        assert!(matches!(
            run.prepare(input).unwrap().commit(),
            Err(RolloutError::Evidence)
        ));
        let pending = run.prepare(input).unwrap();
        pending.present(&required, &mut 2, cancel).unwrap();
        assert!(matches!(pending.commit(), Err(RolloutError::Evidence)));
        for other in [ViewRequest::default(), ViewRequest::new(ViewId(1))] {
            let update = run
                .prepare(input)
                .unwrap()
                .stage_presentation(&other, &mut 2, cancel)
                .unwrap();
            assert!(matches!(update.commit(), Err(RolloutError::Evidence)));
        }
        assert!(run.receipt().is_none());
        assert!(run.displayed().is_none());
        let receipt = run
            .prepare(input)
            .unwrap()
            .stage_presentation(&required, &mut 2, cancel)
            .unwrap()
            .commit()
            .unwrap();
        let revision = receipt.revision().clone();
        assert_eq!(revision.number(), 1);
        let next = run.interact(&revision, 2, Action::Step).unwrap();
        assert!(matches!(next.commit(), Err(RolloutError::Evidence)));
        assert_eq!(run.receipt().unwrap().revision(), &revision);
        let approved = run
            .interact(&revision, 2, Action::Step)
            .unwrap()
            .stage_presentation(&required, &mut 2, cancel)
            .unwrap();
        assert_eq!(approved.commit().unwrap().json(), "1");
    }

    #[test]
    fn staged_evidence_cannot_override_a_negative_host_decision() {
        let mut run = session(policy())
            .require_presentation(ViewRequest::default())
            .verify_evidence(|e| {
                assert!(e.presentation.is_some());
                false
            });
        let pending = run
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap();
        assert!(matches!(pending.commit(), Err(RolloutError::Evidence)));
        assert!(run.receipt().is_none());
        assert!(run.displayed().is_none());
    }

    #[test]
    fn capture_is_bounded_and_pinned_to_a_committed_revision() {
        let mut run = session(policy().allow_capture(1));
        let a = run
            .prepare(r#""Start""#)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert_eq!(height(run.displayed().unwrap()), 0.0);
        let b = run
            .interact(&a, 2, Action::Step)
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert!(matches!(run.capture(&a), Err(RolloutError::Stale)));
        assert_eq!(height(run.capture(&b).unwrap()), 1.0);
        assert!(matches!(run.capture(&b), Err(RolloutError::Capture)));
        assert_eq!(run.receipt().unwrap().revision(), &b);
    }
}

fn catalog(name: &str, options: u32, selected: u32) -> ViewportControl {
    ViewportControl::Choice {
        name: name.into(),
        options,
        selected,
    }
}

#[test]
fn a_captured_choice_catalog_is_bound_once_and_cannot_be_retargeted() {
    let mut builder = SceneBuilder::from_frame(interactive()).unwrap();
    let index = builder.add_control(catalog("metric", 3, 2)).unwrap();
    let scene = ViewportScene::decode(builder.build().unwrap(), &policy()).unwrap();
    assert_eq!(
        scene.labels().collect::<Vec<_>>(),
        ["eta", "m^2/s", "metric"]
    );
    let mut grants = ControlBindings::default();
    let order = Box::new([17, 41, 29, 11]);
    grants
        .insert(
            index,
            ControlBinding::Choice {
                name: "metric",
                max_options: 4,
                map: Box::new(move |i| order.get(i as usize).copied()),
            },
        )
        .unwrap();
    let denied = |name, max_options| ControlBinding::Choice {
        name,
        max_options,
        map: Box::new(|_| panic!("mismatched catalog")),
    };
    for index in [index, u8::MAX] {
        assert_eq!(
            grants.insert(index, denied("other", 3)),
            Err(SceneError::Control)
        );
    }
    for binding in [denied("metric", 2), denied("other", 3)] {
        assert_eq!(
            scene.bind(index, Action::Choice(1), &binding),
            Err(SceneError::Control)
        );
    }
    let allocations = allocation_counter::measure(|| {
        let choose = |view, ordinal| grants.bind(view, &scene, index, Action::Choice(ordinal));
        assert_eq!(choose(ViewId::DEFAULT, 1), Ok(41));
        assert_eq!(choose(ViewId::DEFAULT, 2), Ok(29));
        assert_eq!(choose(ViewId(1), 1), Err(SceneError::Control));
        assert_eq!(choose(ViewId::DEFAULT, 3), Err(SceneError::Control));
        assert_eq!(choose(ViewId::DEFAULT, u32::MAX), Err(SceneError::Control));
    });
    assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
}

#[test]
fn controls_preserve_binary64_precision_and_reject_duplicate_names_across_kinds() {
    let mut builder = SceneBuilder::from_frame(interactive()).unwrap();
    builder.add_control(catalog("eta", 3, 2)).unwrap();
    assert_eq!(
        ViewportScene::decode(builder.build().unwrap(), &policy()).unwrap_err(),
        SceneError::Control
    );
    let gain = 3.0;
    let binding = ControlBinding::Parameter {
        name: "eta",
        unit: "m^2/s",
        range: [0.0, 2.0],
        map: Box::new(move |x| x * gain),
    };
    let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
    for value in [f64::from_bits(1), 1.0 + f64::EPSILON] {
        assert_eq!(
            scene.bind(3, Action::Parameter(value), &binding),
            Ok(value * gain)
        );
    }
}

#[test]
fn full_builder_tables_refuse_one_more_without_losing_prior_indices() {
    let mut builder = SceneBuilder::new(MeshSource::Mesh(triangle()));
    for i in 0..MAX_LAYERS {
        assert_eq!(builder.add_layer(RenderLayer::Mesh), Ok(i as u8));
    }
    assert_eq!(
        builder.add_layer(RenderLayer::Mesh),
        Err(SceneError::Layers)
    );
    for i in 0..MAX_CONTROLS {
        assert_eq!(builder.add_control(ViewportControl::Layers), Ok(i as u8));
    }
    assert_eq!(
        builder.add_control(ViewportControl::Camera),
        Err(SceneError::Control)
    );
    for i in 0..MAX_TELEMETRY {
        assert_eq!(
            builder.add_telemetry(Telemetry {
                lane: None,
                name: format!("n{i}").into(),
                unit: "1".into(),
                value: TelemetryValue::U64(i as u64),
            }),
            Ok(i as u8)
        );
    }
    assert_eq!(
        builder.add_telemetry(Telemetry {
            lane: None,
            name: "extra".into(),
            unit: "1".into(),
            value: TelemetryValue::U64(0),
        }),
        Err(SceneError::Telemetry)
    );
    let host = ViewportPolicy::new(8192, 128)
        .allow_controls()
        .verify_telemetry(|_, _| true);
    let scene = ViewportScene::decode(builder.build().unwrap(), &host).unwrap();
    assert_eq!(scene.frame().layers.len(), MAX_LAYERS);
    scene.interaction(15, Action::LayerMask(u16::MAX)).unwrap();
}

proptest! {
    #[test]
    fn choice_descriptors_and_requests_are_independently_bounded(
        n in 0..=MAX_OPTIONS+1, limit in 0..=MAX_OPTIONS+1, current in 0..=MAX_OPTIONS+1, request in 0..=MAX_OPTIONS+1
    ) {
        let mut builder = SceneBuilder::from_frame(interactive()).unwrap();
        let id = builder.add_control(catalog("series", n, current)).unwrap();
        let admitted = ViewportScene::decode(builder.build().unwrap(), &policy());
        let binding = ControlBinding::Choice { name: "series", max_options: limit, map: Box::new(Some) };
        prop_assert_eq!(admitted.is_ok(), current < n && n <= MAX_OPTIONS);
        prop_assert_eq!(binding.resolve(Action::Choice(request)).is_ok(),request < limit && limit <= MAX_OPTIONS);
        if let Ok(scene) = admitted {
            prop_assert_eq!(scene.bind(id, Action::Choice(request), &binding).ok(), (request < n && n <= limit && limit <= MAX_OPTIONS).then_some(request));
        }
    }
}
