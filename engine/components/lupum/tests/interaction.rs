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
    mesh.colors = Some(Box::new([Color::srgba(1.0, 0.5, 0.0, 1.0); 3]));
    mesh
}

fn interactive() -> SceneFrame {
    let mut frame = SceneFrame::from_mesh(triangle());
    frame.controls = Box::new([
        ViewportControl::Camera,
        ViewportControl::Layers,
        ViewportControl::Timeline {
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
    let bytes = (72 + 44 + 12) + (4 * 20 + 3 + 5 + 3 * 8) + (48 + 3 * (12 + 12 + 8 + 20 + 2));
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
            frames: 0,
            saved_times: Box::new([]),
        },
        ViewportControl::Timeline {
            frames: 8,
            saved_times: Box::new([1.0, 1.0]),
        },
        ViewportControl::Timeline {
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

proptest! {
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
    fn arbitrary_binary32_parameters_never_bypass_range(bits in any::<u32>()) {
        let scene = ViewportScene::decode(interactive(), &policy()).unwrap();
        let value = f32::from_bits(bits);
        prop_assert_eq!(scene.interaction(3,Action::Parameter(value)).is_ok(),(0.0..=2.0).contains(&value));
    }
}

#[cfg(feature = "host")]
mod host {
    use super::*;
    use lupum::beowulf::PolicyEnforcer;
    use lupum::view::{Frame, ViewError};
    use lupum::wolves::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
    use lupum::{
        Capability, CapabilitySet, Component, DefinitionError, Event, Limits, Manifest, Rollout,
        RolloutError, Step, Work,
    };

    const NAME: &str = "demo.spin";
    struct Demo;

    #[derive(serde::Deserialize)]
    enum Request {
        Start,
        #[serde(skip)]
        Renderer(Interaction),
    }

    impl From<Interaction> for Request {
        fn from(change: Interaction) -> Self {
            Self::Renderer(change)
        }
    }

    impl Component for Demo {
        type State = u8;
        type Input = Request;
        type Output = u8;
        type Error = ();

        fn manifest() -> Result<Manifest, DefinitionError> {
            Manifest::new(NAME, CapabilitySet::EMPTY, Limits::new(16, 100, 256)?)
        }

        fn compute(
            current: &u8,
            event: Event<'_, Request>,
            _: &mut Work<'_>,
        ) -> Result<Step<u8, u8>, ()> {
            let next = match event {
                Event::Run(Request::Start) => 0,
                Event::Run(Request::Renderer(change)) if change.action() == Action::Step => {
                    current + 1
                }
                _ => return Err(()),
            };
            let mut frame = interactive();
            let MeshSource::Mesh(mesh) = &mut frame.mesh else {
                return Err(());
            };
            mesh.positions[0].z = f32::from(next);
            Ok(Step::with_viewport(next, next, frame))
        }

        fn view(_: &u8, _: &mut Frame<'_>) -> Result<(), ViewError> {
            Ok(())
        }
    }

    fn session(policy: ViewportPolicy) -> Rollout<Demo> {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("display").unwrap());
        grant.capabilities =
            CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]);
        grant.tool_policy = ToolPolicy::allow_only([NAME], 256).unwrap();
        let host = PolicyEnforcer::new(grant, WolfgangConfig::strict_preset()).unwrap();
        Rollout::trusted_native_with_viewport(
            NAME,
            0,
            &host,
            Demo::manifest().unwrap().limits(),
            policy,
        )
        .unwrap()
    }

    #[test]
    fn renderer_interactions_need_the_exact_current_owner_and_cannot_be_replayed_as_json() {
        let mut run = session(policy());
        let a = run
            .prepare(r#""Start""#)
            .unwrap()
            .commit()
            .revision()
            .clone();
        let other = session(policy())
            .prepare(r#""Start""#)
            .unwrap()
            .commit()
            .revision()
            .clone();
        assert!(matches!(run.capture(&a), Err(RolloutError::Capture)));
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
        drop(run.interact(&a, 2, Action::Step).unwrap());
        assert_eq!(
            run.interact(&a, 2, Action::Step).unwrap().commit().json(),
            "1"
        );
        assert!(matches!(
            run.interact(&a, 2, Action::Step),
            Err(RolloutError::Stale)
        ));
        assert_eq!(run.steps_left(), 9);
    }

    #[test]
    fn capture_is_bounded_and_pinned_to_a_committed_revision() {
        fn height(scene: &ViewportScene) -> f32 {
            let MeshSource::Mesh(mesh) = &scene.frame().mesh else {
                panic!("expected triangle")
            };
            mesh.positions[0].z
        }
        let mut run = session(policy().allow_capture(1));
        let a = run
            .prepare(r#""Start""#)
            .unwrap()
            .commit()
            .revision()
            .clone();
        assert_eq!(height(run.scene().viewport().unwrap()), 0.0);
        let b = run
            .interact(&a, 2, Action::Step)
            .unwrap()
            .commit()
            .revision()
            .clone();
        assert!(matches!(run.capture(&a), Err(RolloutError::Stale)));
        assert_eq!(height(run.capture(&b).unwrap()), 1.0);
        assert!(matches!(run.capture(&b), Err(RolloutError::Capture)));
        assert_eq!(run.receipt().unwrap().revision(), &b);
    }
}
