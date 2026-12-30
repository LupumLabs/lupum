//! Native fixtures for the same binary32 contract used on Wasm.
#![cfg(feature = "viewport")]

use lupum::viewport::*;
use proptest::prelude::*;

fn policy() -> ViewportPolicy {
    ViewportPolicy::new(4 << 20, 2_000_000).extensions(Extensions {
        cell_shells: true,
        shell_color: true,
        isolines: true,
        planar_flux: true,
    })
}

fn field(name: &str, unit: &str, kind: FieldKind, site: FieldSite, count: usize) -> FieldChannel {
    let mut samples = vec![0.0; count];
    samples[0] = -0.5;
    FieldChannel {
        name: name.into(),
        unit: unit.into(),
        scale_to_si: 0.001,
        kind,
        site,
        range: [-1.0, 1.0],
        exact_zero: true,
        samples: samples.into(),
    }
}

fn slice(channel: u8) -> FieldSlice {
    FieldSlice {
        channel,
        axis: SliceAxis::Z,
        index: 0,
    }
}

fn volume(extents: [u32; 3]) -> SceneFrame {
    let [x, y, z] = extents.map(|v| v as usize);
    let cells = x * y * z;
    let faces = (x + 1) * y * z + x * (y + 1) * z + x * y * (z + 1);
    SceneFrame {
        layout: Layout::Overlay,
        spatial: Spatial::default(),
        controls: Box::new([]),
        mesh: MeshSource::Cubical(CubicalLattice {
            extents,
            spacing: [0.1; 3],
            mask: None,
        }),
        channels: Box::new([
            field("J", "A/m^2", FieldKind::Scalar, FieldSite::Cell, cells),
            field("Bz", "T", FieldKind::Scalar, FieldSite::Cell, cells),
            field("flux", "Wb", FieldKind::WhitneyTwo, FieldSite::Face, faces),
        ]),
        layers: Box::new([
            RenderLayer::MarchingTetrahedra {
                channel: 0,
                threshold: 0.5,
                color: Some(1),
            },
            RenderLayer::FieldlineRibbons {
                channel: 2,
                seeds: 8,
                steps: 16,
            },
        ]),
    }
}

fn sheet() -> SceneFrame {
    SceneFrame {
        layout: Layout::Overlay,
        spatial: Spatial::default(),
        controls: Box::new([]),
        mesh: MeshSource::Sheet(CubicalLattice {
            extents: [64, 64],
            spacing: [0.5, 0.25],
            mask: None,
        }),
        channels: Box::new([
            field("Az", "Wb/m", FieldKind::Scalar, FieldSite::Vertex, 65 * 65),
            field("Bz", "T", FieldKind::Scalar, FieldSite::Cell, 64 * 64),
        ]),
        layers: Box::new([
            RenderLayer::DivergingSlice(slice(1)),
            RenderLayer::Isolines {
                slice: slice(0),
                levels: Box::new([0.0]),
            },
        ]),
    }
}

fn refused(frame: SceneFrame, expected: SceneError) {
    assert_eq!(
        ViewportScene::decode(frame, &policy()).unwrap_err(),
        expected
    );
}

#[test]
fn mixed_sites_keep_the_seam_si_scale_and_signed_samples() {
    let scene = ViewportScene::decode(sheet(), &policy()).unwrap();
    let fields = &scene.frame().channels;
    assert_eq!(
        (fields[0].samples.len(), fields[1].samples.len()),
        (4225, 4096)
    );
    assert_eq!(
        f64::from(fields[1].samples[0]) * fields[1].scale_to_si,
        -0.0005
    );
    assert_eq!(scene.display_items(), 4096 + 2 * 4096);
    let mut frame = sheet();
    frame.channels[0].samples = vec![0.0; 4096].into();
    refused(frame, SceneError::Samples);
    let mut frame = sheet();
    frame.layers[0] = RenderLayer::DivergingSlice(FieldSlice {
        index: 1,
        ..slice(1)
    });
    refused(frame, SceneError::Layer);
}

#[test]
fn flux_blocks_dual_grid_and_color_are_separately_negotiated() {
    let run = || volume([32, 16, 16]);
    for (cell_shells, shell_color) in [(false, false), (true, false), (false, true)] {
        let limits = policy().extensions(Extensions {
            cell_shells,
            shell_color,
            isolines: true,
            planar_flux: false,
        });
        assert_eq!(
            ViewportScene::decode(run(), &limits).unwrap_err(),
            SceneError::Unsupported
        );
    }
    let scene = ViewportScene::decode(run(), &policy()).unwrap();
    assert_eq!(scene.frame().channels[2].samples.len(), 25_856);
    assert_eq!(
        scene.payload_bytes(),
        72 + 44 + 3 * 24 + 2 * 12 + 1 + 5 + 2 + 1 + 4 + 2 + 165 * 1024
    );
    assert_eq!(scene.display_items(), 12 * 31 * 15 * 15 + 8 * 16);
    let mut frame = run();
    frame.channels[1] = field(
        "Bz",
        "T",
        FieldKind::Scalar,
        FieldSite::Vertex,
        33 * 17 * 17,
    );
    refused(frame, SceneError::Layer);
    let mut frame = run();
    frame.channels[2].samples = vec![0.0; 3 * 8192].into();
    refused(frame, SceneError::Samples);
    refused(volume([2, 2, 1]), SceneError::Layer);
}

#[test]
fn bytes_and_derivative_work_have_independent_inclusive_ceilings() {
    let mut invalid = sheet();
    invalid.channels[0].samples[0] = f32::NAN;
    assert_eq!(
        ViewportScene::decode(invalid, &ViewportPolicy::new(1, 1)).unwrap_err(),
        SceneError::Bytes
    );
    let make = || {
        let mut frame = sheet();
        frame.layers = Box::new([RenderLayer::DivergingSlice(slice(1))]);
        frame
    };
    let bytes = 72 + 44 + 2 * 24 + 12 + 2 + 4 + 2 + 1 + (65 * 65 + 64 * 64) * 4;
    for (size, work, error) in [
        (bytes - 1, 4096, SceneError::Bytes),
        (bytes, 4095, SceneError::Work),
    ] {
        assert_eq!(
            ViewportScene::decode(make(), &ViewportPolicy::new(size, work)).unwrap_err(),
            error
        );
    }
    ViewportScene::decode(make(), &ViewportPolicy::new(bytes, 4096)).unwrap();
}

#[test]
fn paired_lanes_preserve_titles_and_refuse_incompatible_subtraction() {
    let mut frame = sheet();
    frame.layout = Layout::SideBySide {
        split_at: 1,
        titles: ["Control".into(), "Driven".into()],
    };
    frame.channels[0] = field("baseline", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    frame.layers[1] = RenderLayer::DualCompare {
        left: 0,
        right: 1,
        mode: CompareMode::SignedDifference,
    };
    let scene = ViewportScene::decode(frame, &policy()).unwrap();
    assert_eq!(
        scene.labels().take(2).collect::<Vec<_>>(),
        ["Control", "Driven"]
    );
    assert!(!format!("{scene:?}").contains("Control"));
    for mismatch in 0..4 {
        let mut frame = sheet();
        let left = field("baseline", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
        if mismatch != 0 {
            frame.channels[0] = left;
        }
        match mismatch {
            1 => frame.channels[0].scale_to_si = 1.0,
            2 => frame.channels[0].unit = "Wb".into(),
            3 => {
                frame.channels[0].range = [-f32::MAX, 0.0];
                frame.channels[1].range = [0.0, f32::MAX];
                frame.channels[1].samples.fill(0.0);
            }
            _ => {}
        }
        frame.layers[0] = RenderLayer::DualCompare {
            left: 0,
            right: 1,
            mode: CompareMode::SignedDifference,
        };
        refused(frame, SceneError::Layer);
    }
}

#[test]
fn untrusted_ledgers_require_independent_host_evidence() {
    let make = || {
        let mut frame = sheet();
        frame.channels = Box::new([field(
            "energy",
            "J",
            FieldKind::Scalar,
            FieldSite::Uniform,
            1,
        )]);
        frame.layers = Box::new([RenderLayer::TelemetryLedger(0)]);
        frame
    };
    refused(make(), SceneError::Provenance);
    let observed = Box::new(-0.5f32);
    let host = policy().verify_ledger(move |field| {
        field.name.as_ref() == "energy"
            && field.unit.as_ref() == "J"
            && field.scale_to_si == 0.001
            && field.samples[0] == *observed
    });
    ViewportScene::decode(make(), &host).unwrap();
    let mut forged = make();
    forged.channels[0].samples[0] = 0.0;
    assert_eq!(
        ViewportScene::decode(forged, &host).unwrap_err(),
        SceneError::Provenance
    );
}

fn complex(elements: Simplices) -> SceneFrame {
    let mut frame = sheet();
    frame.mesh = MeshSource::Simplicial(SimplicialMesh {
        vertices: Box::new([
            Vec3::ZERO,
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
            Vec3::new(0.0, 0.0, 1.0),
            Vec3::new(0.0, 0.0, -1.0),
        ]),
        elements,
    });
    frame.channels = Box::new([field(
        "rho",
        "kg/m^3",
        FieldKind::Scalar,
        FieldSite::Vertex,
        5,
    )]);
    frame.layers = Box::new([RenderLayer::MarchingTetrahedra {
        channel: 0,
        threshold: 0.0,
        color: None,
    }]);
    frame
}

#[test]
fn winding_incidence_and_signed_zero_are_checked_before_publication() {
    let valid = || {
        complex(Simplices::Tetrahedra(Box::new([
            [0, 1, 2, 3],
            [0, 2, 1, 4],
        ])))
    };
    let scene = ViewportScene::decode(valid(), &policy()).unwrap();
    assert_eq!(scene.display_items(), 4);
    let mut duplicate = valid();
    let MeshSource::Simplicial(mesh) = &mut duplicate.mesh else {
        unreachable!()
    };
    mesh.vertices[4] = Vec3::new(-0.0, 0.0, 0.0);
    refused(duplicate, SceneError::Vertices);
    for (tet, error) in [
        ([0, 2, 1, 3], SceneError::Simplex),
        ([0, 1, 1, 3], SceneError::Simplex),
        ([0, 1, 2, 5], SceneError::Index),
    ] {
        refused(complex(Simplices::Tetrahedra(Box::new([tet]))), error);
    }
    refused(
        complex(Simplices::Tetrahedra(Box::new([
            [0, 1, 2, 3],
            [1, 2, 0, 3],
        ]))),
        SceneError::Incidence,
    );
    refused(
        complex(Simplices::Triangles(Box::new([[0, 1, 2], [0, 1, 3]]))),
        SceneError::Incidence,
    );
    refused(
        complex(Simplices::Triangles(Box::new([
            [0, 1, 2],
            [1, 0, 3],
            [0, 1, 4],
        ]))),
        SceneError::Incidence,
    );
    refused(
        complex(Simplices::Triangles(Box::new([[0, 1, 2], [1, 0, 2]]))),
        SceneError::Simplex,
    );
    refused(
        complex(Simplices::Triangles(Box::new([[0, 1, 2]]))),
        SceneError::Layer,
    );
}

#[test]
fn hidden_scenes_still_pay_for_finite_valid_data() {
    for bad in 0..9 {
        let mut frame = volume([2, 2, 2]);
        frame.spatial.visibility = Visibility::Hidden;
        let MeshSource::Cubical(grid) = &mut frame.mesh else {
            unreachable!()
        };
        let error = match bad {
            0 => {
                grid.extents[2] = u32::MAX;
                SceneError::MeshLimit
            }
            1 => {
                grid.spacing[2] = f32::MAX;
                SceneError::Axis
            }
            2 => {
                grid.mask = Some(Box::new([2; 8]));
                SceneError::Mask
            }
            3 => {
                grid.mask = Some(Box::new([0; 7]));
                SceneError::Mask
            }
            4 => {
                frame.channels[1].name = "J".into();
                SceneError::Labels
            }
            5 => {
                frame.channels[0].scale_to_si = 0.0;
                SceneError::Domain
            }
            6 => {
                frame.channels[1].samples[2] = f32::NAN;
                SceneError::Domain
            }
            7 => {
                frame.channels[1].range = [0.1, 1.0];
                SceneError::Domain
            }
            _ => {
                frame.channels[2].site = FieldSite::Edge;
                SceneError::Layout
            }
        };
        refused(frame, error);
    }
}

#[test]
fn camera_and_spatial_contract_rejects_invalid_transforms_and_colors() {
    let camera = Camera3d {
        transform: Transform::from_xyz(1.0, 2.0, 3.0),
        projection: Projection::Perspective(PerspectiveProjection {
            fov: 1.0,
            aspect_ratio: 1.5,
            near: 0.01,
            far: 100.0,
        }),
    };
    let mut frame = sheet();
    frame.spatial.camera = Some(camera);
    frame.spatial.clear_color = Some(Color::srgba(0.2, 0.25, 0.3, 1.0));
    let scene = ViewportScene::decode(frame, &policy()).unwrap();
    assert_eq!(scene.frame().spatial.camera, Some(camera));
    for invalid in 0..5 {
        let mut frame = sheet();
        match invalid {
            0 => frame.spatial.transform.rotation = Quat::from_xyzw(0.0, 0.0, 0.0, 0.0),
            1 => frame.spatial.transform.scale.z = 0.0,
            2 => frame.spatial.transform.translation.y = f32::NAN,
            3 => frame.spatial.clear_color = Some(Color::linear_rgba(0.0, 0.0, 1.0, 1.1)),
            _ => {
                frame.spatial.camera = Some(Camera3d {
                    projection: Projection::Orthographic(OrthographicProjection {
                        scale: 1.0,
                        near: 1.0,
                        far: 1.0,
                    }),
                    ..camera
                })
            }
        }
        refused(frame, SceneError::Spatial);
    }
}

proptest! {
    #[test]
    fn exact_staggered_edge_and_face_lengths(x in 2u32..16, y in 2u32..16, z in 2u32..16, edges in any::<bool>(), excess in -1i32..=1) {
        let mut frame = volume([x,y,z]);
        let (site, kind, count) = if edges {
            (FieldSite::Edge, FieldKind::WhitneyOne, x*(y+1)*(z+1) + (x+1)*y*(z+1) + (x+1)*(y+1)*z)
        } else {
            (FieldSite::Face, FieldKind::WhitneyTwo, (x+1)*y*z + x*(y+1)*z + x*y*(z+1))
        };
        frame.channels[2] = field("flux","Wb",kind,site,(count as i32 + excess) as usize);
        frame.layers[1] = RenderLayer::WhitneyLic { slice: slice(2), steps: 8 };
        prop_assert_eq!(ViewportScene::decode(frame, &policy()).is_ok(), excess == 0);
    }
}

#[cfg(feature = "host")]
mod settlement {
    use super::*;
    use lupum::beowulf::PolicyEnforcer;
    use lupum::view::{Frame, ViewError};
    use lupum::wolves::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
    use lupum::{
        Capability, CapabilitySet, Component, DefinitionError, Event, Limits, Manifest, Rollout,
        RolloutError, Step, Work,
    };

    const NAME: &str = "physics.packet";

    struct Packet;

    impl Component for Packet {
        type State = u8;
        type Input = u8;
        type Output = String;
        type Error = ();

        fn manifest() -> Result<Manifest, DefinitionError> {
            Manifest::new(NAME, CapabilitySet::EMPTY, Limits::new(12, 3_000_000, 64)?)
        }

        fn compute(
            current: &u8,
            event: Event<'_, u8>,
            work: &mut Work<'_>,
        ) -> Result<Step<u8, String>, ()> {
            let Event::Run(&mode) = event else {
                return Err(());
            };
            let next = current + 1;
            if mode == 0 {
                return Ok(Step::new(next, next.to_string()));
            }
            if mode == 8 {
                return Ok(Step::new(next, "ordinary".into()));
            }
            let size = if mode == 1 { [96, 48, 24] } else { [2, 2, 2] };
            work.charge(8 * size.into_iter().product::<u32>())
                .map_err(|_| ())?;
            let mut frame = volume(size);
            let mut summary = next.to_string();
            match mode {
                2 => frame.channels[0].samples[0] = f32::NAN,
                3 => summary = "123-45-6789".into(),
                4 => frame.channels[1].name = "123-45-6789".into(),
                5 => summary = "broken".into(),
                7 => summary = "mixed".into(),
                _ => {}
            }
            Ok(Step::with_viewport(next, summary, frame))
        }

        fn view(visible: &String, frame: &mut Frame<'_>) -> Result<(), ViewError> {
            if visible == "mixed" {
                frame.metric("pressure", 3.0)?;
                return frame.control("axis", 3, 0);
            }
            if visible == "ordinary" {
                return frame.metric("time", 1.0);
            }
            if visible == "broken" {
                Err(ViewError::Samples)
            } else {
                Ok(())
            }
        }
    }

    fn session(viewport: Option<ViewportPolicy>) -> Rollout<Packet> {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("science").unwrap());
        grant.capabilities =
            CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
        grant.tool_policy = ToolPolicy::allow_only([NAME], 64).unwrap();
        let enforcer = PolicyEnforcer::new(grant, WolfgangConfig::strict_preset()).unwrap();
        let limits = Packet::manifest().unwrap().limits();
        if let Some(display) = viewport {
            Rollout::trusted_native_with_viewport(NAME, 0, &enforcer, limits, display).unwrap()
        } else {
            Rollout::trusted_native(NAME, 0, &enforcer, limits).unwrap()
        }
    }

    #[test]
    fn ordinary_only_update_replaces_every_part_of_a_mixed_scene() {
        let mut run = session(Some(policy()));
        let first = run.prepare("7").unwrap().commit().revision().clone();
        assert!(run.scene().viewport().is_some());
        assert_eq!(run.scene().layers().len(), 1);
        assert_eq!(run.scene().controls()[0].options, 3);
        let second = run.prepare("8").unwrap().commit().revision().clone();
        assert!(run.scene().viewport().is_none());
        assert_eq!(
            run.scene().layers(),
            &[lupum::view::Layer::Metric("time", 1.0)]
        );
        assert!(run.scene().controls().is_empty());
        assert!(matches!(run.select(&first, 0, 1), Err(RolloutError::Stale)));
        assert!(matches!(
            run.select(&second, 0, 1),
            Err(RolloutError::Control)
        ));
    }

    #[test]
    fn binary_payload_is_opt_in_and_independent_of_the_summary_ceiling() {
        assert!(matches!(
            session(None).prepare("1"),
            Err(RolloutError::Viewport(SceneError::Unsupported))
        ));
        let mut small = session(Some(ViewportPolicy::new(1 << 20, u32::MAX)));
        assert!(matches!(
            small.prepare("1"),
            Err(RolloutError::Viewport(SceneError::Bytes))
        ));
        assert!(small.receipt().is_none());
        assert!(small.scene().is_empty());
        let mut run = session(Some(policy()));
        let pending = run.prepare("1").unwrap();
        assert!(
            pending
                .replacement()
                .unwrap()
                .viewport()
                .unwrap()
                .payload_bytes()
                > 1 << 20
        );
        assert_eq!(pending.commit().json(), r#""1""#);
        assert_eq!(
            run.scene().viewport().unwrap().frame().channels[0]
                .samples
                .len(),
            96 * 48 * 24
        );
    }

    #[test]
    fn scene_state_and_receipt_settle_once_or_stay_together() {
        let mut run = session(Some(policy()));
        let rev = run.prepare("6").unwrap().commit().revision().clone();
        let bytes = run.scene().viewport().unwrap().payload_bytes();
        drop(run.prepare("1").unwrap());
        assert!(matches!(
            run.prepare("2"),
            Err(RolloutError::Viewport(SceneError::Domain))
        ));
        for input in ["3", "4"] {
            assert!(matches!(run.prepare(input), Err(RolloutError::Output)));
        }
        assert!(matches!(
            run.prepare("5"),
            Err(RolloutError::View(ViewError::Samples))
        ));
        assert_eq!(run.receipt().unwrap().revision(), &rev);
        let empty = run.prepare("0").unwrap();
        assert!(empty.replacement().is_none());
        assert_eq!(empty.commit().json(), r#""2""#);
        assert_eq!(run.scene().viewport().unwrap().payload_bytes(), bytes);
    }
}

#[test]
fn changing_slice_level_and_comparison_rechecks_the_same_domains() {
    let mut frame = volume([3, 3, 3]);
    frame.layers = Box::new([
        RenderLayer::DivergingSlice(slice(0)),
        frame.layers[0].clone(),
        RenderLayer::DualCompare {
            left: 0,
            right: 1,
            mode: CompareMode::SideBySide,
        },
    ]);
    frame.controls = Box::new([
        ViewportControl::Slice(0),
        ViewportControl::Threshold { layer: 1, level: 0 },
        ViewportControl::Comparison(2),
    ]);
    frame.channels[0].unit = "T".into();
    frame.channels[0].range = [-f32::MAX, 0.5];
    frame.channels[1].range = [-1.0, f32::MAX];
    let scene = ViewportScene::decode(frame, &policy().allow_controls()).unwrap();
    for (id, action) in [
        (0, Action::Slice(2)),
        (1, Action::Threshold(0.5)),
        (2, Action::Compare(CompareMode::SideBySide)),
    ] {
        assert_eq!(scene.interaction(id, action).unwrap().action(), action);
    }
    for (id, action) in [
        (0, Action::Slice(3)),
        (1, Action::Threshold(0.51)),
        (2, Action::Compare(CompareMode::SignedDifference)),
    ] {
        assert_eq!(scene.interaction(id, action), Err(SceneError::Control));
    }
}

fn sheet_pair(levels: usize) -> SceneFrame {
    let mut frame = sheet();
    let mut channels = Vec::new();
    let mut layers = Vec::new();
    for (index, lane) in ["left", "right"].iter().enumerate() {
        let first = index as u8 * 3;
        channels.extend([
            field(
                &format!("Az {lane}"),
                "Wb/m",
                FieldKind::Scalar,
                FieldSite::Vertex,
                65 * 65,
            ),
            field(
                &format!("Bz {lane}"),
                "T",
                FieldKind::Scalar,
                FieldSite::Cell,
                64 * 64,
            ),
            field(
                &format!("flux {lane}"),
                "Wb/m",
                FieldKind::PlanarFlux,
                FieldSite::Edge,
                2 * 64 * 65,
            ),
        ]);
        let family = (0..levels).map(|n| n as f32 / 32.0 - 0.5).collect();
        layers.extend([
            RenderLayer::DivergingSlice(slice(first + 1)),
            RenderLayer::WhitneyLic {
                slice: slice(first + 2),
                steps: 8,
            },
            RenderLayer::Isolines {
                slice: slice(first),
                levels: family,
            },
        ]);
    }
    frame.channels = channels.into();
    frame.layers = layers.into();
    frame.layout = Layout::SideBySide {
        split_at: 3,
        titles: ["Reference".into(), "Perturbed".into()],
    };
    frame
}

#[test]
fn two_reconnection_lanes_preserve_all_48_contours_in_six_layers() {
    let scene = ViewportScene::decode(sheet_pair(24), &policy()).unwrap();
    assert_eq!(scene.frame().layers.len(), 6);
    assert_eq!(scene.display_items(), 2 * 4096 * (1 + 8 + 2 * 24));
    let max = ViewportScene::decode(sheet_pair(MAX_LEVELS), &policy()).unwrap();
    assert_eq!(max.payload_bytes() - scene.payload_bytes(), 2 * 8 * 4);
    refused(sheet_pair(0), SceneError::Layer);
    refused(sheet_pair(33), SceneError::Layer);
    let mut bad = sheet_pair(24);
    let RenderLayer::Isolines { levels, .. } = &mut bad.layers[2] else {
        unreachable!()
    };
    levels[23] = f32::INFINITY;
    refused(bad, SceneError::Layer);
    let mut bad = volume([2, 2, 2]);
    bad.channels[2] = field("flux", "Wb", FieldKind::PlanarFlux, FieldSite::Edge, 54);
    refused(bad, SceneError::Layout);
    let mut bad = sheet_pair(24);
    bad.channels[2].samples = vec![1.0; 4096].into();
    refused(bad, SceneError::Samples);
    let disabled = policy().extensions(Extensions {
        isolines: true,
        ..Extensions::default()
    });
    assert_eq!(
        ViewportScene::decode(sheet_pair(24), &disabled).unwrap_err(),
        SceneError::Unsupported
    );
}

#[test]
fn contour_controls_are_tied_to_one_existing_level() {
    for (level, valid) in [(23, true), (24, false)] {
        let mut frame = sheet_pair(24);
        frame.controls = Box::new([ViewportControl::Threshold { layer: 2, level }]);
        let result = ViewportScene::decode(frame, &policy().allow_controls());
        assert_eq!(result.is_ok(), valid);
        if let Ok(scene) = result {
            scene.interaction(0, Action::Threshold(-0.25)).unwrap();
            assert_eq!(
                scene.interaction(0, Action::Threshold(-1.01)),
                Err(SceneError::Control)
            );
        }
    }
}

#[test]
fn finite_scaled_width_cannot_hide_overflowing_difference_endpoints() {
    let mut frame = sheet();
    let mut a = field("A", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    let mut b = field("B", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    for f in [&mut a, &mut b] {
        f.scale_to_si = 1e308;
        f.exact_zero = false;
    }
    a.range = [0.75, 1.0];
    a.samples.fill(1.0);
    b.range = [-1.0, -0.75];
    b.samples.fill(-1.0);
    frame.channels = Box::new([a, b]);
    frame.layers = Box::new([RenderLayer::DualCompare {
        left: 0,
        right: 1,
        mode: CompareMode::SignedDifference,
    }]);
    refused(frame, SceneError::Layer);
}

#[test]
fn surface_normal_flux_cannot_drive_tangential_streamlines() {
    let ribbon = || RenderLayer::FieldlineRibbons {
        channel: 0,
        seeds: 4,
        steps: 8,
    };
    for layer in [
        RenderLayer::WhitneyLic {
            slice: slice(0),
            steps: 8,
        },
        ribbon(),
    ] {
        let mut frame = sheet();
        frame.channels = Box::new([field(
            "normal",
            "Wb",
            FieldKind::WhitneyTwo,
            FieldSite::Face,
            4096,
        )]);
        frame.layers = Box::new([layer]);
        refused(frame, SceneError::Layer);
    }
    let tri = || complex(Simplices::Triangles(Box::new([[0, 1, 2]])));
    let mut surface = tri();
    surface.channels = Box::new([field(
        "normal",
        "Wb",
        FieldKind::WhitneyTwo,
        FieldSite::Face,
        1,
    )]);
    surface.layers = Box::new([ribbon()]);
    refused(surface, SceneError::Layer);
    let mut tangent = tri();
    tangent.channels = Box::new([field(
        "edge",
        "V",
        FieldKind::WhitneyOne,
        FieldSite::Edge,
        3,
    )]);
    tangent.layers = Box::new([ribbon()]);
    ViewportScene::decode(tangent, &policy()).unwrap();
    let mut volume = complex(Simplices::Tetrahedra(Box::new([[0, 1, 2, 3]])));
    volume.channels = Box::new([field(
        "flux",
        "Wb",
        FieldKind::WhitneyTwo,
        FieldSite::Face,
        4,
    )]);
    volume.layers = Box::new([ribbon()]);
    ViewportScene::decode(volume, &policy()).unwrap();
}

#[test]
fn binary32_rounding_cannot_hide_a_nonfinite_si_span() {
    let small = 2.0_f32.powi(-25);
    assert_eq!(1.0_f32 + small, 1.0);
    let mut frame = sheet();
    let field = &mut frame.channels[0];
    field.range = [-small, 1.0];
    field.samples.fill(1.0);
    field.scale_to_si = f64::MAX;
    refused(frame, SceneError::Domain);
}

#[test]
fn subtracting_si_samples_must_be_finite_even_if_binary32_difference_rounds_down() {
    let small = 2.0_f32.powi(-25);
    let mut frame = sheet();
    let mut a = field("left", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    let mut b = field("right", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    a.range = [0.0, 1.0];
    a.samples.fill(1.0);
    b.range = [-small, 0.0];
    b.samples.fill(-small);
    a.scale_to_si = f64::MAX;
    b.scale_to_si = f64::MAX;
    frame.channels = Box::new([a, b]);
    frame.layers = Box::new([RenderLayer::DualCompare {
        left: 0,
        right: 1,
        mode: CompareMode::SignedDifference,
    }]);
    refused(frame, SceneError::Layer);
}

fn ray_march(extents: [u32; 3], steps: u16) -> SceneFrame {
    let mut frame = volume(extents);
    let density = &mut frame.channels[0];
    density.range = [0.0, 1.0];
    density.samples[0] = 0.5;
    frame.layers[0] = RenderLayer::Volume {
        density: 0,
        tint: Some(1),
        steps,
    };
    frame
}

#[test]
fn ray_work_includes_every_pixel_step_layer_and_ribbon() {
    let pixels = 1920 * 1080;
    let budget = pixels * 128 * 2 + 8 * 16;
    let run = |items| {
        let mut frame = ray_march([32, 16, 16], 128);
        let mut layers = frame.layers.into_vec();
        layers.push(layers[0].clone());
        frame.layers = layers.into();
        ViewportScene::decode(
            frame,
            &ViewportPolicy::new(1 << 20, items).allow_volume(pixels),
        )
    };
    let scene = run(budget).unwrap();
    assert_eq!(scene.volume_pixels(), Some(pixels));
    assert_eq!(scene.display_items(), u64::from(budget));
    assert_eq!(run(budget - 1).unwrap_err(), SceneError::Work);
    assert_eq!(
        ViewportScene::decode(sheet(), &policy().allow_volume(pixels))
            .unwrap()
            .volume_pixels(),
        None
    );
    let oversized = ViewportPolicy::new(1 << 20, u32::MAX).allow_volume(u32::MAX);
    assert_eq!(
        ViewportScene::decode(ray_march([2; 3], 2), &oversized).unwrap_err(),
        SceneError::Work
    );
}

#[test]
fn only_negotiated_nonnegative_volumes_with_cell_tint_can_be_drawn() {
    let input = || ray_march([2; 3], 16);
    refused(input(), SceneError::Unsupported);
    let grant = policy().allow_volume(1);
    let denied = policy().allow_volume(1).allow_volume(0);
    assert_eq!(
        ViewportScene::decode(input(), &denied).unwrap_err(),
        SceneError::Unsupported
    );
    let mut untinted = input();
    untinted.layers[0] = RenderLayer::Volume {
        density: 0,
        tint: None,
        steps: MAX_VOLUME_STEPS,
    };
    ViewportScene::decode(untinted, &grant).unwrap();
    for variant in 0..10 {
        let mut frame = input();
        match variant {
            0 => frame.channels[0].range[0] = -0.01,
            1 => frame.channels[0].samples[0] = -0.01,
            2 => frame = ray_march([2, 2, 1], 16),
            3 => frame = ray_march([2; 3], 0),
            4 => frame = ray_march([2; 3], MAX_VOLUME_STEPS + 1),
            5 => {
                frame.layers[0] = RenderLayer::Volume {
                    density: 0,
                    tint: Some(2),
                    steps: 4,
                }
            }
            6 => {
                frame.layers[0] = RenderLayer::Volume {
                    density: 2,
                    tint: None,
                    steps: 4,
                }
            }
            7 => {
                let mut planar = sheet();
                planar.channels[1].range = [0.0, 1.0];
                planar.channels[1].samples.fill(0.5);
                planar.layers = Box::new([RenderLayer::Volume {
                    density: 1,
                    tint: None,
                    steps: 4,
                }]);
                frame = planar;
            }
            8 => frame.channels[1] = field("Az", "Wb/m", FieldKind::Scalar, FieldSite::Vertex, 27),
            _ => {
                frame.layers[0] = RenderLayer::Volume {
                    density: 0,
                    tint: Some(255),
                    steps: 1,
                }
            }
        }
        assert!(
            ViewportScene::decode(frame, &grant).is_err(),
            "variant {variant}"
        );
    }
}

#[test]
fn pins_are_host_evidence_bound_to_one_channel_and_one_frame() {
    use FluxProvenance::{PinConstrained, Reconstructed};
    let raw = ViewportScene::decode(volume([2; 3]), &policy()).unwrap();
    assert_eq!(raw.flux_provenance(2), Some(Reconstructed));
    assert_eq!(raw.flux_provenance(1), None);
    assert_eq!(raw.flux_provenance(255), None);
    let expected = volume([2; 3]);
    let bound = PinConstrained { max_error_si: 1e-6 };
    let host = policy().verify_flux(move |frame, index| {
        assert_eq!(index, 2);
        if frame.mesh == expected.mesh && frame.channels[2] == expected.channels[2] {
            bound
        } else {
            Reconstructed
        }
    });
    let verified = ViewportScene::decode(volume([2; 3]), &host).unwrap();
    let RenderLayer::FieldlineRibbons { channel, .. } = verified.frame().layers[1] else {
        panic!()
    };
    assert_eq!(verified.flux_provenance(channel), Some(bound));
    let mut changed = volume([2; 3]);
    changed.channels[2].samples[0] = f32::from_bits((-0.5_f32).to_bits() + 1);
    assert_eq!(
        ViewportScene::decode(changed, &host)
            .unwrap()
            .flux_provenance(2),
        Some(Reconstructed)
    );
    let lanes =
        policy().verify_flux(move |_, index| if index == 5 { bound } else { Reconstructed });
    let sheet = ViewportScene::decode(sheet_pair(24), &lanes).unwrap();
    assert_eq!(sheet.flux_provenance(2), Some(Reconstructed));
    assert_eq!(sheet.flux_provenance(5), Some(bound));
    for max_error_si in [-1.0, f64::NAN, f64::INFINITY, f64::MAX] {
        let host = policy().verify_flux(move |_, _| PinConstrained { max_error_si });
        assert_eq!(
            ViewportScene::decode(volume([2; 3]), &host).unwrap_err(),
            SceneError::Provenance
        );
    }
}

proptest! {
    #[test]
    fn volume_limits_never_wrap(pixels in any::<u32>(), steps in 1..=MAX_VOLUME_STEPS, items in any::<u32>()) {
        let host = ViewportPolicy::new(4096,items).allow_volume(pixels);
        let admitted = ViewportScene::decode(ray_march([2;3],steps), &host);
        let charge = u64::from(pixels) * u64::from(steps) + 128;
        prop_assert_eq!(admitted.is_ok(), pixels != 0 && charge <= u64::from(items));
    }
}
