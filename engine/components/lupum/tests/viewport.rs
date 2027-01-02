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
        layout: if site == FieldSite::Uniform {
            FieldLayout::Linear
        } else {
            FieldLayout::XFastest
        },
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
        telemetry: Box::new([]),
        layout: Layout::Overlay,
        spatial: Spatial::default(),
        controls: Box::new([]),
        mesh: MeshSource::Cubical(CubicalLattice {
            boundary: [BoundaryMode::Bounded; 3],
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
        telemetry: Box::new([]),
        layout: Layout::Overlay,
        spatial: Spatial::default(),
        controls: Box::new([]),
        mesh: MeshSource::Sheet(CubicalLattice {
            boundary: [BoundaryMode::Bounded; 2],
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

fn density_grid(extents: [u32; 3], samples: usize) -> SceneFrame {
    let mut density = field("density", "1", FieldKind::Scalar, FieldSite::Cell, samples);
    density.range = [0.0, 1.0];
    density.samples[0] = 0.5;
    SceneFrame::new(
        MeshSource::Cubical(CubicalLattice {
            boundary: [BoundaryMode::Bounded; 3],
            extents,
            spacing: [1.0; 3],
            mask: None,
        }),
        Box::new([density]),
        Box::new([RenderLayer::Volume {
            density: 0,
            tint: None,
            steps: 2,
        }]),
    )
}

#[test]
fn structured_volume_admission_depends_on_cells_bytes_and_rays() {
    for extents in [[128, 64, 128], [128, 128, 128]] {
        let n = extents.into_iter().map(|n| n as usize).product();
        let grid = || density_grid(extents, n);
        let limits = |bytes, work| ViewportPolicy::new(bytes, work).allow_volume(8);
        let scene = ViewportScene::decode(grid(), &limits(u32::MAX, 16).max_cells(n)).unwrap();
        assert_eq!(scene.display_items(), 16);
        let bytes = u32::try_from(scene.payload_bytes()).unwrap();
        assert!(bytes >= n as u32 * 4);
        drop(scene);
        ViewportScene::decode(grid(), &limits(bytes, 16)).unwrap();
        for (policy, error) in [
            (limits(bytes - 1, 16), SceneError::Bytes),
            (limits(bytes, 15), SceneError::Work),
            (limits(bytes, 16).max_cells(n - 1), SceneError::MeshLimit),
        ] {
            assert_eq!(ViewportScene::decode(grid(), &policy).unwrap_err(), error);
        }
    }
}

#[test]
fn structured_bounds_do_not_raise_explicit_incidence_limits() {
    let over = MAX_EXPLICIT_SIMPLICES + 1;
    let generous = ViewportPolicy::new(u32::MAX, u64::MAX).max_cells(usize::MAX);
    for elements in [
        Simplices::Triangles(vec![[0, 1, 2]; over].into()),
        Simplices::Tetrahedra(vec![[0, 1, 2, 3]; over].into()),
    ] {
        assert_eq!(
            ViewportScene::decode(complex(elements), &generous).unwrap_err(),
            SceneError::MeshLimit
        );
    }
    let mut too_many = complex(Simplices::Tetrahedra(Box::new([[0, 1, 2, 3]])));
    let MeshSource::Simplicial(mesh) = &mut too_many.mesh else {
        unreachable!()
    };
    mesh.vertices = vec![Vec3::ZERO; MAX_VERTICES + 1].into();
    assert_eq!(
        ViewportScene::decode(too_many, &generous).unwrap_err(),
        SceneError::MeshLimit
    );
    assert_eq!(
        ViewportScene::decode(sheet(), &policy().max_cells(4095)).unwrap_err(),
        SceneError::MeshLimit
    );
    ViewportScene::decode(sheet(), &policy().max_cells(4096)).unwrap();
}

#[test]
fn reject_oversized_lattices_before_mask_or_sample_traversal() {
    let policy = policy().max_cells(usize::MAX);
    for extents in [
        [128, 128, 129],
        [1, 1, MAX_LATTICE_CELLS as u32 + 1],
        [u32::MAX; 3],
        [1 << 16, 1 << 16, 1],
        [MAX_LATTICE_CELLS as u32, 1, 2],
    ] {
        let mut frame = density_grid(extents, 1);
        let MeshSource::Cubical(grid) = &mut frame.mesh else {
            unreachable!()
        };
        grid.mask = Some(Box::new([2]));
        assert_eq!(
            ViewportScene::decode(frame, &policy).unwrap_err(),
            SceneError::MeshLimit
        );
    }
    // A long, thin lattice still fits. Its missing samples are a separate error.
    refused(
        density_grid([MAX_LATTICE_CELLS as u32, 1, 1], 1),
        SceneError::Samples,
    );
}

#[test]
fn strict_flux_requires_valid_independent_pins_for_every_channel() {
    use FluxProvenance::{PinConstrained, Reconstructed};
    let strict = || policy().require_pinned_flux(true);
    let unrendered = || {
        let mut frame = volume([2, 2, 2]);
        frame.layers = Box::new([RenderLayer::DivergingSlice(slice(0))]);
        frame
    };
    ViewportScene::decode(sheet(), &strict()).unwrap();
    ViewportScene::decode(unrendered(), &strict().require_pinned_flux(false)).unwrap();
    assert_eq!(
        ViewportScene::decode(unrendered(), &strict()).unwrap_err(),
        SceneError::Provenance
    );
    for evidence in [
        Reconstructed,
        PinConstrained {
            max_error_si: f64::NAN,
        },
        PinConstrained { max_error_si: -1.0 },
        PinConstrained {
            max_error_si: f64::MAX,
        },
    ] {
        let check = strict().verify_flux(move |_, _| evidence);
        assert_eq!(
            ViewportScene::decode(unrendered(), &check).unwrap_err(),
            SceneError::Provenance
        );
    }
    let pin = PinConstrained {
        max_error_si: 1e-12,
    };
    let partial = strict().verify_flux(move |_, i| if i == 2 { pin } else { Reconstructed });
    assert_eq!(
        ViewportScene::decode(sheet_pair(1), &partial).unwrap_err(),
        SceneError::Provenance
    );
    let both = strict().verify_flux(move |_, _| pin);
    let scene = ViewportScene::decode(sheet_pair(1), &both).unwrap();
    for i in [2, 5] {
        assert_eq!(scene.flux_provenance(i), Some(pin));
    }
}

proptest! {
    #[test]
    fn lattice_cell_admission_matches_wide_product(
        x in 1u32..=4096, y in 1u32..=1024, z in 1u32..=8, cap in 0usize..=2 * MAX_LATTICE_CELLS
    ) {
        let cells = u64::from(x) * u64::from(y) * u64::from(z);
        let result = ViewportScene::decode(density_grid([x, y, z], 1), &policy().max_cells(cap));
        let too_many = cells > cap.min(MAX_LATTICE_CELLS) as u64;
        prop_assert_eq!(result.err() == Some(SceneError::MeshLimit), too_many);
    }
}

#[test]
fn contiguous_solver_buffers_keep_their_native_order_and_address() {
    let mut grid = density_grid([2, 3, 4], 24);
    let f = &mut grid.channels[0];
    f.layout = FieldLayout::ZFastest;
    f.samples = (0..24).map(|n| n as f32 / 24.0).collect();
    let address = f.samples.as_ptr();
    let scene = ViewportScene::decode(grid, &policy().allow_volume(16)).unwrap();
    let field = &scene.frame().channels[0];
    assert_eq!(field.samples.as_ptr(), address);
    let FieldBlocks::Dense(block) = scene.field_blocks(0).unwrap() else {
        unreachable!()
    };
    assert_eq!(block.strides(), [12, 4, 1]);
    assert_eq!(block.extents(), [2, 3, 4]);
    assert_eq!(block.index([1, 2, 0], 0), Some(20));
    assert_eq!(field.samples[20], 20.0 / 24.0);
    assert_eq!(scene.field_blocks(1), None);
    for (xyz, c) in [
        ([0, 0, 4], 0),
        ([0, 3, 0], 0),
        ([2, 0, 0], 0),
        ([0; 3], 1),
        ([u32::MAX; 3], u8::MAX),
    ] {
        assert_eq!(block.index(xyz, c), None);
    }
}

#[test]
fn planar_edge_increments_and_three_normal_faces_include_the_far_seams() {
    let scene = ViewportScene::decode(sheet_pair(1), &policy()).unwrap();
    let FieldBlocks::PlanarEdges([x, y]) = scene.field_blocks(2).unwrap() else {
        unreachable!()
    };
    assert_eq!((x.extents(), x.axis()), ([64, 65, 1], Some(SliceAxis::X)));
    assert_eq!((y.extents(), y.axis()), ([65, 64, 1], Some(SliceAxis::Y)));
    assert_eq!(x.index([63, 64, 0], 0), Some(4159));
    assert_eq!(y.index([64, 0, 0], 0), Some(4224));
    let scene = ViewportScene::decode(volume([2, 3, 4]), &policy()).unwrap();
    let FieldBlocks::Staggered([x, y, z]) = scene.field_blocks(2).unwrap() else {
        unreachable!()
    };
    assert_eq!(
        [x.extents(), y.extents(), z.extents()],
        [[3, 3, 4], [2, 4, 4], [2, 3, 5]]
    );
    assert_eq!([x.offset(), y.offset(), z.offset()], [0, 36, 68]);
    assert_eq!(z.index([1, 2, 4], 0), Some(97));
}

#[test]
fn explicit_mesh_order_cannot_be_confused_with_a_lattice() {
    let mut grid = sheet();
    grid.channels[0].layout = FieldLayout::Linear;
    refused(grid, SceneError::Layout);
    let make = || complex(Simplices::Tetrahedra(Box::new([[0, 1, 2, 3]])));
    let mut bad = make();
    bad.channels[0].layout = FieldLayout::ZFastest;
    refused(bad, SceneError::Layout);
    let scene = ViewportScene::decode(make(), &policy().max_cells(0)).unwrap();
    assert_eq!(scene.field_blocks(0), None);
}

fn check_addresses([x, y, z]: [u32; 3], z_fastest: bool) -> Result<(), TestCaseError> {
    let mut frame = volume([x, y, z]);
    let [a, b, c] = [x + 1, y + 1, z + 1];
    let edges = x * b * c + a * y * c + a * b * z;
    let mut channels = frame.channels.into_vec();
    channels.push(field(
        "curl",
        "V",
        FieldKind::WhitneyOne,
        FieldSite::Edge,
        edges as usize,
    ));
    channels.push(field(
        "velocity",
        "m/s",
        FieldKind::Vector3,
        FieldSite::Vertex,
        (3 * a * b * c) as usize,
    ));
    if z_fastest {
        for f in &mut channels {
            f.layout = FieldLayout::ZFastest;
        }
    }
    frame.channels = channels.into();
    frame.layers = Box::new([RenderLayer::DivergingSlice(slice(0))]);
    let scene = ViewportScene::decode(frame, &policy()).unwrap();
    for (index, field) in scene.frame().channels.iter().enumerate() {
        let mut visited = vec![false; field.samples.len()];
        for block in scene.field_blocks(index as u8).unwrap().as_slice() {
            let [nx, ny, nz] = block.extents();
            for i in 0..nx {
                for j in 0..ny {
                    for k in 0..nz {
                        let site = if z_fastest {
                            k + nz * (j + ny * i)
                        } else {
                            i + nx * (j + ny * k)
                        };
                        for component in 0..block.components() {
                            let n = block.index([i, j, k], component).unwrap();
                            let expected = block.offset()
                                + site * u32::from(block.components())
                                + u32::from(component);
                            prop_assert_eq!(n, expected as usize);
                            prop_assert!(!visited[n]);
                            visited[n] = true;
                        }
                    }
                }
            }
        }
        prop_assert!(visited.iter().all(|v| *v));
    }
    Ok(())
}

proptest! {
    #[test]
    fn every_staggered_and_interleaved_sample_has_exactly_one_address(
        x in 1..=8u32, y in 1..=8u32, z in 1..=8u32, z_fastest in any::<bool>()
    ) {
        check_addresses([x, y, z], z_fastest)?;
    }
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
        72 + 44 + 3 + 3 * 25 + 2 * 12 + 1 + 5 + 2 + 1 + 4 + 2 + 165 * 1024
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
    let bytes = 72 + 44 + 2 + 2 * 25 + 12 + 2 + 4 + 2 + 1 + (65 * 65 + 64 * 64) * 4;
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
fn comparison_binding_is_pinned_to_the_declared_layer() {
    let mut frame = sheet();
    frame.channels[0] = field("baseline", "T", FieldKind::Scalar, FieldSite::Cell, 4096);
    frame.layers[1] = RenderLayer::DualCompare {
        left: 0,
        right: 1,
        mode: CompareMode::SideBySide,
    };
    frame.controls = Box::new([ViewportControl::Comparison(1)]);
    let scene = ViewportScene::decode(frame, &policy().allow_controls()).unwrap();
    let compare = |layer| ControlBinding::Comparison {
        layer,
        map: Box::new(|mode| mode),
    };
    let request = Action::Compare(CompareMode::SignedDifference);
    assert_eq!(
        scene.bind(0, request, &compare(0)),
        Err(SceneError::Control)
    );
    assert_eq!(
        scene.bind(0, request, &compare(1)),
        Ok(CompareMode::SignedDifference)
    );
    assert_eq!(compare(u8::MAX).resolve(request), Err(SceneError::Control));
}

#[test]
fn paired_lanes_preserve_titles_and_refuse_incompatible_subtraction() {
    let lane = |title: &str, name: &str| ViewLane {
        telemetry: Box::new([]),
        title: title.into(),
        channels: Box::new([field(name, "T", FieldKind::Scalar, FieldSite::Cell, 4096)]),
        layers: Box::new([RenderLayer::DivergingSlice(slice(0))]),
    };
    let mut frame = PairedView {
        left: lane("Control", "baseline"),
        right: lane("Driven", "Bz"),
    }
    .into_frame(sheet().mesh)
    .unwrap();
    let layer = frame
        .compare_lanes(
            LaneField {
                lane: 0,
                channel: 0,
            },
            LaneField {
                lane: 1,
                channel: 0,
            },
            CompareMode::SignedDifference,
        )
        .unwrap();
    assert_eq!(layer, 2);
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
    let make = |value| {
        let mut frame = sheet();
        frame.telemetry = Box::new([Telemetry {
            lane: None,
            name: "energy".into(),
            unit: "J".into(),
            value: TelemetryValue::F64(value),
        }]);
        frame
    };
    refused(make(-0.0005), SceneError::Provenance);
    let observed = Box::new(-0.0005f64);
    let host = policy().verify_telemetry(move |frame, entry| {
        matches!(frame.mesh, MeshSource::Sheet(_))
            && entry.name.as_ref() == "energy"
            && entry.unit.as_ref() == "J"
            && entry.value == TelemetryValue::F64(*observed)
    });
    ViewportScene::decode(make(-0.0005), &host).unwrap();
    assert_eq!(
        ViewportScene::decode(make(0.0), &host).unwrap_err(),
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
    frame.channels[0].layout = FieldLayout::Linear;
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
    let camera = ViewportCamera {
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
                frame.spatial.camera = Some(ViewportCamera {
                    projection: Projection::Orthographic(OrthographicProjection {
                        scaling: OrthoScaling::FixedVertical { height: 1.0 },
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
    use lupum::HostPolicy;
    use lupum::{
        CancelSignal, Capability, CapabilitySet, DefinitionError, EnvAppBuilder, Environment,
        Limits, Manifest, Operation, Presentation, Proposal, Rollout, RolloutError, StepContext,
    };
    use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};

    const NAME: &str = "physics.packet";

    struct Packet;

    impl Environment for Packet {
        type State = u8;
        type Action = u8;
        type Scratch = ();
        type Delta = (u8, u8);
        type Observation = String;
        type Certificate = ();
        type Refusal = ();
        type Error = ();

        fn step(
            current: &u8,
            mode: &u8,
            _: &mut (),
            _: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            let next = current.checked_add(1).ok_or(())?;
            let summary = match mode {
                3 => "123-45-6789".into(),
                5 => "broken".into(),
                7 => "mixed".into(),
                8 => "ordinary".into(),
                _ => next.to_string(),
            };
            Ok(Proposal::accept((next, *mode), summary, ()))
        }

        fn commit(current: &mut u8, _: &mut (), (next, _): (u8, u8)) {
            *current = next;
        }
    }

    fn extract(
        source: Presentation<'_, Packet>,
        _: &ViewRequest,
        ctx: &mut StepContext<'_>,
    ) -> Result<SceneFrame, ()> {
        let Presentation::Pending {
            delta: &(_, mode), ..
        } = source
        else {
            return Err(());
        };
        let size = if mode == 1 { [96, 48, 24] } else { [2, 2, 2] };
        ctx.work()
            .charge(8 * size.into_iter().map(u64::from).product::<u64>())
            .map_err(|_| ())?;
        let mut frame = volume(size);
        match mode {
            2 => frame.channels[0].samples[0] = f32::NAN,
            5 => frame.channels[0].samples = Box::new([]),
            7 => {
                frame.controls = Box::new([ViewportControl::Choice {
                    name: "axis".into(),
                    options: 3,
                    selected: 0,
                }])
            }
            4 => frame.channels[1].name = "123-45-6789".into(),
            9 => {
                frame.telemetry = Box::new([Telemetry {
                    lane: None,
                    name: "123-45-6789".into(),
                    unit: "J".into(),
                    value: TelemetryValue::U64(1),
                }])
            }
            _ => {}
        }
        Ok(frame)
    }

    impl Operation for Packet {
        type Input = u8;

        fn manifest() -> Result<Manifest, DefinitionError> {
            Manifest::new(NAME, CapabilitySet::EMPTY, Limits::new(12, 3_000_000, 64)?)
        }
    }

    fn session(viewport: Option<ViewportPolicy>) -> Rollout<Packet> {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("science").unwrap());
        grant.capabilities =
            CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
        grant.tool_policy = ToolPolicy::allow_only([NAME], 64).unwrap();
        let enforcer = HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap();
        let limits = Packet::manifest().unwrap().limits();
        if let Some(display) = viewport {
            let mut app = EnvAppBuilder::<Packet>::new(0, (), limits, 1);
            app.add_view(ViewId::DEFAULT, extract).unwrap();
            let app = app.build().unwrap();
            let mut bindings = ControlBindings::default();
            bindings
                .insert(
                    0,
                    ControlBinding::Choice {
                        name: "axis",
                        max_options: 3,
                        map: Box::new(|_| Some(6)),
                    },
                )
                .unwrap();
            Rollout::trusted_native_with_viewport(NAME, app, &enforcer, limits, display, bindings)
                .unwrap()
        } else {
            Rollout::trusted_native(NAME, 0, &enforcer, limits).unwrap()
        }
    }

    fn frame<'a>(
        run: &'a mut Rollout<Packet>,
        input: &str,
    ) -> Result<lupum::PendingSettlement<'a, Packet>, RolloutError<()>> {
        run.prepare(input)?.stage_presentation(
            &ViewRequest::default(),
            &mut 2_000_000,
            CancelSignal::NEVER,
        )
    }

    #[test]
    fn ledger_labels_pass_through_host_output_inspection() {
        let mut run = session(Some(policy().verify_telemetry(|_, _| true)));
        assert!(matches!(frame(&mut run, "9"), Err(RolloutError::Output)));
        assert!(run.receipt().is_none());
        assert!(run.displayed().is_none());
    }

    #[test]
    fn viewer_rejections_each_consume_one_request_credit() {
        let mut budget = 68;
        let mut denied = session(None);
        let mut run = session(Some(policy()));
        let pending = denied.prepare("1").unwrap();
        assert!(
            pending
                .stage_presentation(&ViewRequest::default(), &mut budget, CancelSignal::NEVER)
                .is_err()
        );
        assert_eq!(budget, 67);
        let redacted = run.prepare("3").unwrap();
        assert!(
            redacted
                .stage_presentation(&ViewRequest::default(), &mut budget, CancelSignal::NEVER)
                .is_err()
        );
        assert_eq!(budget, 66);
        let pending = run.prepare("6").unwrap();
        let shown = pending
            .stage_presentation(&ViewRequest::default(), &mut budget, CancelSignal::NEVER)
            .unwrap();
        assert_eq!(budget, 1);
        assert!(
            shown
                .stage_presentation(&ViewRequest::default(), &mut budget, CancelSignal::NEVER)
                .is_err()
        );
        assert_eq!(budget, 0);
        assert!(run.receipt().is_none());
    }

    #[test]
    fn committed_redaction_denies_new_previews_without_changing_the_receipt() {
        let mut run = session(Some(policy()));
        let revision = run
            .prepare("3")
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let mut credits = 2;
        assert!(matches!(
            run.present(&ViewRequest::default(), &mut credits, CancelSignal::NEVER),
            Err(RolloutError::Output)
        ));
        assert_eq!(credits, 1);
        assert_eq!(run.receipt().unwrap().revision(), &revision);
        assert!(run.displayed().is_none());
    }

    #[test]
    fn viewport_only_commit_retires_the_previous_selectors() {
        let mut run = session(Some(policy().allow_controls()));
        let first = frame(&mut run, "7")
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        drop(run.interact(&first, 0, Action::Choice(1)).unwrap());
        let pending = frame(&mut run, "6").unwrap();
        assert!(pending.staged_scene().unwrap().frame().controls.is_empty());
        let second = pending.commit().unwrap().revision().clone();
        assert!(run.displayed().unwrap().frame().controls.is_empty());
        assert!(matches!(
            run.interact(&second, 0, Action::Choice(1)),
            Err(RolloutError::Control)
        ));
    }

    #[test]
    fn ordinary_only_update_replaces_every_part_of_a_mixed_scene() {
        let mut run = session(Some(policy().allow_controls()));
        let first = frame(&mut run, "7")
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert!(matches!(
            &*run.displayed().unwrap().frame().controls,
            [ViewportControl::Choice { options: 3, .. }]
        ));
        let second = run
            .prepare("8")
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert!(run.displayed().is_none());
        assert_eq!(run.receipt().unwrap().json(), r#""ordinary""#);
        assert!(matches!(
            run.interact(&first, 0, Action::Choice(1)),
            Err(RolloutError::Stale)
        ));
        assert!(matches!(
            run.interact(&second, 0, Action::Choice(1)),
            Err(RolloutError::Control)
        ));
    }

    #[test]
    fn binary_payload_is_opt_in_and_independent_of_the_summary_ceiling() {
        assert!(matches!(
            frame(&mut session(None), "1"),
            Err(RolloutError::Viewport(SceneError::Unsupported))
        ));
        let mut small = session(Some(ViewportPolicy::new(1 << 20, u64::from(u32::MAX))));
        assert!(matches!(
            frame(&mut small, "1"),
            Err(RolloutError::Viewport(SceneError::Bytes))
        ));
        assert!(small.receipt().is_none());
        assert!(small.displayed().is_none());
        let mut run = session(Some(policy()));
        let pending = frame(&mut run, "1").unwrap();
        assert!(pending.staged_scene().unwrap().payload_bytes() > 1 << 20);
        assert_eq!(pending.commit().unwrap().json(), r#""1""#);
        assert_eq!(
            run.displayed().unwrap().frame().channels[0].samples.len(),
            96 * 48 * 24
        );
    }

    #[test]
    fn scene_state_and_receipt_settle_once_or_stay_together() {
        let mut run = session(Some(policy()));
        let rev = frame(&mut run, "6")
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let original = run.displayed().unwrap().payload_bytes();
        let unchanged = |run: &Rollout<Packet>| {
            assert_eq!(run.receipt().unwrap().revision(), &rev);
            assert_eq!(run.displayed().unwrap().payload_bytes(), original);
            assert!(run.displayed().unwrap().frame() == &volume([2, 2, 2]));
        };
        drop(frame(&mut run, "1").unwrap());
        unchanged(&run);
        assert!(matches!(
            frame(&mut run, "2"),
            Err(RolloutError::Viewport(SceneError::Domain))
        ));
        unchanged(&run);
        for input in ["3", "4"] {
            assert!(matches!(frame(&mut run, input), Err(RolloutError::Output)));
            unchanged(&run);
        }
        assert!(matches!(
            frame(&mut run, "5"),
            Err(RolloutError::Viewport(SceneError::Samples))
        ));
        unchanged(&run);
        let empty = run.prepare("0").unwrap();
        assert!(empty.staged_scene().is_none());
        assert_eq!(empty.commit().unwrap().json(), r#""2""#);
        assert!(run.displayed().is_none());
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
    let make = |lane: &str| {
        let family = (0..levels).map(|n| n as f32 / 32.0 - 0.5).collect();
        ViewLane {
            telemetry: Box::new([]),
            title: lane.into(),
            channels: Box::new([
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
            ]),
            layers: Box::new([
                RenderLayer::DivergingSlice(slice(1)),
                RenderLayer::WhitneyLic {
                    slice: slice(2),
                    steps: 8,
                },
                RenderLayer::Isolines {
                    slice: slice(0),
                    levels: family,
                },
            ]),
        }
    };
    PairedView {
        left: make("Reference"),
        right: make("Perturbed"),
    }
    .into_frame(sheet().mesh)
    .unwrap()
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
    surface.channels[0].layout = FieldLayout::Linear;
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
    tangent.channels[0].layout = FieldLayout::Linear;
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
    volume.channels[0].layout = FieldLayout::Linear;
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
fn aligned_volume_tint_and_comparison_use_each_channels_own_strides() {
    let mut frame = density_grid([2, 3, 4], 24);
    let mut density = frame.channels.into_vec().pop().unwrap();
    density.samples[1] = 0.75;
    let mut tint = field("tint", "1", FieldKind::Scalar, FieldSite::Cell, 24);
    tint.layout = FieldLayout::ZFastest;
    tint.samples[12] = -0.25;
    frame.channels = Box::new([density, tint]);
    frame.layers = Box::new([
        RenderLayer::Volume {
            density: 0,
            tint: Some(1),
            steps: 2,
        },
        RenderLayer::DualCompare {
            left: 0,
            right: 1,
            mode: CompareMode::SignedDifference,
        },
    ]);
    let scene = ViewportScene::decode(frame, &policy().allow_volume(16)).unwrap();
    let read = |channel| {
        let blocks = scene.field_blocks(channel).unwrap();
        let offset = blocks.as_slice()[0].index([1, 0, 0], 0).unwrap();
        scene.frame().channels[usize::from(channel)].samples[offset]
    };
    assert_eq!((read(0), read(1)), (0.75, -0.25));
}

#[test]
fn temporal_masks_and_volumes_have_independent_grants_and_additive_work() {
    use MaskChannel::*;
    let propose = || {
        let mut frame = density_grid([3, 2, 2], 12);
        let mask = ShaderMask::new(
            2,
            1,
            2,
            MaskFormat::Rgba8([Depth, Opacity, Thermal, Ridges]),
            Box::new([0; 16]),
        )
        .unwrap();
        let mut layers = frame.layers.into_vec();
        layers.push(RenderLayer::ShaderMask(mask));
        frame.layers = layers.into();
        frame
    };
    let limits = |items| ViewportPolicy::new(4096, items);
    for policy in [
        limits(64).allow_volume(20),
        limits(64).allow_shader_mask(20),
    ] {
        assert_eq!(
            ViewportScene::decode(propose(), &policy).unwrap_err(),
            SceneError::Unsupported
        );
    }
    let both = |items| limits(items).allow_volume(20).allow_shader_mask(20);
    let scene = ViewportScene::decode(propose(), &both(64)).unwrap();
    assert_eq!(scene.display_items(), 64);
    assert_eq!(
        ViewportScene::decode(propose(), &both(63)).unwrap_err(),
        SceneError::Work
    );
}

#[test]
fn wide_ray_budgets_admit_exactly_the_negotiated_pixel_steps() {
    for (pixels, layers) in [(1920 * 1080, 2), (3840 * 2160, 1)] {
        let cost = u64::from(pixels) * u64::from(MAX_VOLUME_STEPS) * layers + 128;
        assert!(cost > u64::from(u32::MAX));
        let admit = |items| {
            let mut frame = ray_march([2; 3], MAX_VOLUME_STEPS);
            if layers == 2 {
                let mut entries = frame.layers.into_vec();
                entries.push(entries[0].clone());
                frame.layers = entries.into();
            }
            ViewportScene::decode(
                frame,
                &ViewportPolicy::new(4096, items).allow_volume(pixels),
            )
        };
        assert_eq!(admit(cost - 1).unwrap_err(), SceneError::Work);
        assert_eq!(admit(cost).unwrap().display_items(), cost);
    }
}

#[test]
fn ray_work_includes_every_pixel_step_layer_and_ribbon() {
    let pixels = 1920 * 1080;
    let budget = u64::from(pixels) * 128 * 2 + 8 * 16;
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
    assert_eq!(scene.display_items(), budget);
    assert_eq!(run(budget - 1).unwrap_err(), SceneError::Work);
    assert_eq!(
        ViewportScene::decode(sheet(), &policy().allow_volume(pixels))
            .unwrap()
            .volume_pixels(),
        None
    );
    let oversized = ViewportPolicy::new(1 << 20, u64::from(u32::MAX)).allow_volume(u32::MAX);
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
    fn volume_limits_never_wrap(pixels in any::<u32>(), steps in 1..=MAX_VOLUME_STEPS, items in any::<u64>()) {
        let host = ViewportPolicy::new(4096,items).allow_volume(pixels);
        let admitted = ViewportScene::decode(ray_march([2;3],steps), &host);
        let charge = u64::from(pixels) * u64::from(steps) + 128;
        prop_assert_eq!(admitted.is_ok(), pixels != 0 && charge <= items);
    }
}

#[test]
fn orthographic_scaling_checks_the_effective_span() {
    let decode = |scaling, scale| {
        let mut frame = sheet();
        frame.spatial.camera = Some(ViewportCamera {
            transform: Transform::IDENTITY,
            projection: Projection::Orthographic(OrthographicProjection {
                scaling,
                scale,
                near: -1.0,
                far: 100.0,
            }),
        });
        ViewportScene::decode(frame, &policy())
    };
    for scaling in [
        OrthoScaling::FixedVertical { height: 2.0 },
        OrthoScaling::WindowScale(2.0),
    ] {
        decode(scaling, 1.5).unwrap();
        assert_eq!(decode(scaling, f32::MAX).unwrap_err(), SceneError::Spatial);
    }
    for scaling in [
        OrthoScaling::FixedVertical {
            height: f32::MIN_POSITIVE,
        },
        OrthoScaling::WindowScale(f32::MIN_POSITIVE),
    ] {
        decode(scaling, 1.0).unwrap();
        assert_eq!(decode(scaling, 0.5).unwrap_err(), SceneError::Spatial);
    }
    for scaling in [
        OrthoScaling::FixedVertical { height: f32::NAN },
        OrthoScaling::WindowScale(0.0),
    ] {
        assert_eq!(decode(scaling, 1.0).unwrap_err(), SceneError::Spatial);
    }
}

#[test]
fn periodic_sampling_preserves_explicit_seams_and_separate_orientations() {
    let mut frame = volume([8, 4, 2]);
    let MeshSource::Cubical(grid) = &mut frame.mesh else {
        unreachable!()
    };
    grid.boundary = [
        BoundaryMode::Periodic,
        BoundaryMode::Bounded,
        BoundaryMode::Periodic,
    ];
    let scene = ViewportScene::decode(frame, &policy()).unwrap();
    let blocks = scene.field_blocks(2).unwrap();
    let [x, y, z] = blocks.as_slice() else {
        unreachable!()
    };
    assert_eq!(x.extents(), [9, 4, 2]);
    assert_eq!(y.extents(), [8, 5, 2]);
    assert_eq!(z.extents(), [8, 4, 3]);
    assert_eq!(x.index([8, 3, 1], 0), Some(y.offset() as usize - 1));
    assert_eq!(z.index([0, 0, 3], 0), None);
}

#[test]
fn wrapped_dual_cells_are_charged_once_on_each_in_plane_axis() {
    use BoundaryMode::{Bounded, Periodic};
    let check = |make: &dyn Fn() -> SceneFrame, items: u64| {
        let budget = |work| {
            ViewportPolicy::new(1 << 20, work).extensions(Extensions {
                cell_shells: true,
                isolines: true,
                ..Extensions::default()
            })
        };
        assert_eq!(
            ViewportScene::decode(make(), &budget(items - 1)).unwrap_err(),
            SceneError::Work
        );
        assert_eq!(
            ViewportScene::decode(make(), &budget(items))
                .unwrap()
                .display_items(),
            items
        );
    };
    for (boundary, cost) in [
        ([Bounded; 2], 2),
        ([Periodic, Bounded], 4),
        ([Periodic; 2], 8),
    ] {
        for site in [FieldSite::Vertex, FieldSite::Cell] {
            let vertex = site == FieldSite::Vertex;
            check(
                &|| {
                    SceneFrame::new(
                        MeshSource::Sheet(CubicalLattice {
                            extents: [2; 2],
                            spacing: [1.0; 2],
                            mask: None,
                            boundary,
                        }),
                        Box::new([field(
                            "A",
                            "1",
                            FieldKind::Scalar,
                            site,
                            if vertex { 9 } else { 4 },
                        )]),
                        Box::new([RenderLayer::Isolines {
                            slice: slice(0),
                            levels: Box::new([0.0]),
                        }]),
                    )
                },
                if vertex { 8 } else { cost },
            );
        }
    }
    for (boundary, shell, yz, xz, xy) in [
        ([Periodic, Bounded, Periodic], 48, 4, 8, 4),
        ([Periodic; 3], 96, 8, 8, 8),
    ] {
        let make = |layer| {
            let mut frame = volume([2; 3]);
            let MeshSource::Cubical(grid) = &mut frame.mesh else {
                unreachable!()
            };
            grid.boundary = boundary;
            frame.layers = Box::new([layer]);
            frame
        };
        check(
            &|| {
                make(RenderLayer::MarchingTetrahedra {
                    channel: 0,
                    threshold: 0.0,
                    color: None,
                })
            },
            shell,
        );
        for (axis, items) in [(SliceAxis::X, yz), (SliceAxis::Y, xz), (SliceAxis::Z, xy)] {
            check(
                &|| {
                    make(RenderLayer::Isolines {
                        slice: FieldSlice { axis, ..slice(0) },
                        levels: Box::new([0.0]),
                    })
                },
                items,
            );
        }
    }
}

#[test]
fn perspective_focal_coefficients_must_fit_both_axes() {
    let decode = |fov, aspect_ratio| {
        let mut frame = sheet();
        frame.spatial.camera = Some(ViewportCamera {
            transform: Transform::IDENTITY,
            projection: Projection::Perspective(PerspectiveProjection {
                fov,
                aspect_ratio,
                near: 1.0,
                far: 2.0,
            }),
        });
        ViewportScene::decode(frame, &policy())
    };
    for (bits, aspect) in [(0x0080_0001, 0.5), (0x0040_0001, 1.0)] {
        let fov = f32::from_bits(bits);
        assert!((2.0 / fov / aspect).is_finite());
        assert!(((0.5 * fov).recip() / aspect).is_infinite());
        assert_eq!(decode(fov, aspect).unwrap_err(), SceneError::Spatial);
        decode(f32::from_bits(bits + 1), aspect).unwrap();
    }
    let narrow = f32::MIN_POSITIVE;
    decode(narrow, 1.0).unwrap();
    assert_eq!(decode(narrow * 0.5, 1.0).unwrap_err(), SceneError::Spatial);
    assert_eq!(decode(narrow, 0.5).unwrap_err(), SceneError::Spatial);
}
