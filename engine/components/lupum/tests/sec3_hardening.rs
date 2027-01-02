//! Integration regression tests for SEC-3 `#![no_std]` core soundness.

#[cfg(feature = "viewport")]
#[test]
fn hostile_simplicial_mesh_rejected_before_incidence_scratch_alloc() {
    use lupum::viewport::*;

    let verts: Box<[Vec3]> = (0..16_384).map(|i| Vec3::new(i as f32, 0.0, 0.0)).collect();
    let tets: Box<[[u32; 4]]> = vec![[0, 1, 2, 3]; 16_384].into();
    let ch = FieldChannel {
        name: "rho".into(),
        unit: "1".into(),
        scale_to_si: 1.0,
        kind: FieldKind::Scalar,
        site: FieldSite::Vertex,
        layout: FieldLayout::Linear,
        range: [-1.0, 1.0],
        exact_zero: false,
        samples: vec![0.0; 16_384].into(),
    };
    let frame = SceneFrame::new(
        MeshSource::Simplicial(SimplicialMesh {
            vertices: verts,
            elements: Simplices::Tetrahedra(tets),
        }),
        Box::new([ch]),
        Box::new([RenderLayer::MarchingTetrahedra {
            channel: 0,
            threshold: 0.0,
            color: None,
        }]),
    );
    let policy = ViewportPolicy::new(64 << 20, 64);
    let alloc = allocation_counter::measure(|| {
        assert_eq!(
            ViewportScene::decode(frame, &policy).err(),
            Some(SceneError::Work)
        );
    });
    assert_eq!(alloc.bytes_total, 0);
}

#[cfg(feature = "viewport")]
#[test]
fn simplicial_ribbons_round_trip_and_overlimit_precedence() {
    use lupum::viewport::*;

    let make = || {
        let mut verts = Vec::with_capacity(18);
        for y in [0.0, 1.0] {
            for x in 0..=8 {
                verts.push(Vec3::new(x as f32, y, 0.0));
            }
        }
        let mut tris = Vec::with_capacity(16);
        for i in 0u32..8 {
            tris.push([i, i + 1, 10 + i]);
            tris.push([i, 10 + i, 9 + i]);
        }
        SceneFrame::new(
            MeshSource::Simplicial(SimplicialMesh {
                vertices: verts.into(),
                elements: Simplices::Triangles(tris.into()),
            }),
            Box::new([FieldChannel {
                name: "w".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::WhitneyOne,
                site: FieldSite::Edge,
                layout: FieldLayout::Linear,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![0.0; 33].into(),
            }]),
            Box::new([RenderLayer::FieldlineRibbons {
                channel: 0,
                seeds: 2,
                steps: 4,
            }]),
        )
    };
    let scene = ViewportScene::decode(make(), &ViewportPolicy::new(1 << 20, 64)).unwrap();
    assert_eq!(scene.display_items(), 8);
    let exact = ViewportPolicy::new(scene.payload_bytes() as u32, scene.display_items());
    assert!(ViewportScene::decode(make(), &exact).is_ok());

    let over = SceneFrame::new(
        MeshSource::Simplicial(SimplicialMesh {
            vertices: vec![Vec3::ZERO; 4].into(),
            elements: Simplices::Tetrahedra(vec![[0, 1, 2, 3]; MAX_EXPLICIT_SIMPLICES + 1].into()),
        }),
        Box::new([FieldChannel {
            name: "rho".into(),
            unit: "1".into(),
            scale_to_si: 1.0,
            kind: FieldKind::Scalar,
            site: FieldSite::Vertex,
            layout: FieldLayout::Linear,
            range: [-1.0, 1.0],
            exact_zero: false,
            samples: vec![0.0; 4].into(),
        }]),
        Box::new([RenderLayer::MarchingTetrahedra {
            channel: 0,
            threshold: 0.0,
            color: None,
        }]),
    );
    assert_eq!(
        ViewportScene::decode(over, &ViewportPolicy::new(4 << 20, 2_000_000)).err(),
        Some(SceneError::MeshLimit)
    );
}

#[cfg(feature = "viewport")]
#[test]
fn hostile_malformed_layer_and_oversized_unit_rejected_before_incidence_scratch_alloc() {
    use lupum::viewport::*;

    // Malformed threshold on a large tetrahedral mesh must fail before mesh::validate allocates.
    let verts: Box<[Vec3]> = (0..16_384).map(|i| Vec3::new(i as f32, 0.0, 0.0)).collect();
    let tets: Box<[[u32; 4]]> = vec![[0, 1, 2, 3]; 16_384].into();
    let make_rho = || FieldChannel {
        name: "rho".into(),
        unit: "1".into(),
        scale_to_si: 1.0,
        kind: FieldKind::Scalar,
        site: FieldSite::Vertex,
        layout: FieldLayout::Linear,
        range: [-1.0, 1.0],
        exact_zero: false,
        samples: vec![0.0; 16_384].into(),
    };
    let malformed = SceneFrame::new(
        MeshSource::Simplicial(SimplicialMesh {
            vertices: verts.clone(),
            elements: Simplices::Tetrahedra(tets.clone()),
        }),
        Box::new([make_rho()]),
        Box::new([RenderLayer::MarchingTetrahedra {
            channel: 0,
            threshold: 99.0,
            color: None,
        }]),
    );
    let policy = ViewportPolicy::new(64 << 20, 64);
    let alloc = allocation_counter::measure(|| {
        assert_eq!(
            ViewportScene::decode(malformed, &policy).err(),
            Some(SceneError::Work)
        );
    });
    assert_eq!(alloc.bytes_total, 0);

    // Out-of-bounds channel on a large tetrahedral mesh must also reject before scratch alloc.
    let missing_channel = SceneFrame::new(
        MeshSource::Simplicial(SimplicialMesh {
            vertices: verts.clone(),
            elements: Simplices::Tetrahedra(tets.clone()),
        }),
        Box::new([make_rho()]),
        Box::new([RenderLayer::MarchingTetrahedra {
            channel: 1,
            threshold: 0.0,
            color: None,
        }]),
    );
    let alloc = allocation_counter::measure(|| {
        assert_eq!(
            ViewportScene::decode(missing_channel, &policy).err(),
            Some(SceneError::Work)
        );
    });
    assert_eq!(alloc.bytes_total, 0);

    // Oversized identical unit strings on DualCompare must reject by work (or label length)
    // without comparing unvalidated strings or allocating incidence scratch.
    let big_unit: Box<str> = "m".repeat(4096).into();
    let make_ch = |name: &str| FieldChannel {
        name: name.into(),
        unit: big_unit.clone(),
        scale_to_si: 1.0,
        kind: FieldKind::Scalar,
        site: FieldSite::Vertex,
        layout: FieldLayout::Linear,
        range: [-1.0, 1.0],
        exact_zero: false,
        samples: vec![0.0; 16_384].into(),
    };
    let oversized_units = SceneFrame::new(
        MeshSource::Simplicial(SimplicialMesh {
            vertices: verts,
            elements: Simplices::Tetrahedra(tets),
        }),
        Box::new([make_ch("a"), make_ch("b")]),
        Box::new([RenderLayer::DualCompare {
            left: 0,
            right: 1,
            mode: CompareMode::SideBySide,
        }]),
    );
    let alloc = allocation_counter::measure(|| {
        assert_eq!(
            ViewportScene::decode(oversized_units, &policy).err(),
            Some(SceneError::Work)
        );
    });
    assert_eq!(alloc.bytes_total, 0);
}

#[cfg(feature = "viewport")]
#[test]
fn simplicial_scratch_byte_bounds_independently_verified() {
    use lupum::viewport::*;

    // Independent byte accounting for default Spatial, 1 channel ("w", "1"), 1 layer:
    // header (72 + 44) + channel desc (25) + layer desc (12) + labels (2) = 155 fixed bytes.
    let check_case = |make: &dyn Fn() -> SceneFrame, expected_bytes: u32, work_limit: u64| {
        let exact = ViewportPolicy::new(expected_bytes, work_limit);
        let scene = ViewportScene::decode(make(), &exact).expect("exact budget should admit");
        assert_eq!(scene.payload_bytes(), u64::from(expected_bytes));

        let short = ViewportPolicy::new(expected_bytes - 1, work_limit);
        let frame = make();
        let alloc = allocation_counter::measure(|| {
            assert_eq!(
                ViewportScene::decode(frame, &short).err(),
                Some(SceneError::Bytes)
            );
        });
        assert_eq!(alloc.bytes_total, 0);
    };

    // 1. Triangle-dominated scratch: V=18 (12*V=216), T=16 (48*T=768 -> dominates), S=33.
    //    155 + 4*33 + 12*18 + 12*16 + 768 = 1463.
    let make_tri = || {
        let mut verts = Vec::with_capacity(18);
        for y in [0.0, 1.0] {
            for x in 0..=8 {
                verts.push(Vec3::new(x as f32, y, 0.0));
            }
        }
        let mut tris = Vec::with_capacity(16);
        for i in 0u32..8 {
            tris.push([i, i + 1, 10 + i]);
            tris.push([i, 10 + i, 9 + i]);
        }
        SceneFrame::new(
            MeshSource::Simplicial(SimplicialMesh {
                vertices: verts.into(),
                elements: Simplices::Triangles(tris.into()),
            }),
            Box::new([FieldChannel {
                name: "w".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::WhitneyOne,
                site: FieldSite::Edge,
                layout: FieldLayout::Linear,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![0.0; 33].into(),
            }]),
            Box::new([RenderLayer::FieldlineRibbons {
                channel: 0,
                seeds: 2,
                steps: 4,
            }]),
        )
    };
    check_case(&make_tri, 1463, 64);

    // 2. Tetrahedral-dominated scratch: V=4 (12*V=48), T=1 (112*T=112 -> dominates), S=4.
    //    155 + 4*4 + 12*4 + 16*1 + 112 = 347.
    let make_tet = || {
        SceneFrame::new(
            MeshSource::Simplicial(SimplicialMesh {
                vertices: Box::new([
                    Vec3::new(0.0, 0.0, 0.0),
                    Vec3::new(1.0, 0.0, 0.0),
                    Vec3::new(0.0, 1.0, 0.0),
                    Vec3::new(0.0, 0.0, 1.0),
                ]),
                elements: Simplices::Tetrahedra(Box::new([[0, 1, 2, 3]])),
            }),
            Box::new([FieldChannel {
                name: "w".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::Scalar,
                site: FieldSite::Vertex,
                layout: FieldLayout::Linear,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![0.0; 4].into(),
            }]),
            Box::new([RenderLayer::MarchingTetrahedra {
                channel: 0,
                threshold: 0.0,
                color: None,
            }]),
        )
    };
    check_case(&make_tet, 347, 64);

    // 3. Vertex-dominated scratch: V=10 (12*V=120 -> dominates), T=1 (48*T=48), S=3.
    //    155 + 4*3 + 12*10 + 12*1 + 120 = 419.
    let make_vert = || {
        let mut verts = vec![
            Vec3::new(0.0, 0.0, 0.0),
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
        ];
        for i in 1..=7 {
            verts.push(Vec3::new(i as f32, 2.0, 0.0));
        }
        SceneFrame::new(
            MeshSource::Simplicial(SimplicialMesh {
                vertices: verts.into(),
                elements: Simplices::Triangles(Box::new([[0, 1, 2]])),
            }),
            Box::new([FieldChannel {
                name: "w".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::WhitneyOne,
                site: FieldSite::Edge,
                layout: FieldLayout::Linear,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![0.0; 3].into(),
            }]),
            Box::new([RenderLayer::FieldlineRibbons {
                channel: 0,
                seeds: 1,
                steps: 2,
            }]),
        )
    };
    check_case(&make_vert, 419, 64);
}

#[cfg(feature = "viewport")]
#[test]
fn preflight_catches_whitney_lic_and_periodic_layers_before_sample_scan() {
    use lupum::viewport::*;

    // 1. Valid WhitneyLic on staggered Edge channel (4x4 Sheet -> 16 * 3 = 48 items).
    //    NaN in samples would yield SceneError::Domain if preflight missed the work check.
    let make_lic = |sample: f32| {
        SceneFrame::new(
            MeshSource::Sheet(CubicalLattice {
                extents: [4, 4],
                spacing: [1.0, 1.0],
                boundary: [BoundaryMode::Bounded, BoundaryMode::Bounded],
                mask: None,
            }),
            Box::new([FieldChannel {
                name: "flux".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::WhitneyOne,
                site: FieldSite::Edge,
                layout: FieldLayout::XFastest,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![sample; 40].into(),
            }]),
            Box::new([RenderLayer::WhitneyLic {
                slice: FieldSlice {
                    channel: 0,
                    axis: SliceAxis::Z,
                    index: 0,
                },
                steps: 3,
            }]),
        )
    };
    assert_eq!(
        ViewportScene::decode(make_lic(f32::NAN), &ViewportPolicy::new(1 << 20, 47)).err(),
        Some(SceneError::Work)
    );
    let lic = ViewportScene::decode(make_lic(0.0), &ViewportPolicy::new(1 << 20, 48)).unwrap();
    assert_eq!(lic.display_items(), 48);

    // 2. Fully periodic 2x2x2 Cubical cell shell (2 * 6 * 2 * 2 * 2 = 96 items).
    let make_shell = |sample: f32| {
        SceneFrame::new(
            MeshSource::Cubical(CubicalLattice {
                extents: [2, 2, 2],
                spacing: [1.0, 1.0, 1.0],
                boundary: [
                    BoundaryMode::Periodic,
                    BoundaryMode::Periodic,
                    BoundaryMode::Periodic,
                ],
                mask: None,
            }),
            Box::new([FieldChannel {
                name: "rho".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::Scalar,
                site: FieldSite::Cell,
                layout: FieldLayout::XFastest,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![sample; 8].into(),
            }]),
            Box::new([RenderLayer::MarchingTetrahedra {
                channel: 0,
                threshold: 0.0,
                color: None,
            }]),
        )
    };
    let shell_policy = |items| {
        ViewportPolicy::new(1 << 20, items).extensions(Extensions {
            cell_shells: true,
            ..Extensions::default()
        })
    };
    assert_eq!(
        ViewportScene::decode(make_shell(f32::NAN), &shell_policy(95)).err(),
        Some(SceneError::Work)
    );
    let shell = ViewportScene::decode(make_shell(0.0), &shell_policy(96)).unwrap();
    assert_eq!(shell.display_items(), 96);

    // 3. Fully periodic 2x2 Sheet cell isolines (2 * 2 * 2 * 1 = 8 items).
    let make_iso = |sample: f32| {
        SceneFrame::new(
            MeshSource::Sheet(CubicalLattice {
                extents: [2, 2],
                spacing: [1.0, 1.0],
                boundary: [BoundaryMode::Periodic, BoundaryMode::Periodic],
                mask: None,
            }),
            Box::new([FieldChannel {
                name: "phi".into(),
                unit: "1".into(),
                scale_to_si: 1.0,
                kind: FieldKind::Scalar,
                site: FieldSite::Cell,
                layout: FieldLayout::XFastest,
                range: [-1.0, 1.0],
                exact_zero: false,
                samples: vec![sample; 4].into(),
            }]),
            Box::new([RenderLayer::Isolines {
                slice: FieldSlice {
                    channel: 0,
                    axis: SliceAxis::Z,
                    index: 0,
                },
                levels: Box::new([0.0]),
            }]),
        )
    };
    let iso_policy = |items| {
        ViewportPolicy::new(1 << 20, items).extensions(Extensions {
            isolines: true,
            ..Extensions::default()
        })
    };
    assert_eq!(
        ViewportScene::decode(make_iso(f32::NAN), &iso_policy(7)).err(),
        Some(SceneError::Work)
    );
    let iso = ViewportScene::decode(make_iso(0.0), &iso_policy(8)).unwrap();
    assert_eq!(iso.display_items(), 8);
}
