//! Author-facing invariants with policy and transport disabled.

#[cfg(feature = "viewport")]
use lupum::viewport::*;
use lupum::{Capability, CapabilitySet, DefinitionError, Limits, Manifest};
use proptest::prelude::*;

#[test]
fn a_name_cannot_smuggle_a_second_namespace_or_empty_segment() {
    let limits = Limits::new(1, 1, 1).unwrap();
    for name in [
        "", ".", "only", ".op", "two.", "a..b", "A.b", "a.1", "a._", "a.b/c", "a.b\0", "a.α",
    ] {
        assert_eq!(
            Manifest::new(name, CapabilitySet::EMPTY, limits),
            Err(DefinitionError::Name)
        );
    }
    let manifest = Manifest::new("x2.plot_series", CapabilitySet::EMPTY, limits).unwrap();
    assert_eq!(
        manifest.required(),
        CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin])
    );
}

#[test]
fn zero_and_oversize_bounds_fail_at_declaration() {
    for (n, w, b) in [
        (0, 1, 1),
        (1, 0, 1),
        (1, 1, 0),
        (1, 1, 1_048_577),
        (1, 1, usize::MAX),
    ] {
        assert_eq!(Limits::new(n, w, b), Err(DefinitionError::Limits));
    }
}

#[cfg(feature = "viewport")]
fn reading(name: &str, value: f64) -> Telemetry {
    Telemetry {
        name: name.into(),
        unit: "1".into(),
        lane: None,
        value: TelemetryValue::F64(value),
    }
}

#[cfg(feature = "viewport")]
#[test]
fn one_invalid_write_poisons_the_entire_update() {
    let decode = |entry| {
        let mut builder = SceneBuilder::new(MeshSource::Screen);
        builder.add_telemetry(reading("valid", 1.0)).unwrap();
        builder.add_telemetry(entry).unwrap();
        builder.add_telemetry(reading("last", 2.0)).unwrap();
        ViewportScene::decode(builder.build().unwrap(), &ViewportPolicy::new(1024, 3))
    };
    for invalid in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(
            decode(reading("invalid", invalid)).unwrap_err(),
            SceneError::Domain
        );
    }
    for label in [
        "",
        " ",
        "caption\n",
        "é",
        "1234567890123456789012345678901234567890123456789",
    ] {
        assert_eq!(decode(reading(label, 3.0)).unwrap_err(), SceneError::Labels);
    }
}

#[cfg(feature = "viewport")]
#[test]
fn aggregate_limits_are_checked_before_scanning_or_copying() {
    let mut builder = SceneBuilder::new(MeshSource::Screen);
    for i in 0..MAX_TELEMETRY {
        builder.add_telemetry(reading(&i.to_string(), 0.0)).unwrap();
    }
    assert_eq!(
        builder.add_telemetry(reading("overflow", f64::NAN)),
        Err(SceneError::Telemetry)
    );
    for _ in 0..MAX_CONTROLS {
        builder.add_control(ViewportControl::Camera).unwrap();
    }
    assert_eq!(
        builder.add_control(ViewportControl::Camera),
        Err(SceneError::Control)
    );
    let raw = builder.build().unwrap();
    assert_eq!(raw.telemetry.len(), MAX_TELEMETRY);
    assert_eq!(raw.controls.len(), MAX_CONTROLS);
}

proptest! {
    #[cfg(feature = "viewport")]
    #[test]
    fn controls_are_closed_ordinals(options in 0..=MAX_OPTIONS+1, selected in 0..=MAX_OPTIONS+1) {
        let mut builder = SceneBuilder::new(MeshSource::Screen);
        builder.add_telemetry(reading("count", 1.0)).unwrap();
        builder.add_control(ViewportControl::Choice { name: "axis".into(), options, selected }).unwrap();
        let policy = ViewportPolicy::new(1024, 1).allow_controls().verify_telemetry(|_, e| *e == reading("count", 1.0));
        let result = ViewportScene::decode(builder.build().unwrap(), &policy);
        prop_assert_eq!(result.is_ok(), options <= MAX_OPTIONS && selected < options);
    }

    #[test]
    fn limit_intersection_never_broadens_either_grant(
        a in (1u64.., 1u64.., 1usize..=1<<20), b in (1u64.., 1u64.., 1usize..=1<<20)
    ) {
        let left = Limits::new(a.0,a.1,a.2).unwrap();
        let right = Limits::new(b.0,b.1,b.2).unwrap();
        let bound = left.intersect(right);
        prop_assert_eq!(bound, right.intersect(left));
        prop_assert_eq!((bound.steps(),bound.work(),bound.bytes()), (a.0.min(b.0),a.1.min(b.1),a.2.min(b.2)));
    }
}
