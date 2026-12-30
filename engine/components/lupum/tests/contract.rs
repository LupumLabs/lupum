//! Author-facing invariants with policy and transport disabled.

use lupum::view::{MAX_CONTROLS, MAX_LAYERS, MAX_OPTIONS, MAX_SAMPLES, Plot, Scene, ViewError};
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

#[test]
fn one_invalid_write_poisons_the_entire_update() {
    for invalid in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(
            Scene::build(|f| {
                f.metric("valid", 1.0)?;
                let _ = f.plot("refused", Plot::Line, &[0.0, invalid]);
                let _ = f.metric("ignored", 2.0);
                Err(ViewError::Selection)
            }),
            Err(ViewError::NonFinite)
        );
        assert_eq!(
            Scene::build(|f| {
                let _ = f.metric("invalid", invalid);
                Ok(())
            }),
            Err(ViewError::NonFinite)
        );
    }
    for label in [
        "",
        " ",
        "caption\n",
        "é",
        "1234567890123456789012345678901234567890123456789",
    ] {
        assert_eq!(
            Scene::build(|f| f.metric(label, 3.0)),
            Err(ViewError::Caption)
        );
    }
}

#[test]
fn aggregate_limits_are_checked_before_scanning_or_copying() {
    assert_eq!(
        Scene::build(|f| {
            f.plot("one", Plot::Line, &[0.0; MAX_SAMPLES])?;
            f.plot("two", Plot::Bars, &[f64::NAN])
        }),
        Err(ViewError::Samples)
    );
    assert_eq!(
        Scene::build(|f| f.plot("none", Plot::Line, &[])),
        Err(ViewError::Samples)
    );
    assert_eq!(
        Scene::build(|f| {
            for _ in 0..=MAX_LAYERS {
                f.metric("x", 1.0)?;
            }
            Ok(())
        }),
        Err(ViewError::Layers)
    );
    assert_eq!(
        Scene::build(|f| {
            for _ in 0..=MAX_CONTROLS {
                f.control("x", 2, 1)?;
            }
            Ok(())
        }),
        Err(ViewError::Controls)
    );
}

proptest! {
    #[test]
    fn controls_are_closed_ordinals(options in 0..=MAX_OPTIONS+1, selected in 0..=MAX_OPTIONS+1) {
        let result = Scene::build(|f| f.control("axis", options, selected));
        prop_assert_eq!(result.is_ok(), options <= MAX_OPTIONS && selected < options);
    }

    #[test]
    fn limit_intersection_never_broadens_either_grant(
        a in (1u16.., 1u32.., 1usize..=1<<20), b in (1u16.., 1u32.., 1usize..=1<<20)
    ) {
        let left = Limits::new(a.0,a.1,a.2).unwrap();
        let right = Limits::new(b.0,b.1,b.2).unwrap();
        let bound = left.intersect(right);
        prop_assert_eq!(bound, right.intersect(left));
        prop_assert_eq!((bound.steps(),bound.work(),bound.bytes()), (a.0.min(b.0),a.1.min(b.1),a.2.min(b.2)));
    }
}
