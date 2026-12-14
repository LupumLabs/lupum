//! Exact-boundary tests for the generated Lean shadow probe.

use horatio::{
    DifferentialInputs, Refusal, UncheckedDifferentialFiles, UncheckedLeanFiles,
    validate_differential,
};

const PRODUCTION_TYPES: &str = "prefix\n  _gate : core.marker.PhantomData G\nsuffix\n";
const PROBE_TYPES: &str =
    "prefix\n  _gate : core.marker.PhantomData (core.marker.PhantomData G)\nsuffix\n";

fn generated(types: &str) -> UncheckedLeanFiles<'_> {
    UncheckedLeanFiles {
        types,
        functions: "functions\n",
        types_external: "types external\n",
        functions_external: "functions external\n",
    }
}

fn inputs<'a>(production: &'a str, probe: &'a str) -> DifferentialInputs<'a> {
    DifferentialInputs::try_from(UncheckedDifferentialFiles {
        production: generated(production),
        probe: generated(probe),
    })
    .unwrap()
}

#[test]
fn the_exact_nested_marker_delta_is_accepted() {
    assert_eq!(
        validate_differential(inputs(PRODUCTION_TYPES, PROBE_TYPES)),
        Ok(())
    );
}

#[test]
fn a_nonunique_production_field_is_refused() {
    let production = PRODUCTION_TYPES.repeat(2);
    assert_eq!(
        validate_differential(inputs(&production, PROBE_TYPES)),
        Err(Refusal::Differential(
            "production marker field is not unique"
        ))
    );
}

#[test]
fn another_type_delta_is_refused() {
    let probe = PROBE_TYPES.replace("suffix", "changed");
    assert_eq!(
        validate_differential(inputs(PRODUCTION_TYPES, &probe)),
        Err(Refusal::Differential(
            "types differ outside the nested marker sentinel"
        ))
    );
}

#[test]
fn a_function_delta_is_refused() {
    let inputs = DifferentialInputs::try_from(UncheckedDifferentialFiles {
        production: generated(PRODUCTION_TYPES),
        probe: UncheckedLeanFiles {
            types: PROBE_TYPES,
            functions: "changed\n",
            types_external: "types external\n",
            functions_external: "functions external\n",
        },
    })
    .unwrap();
    assert_eq!(
        validate_differential(inputs),
        Err(Refusal::Differential("function declarations changed"))
    );
}
