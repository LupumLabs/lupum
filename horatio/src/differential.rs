//! Exact-boundary validation for the generated Lean probe.

use super::{DifferentialInputs, Refusal};

/// Validates that Aeneas observed only the nested marker sentinel.
///
/// # Errors
///
/// Any difference outside the exact generated field type is refused.
pub fn validate_differential(inputs: DifferentialInputs<'_>) -> Result<(), Refusal> {
    let production = &inputs.production.0;
    let probe = &inputs.probe.0;
    if production.functions != probe.functions {
        return Err(Refusal::Differential("function declarations changed"));
    }
    if production.types_external != probe.types_external {
        return Err(Refusal::Differential("type extension template changed"));
    }
    if production.functions_external != probe.functions_external {
        return Err(Refusal::Differential("function extension template changed"));
    }

    const PRODUCTION_FIELD: &str = "  _gate : core.marker.PhantomData G\n";
    const PROBE_FIELD: &str = "  _gate : core.marker.PhantomData (core.marker.PhantomData G)\n";
    if production.types.matches(PRODUCTION_FIELD).count() != 1 {
        return Err(Refusal::Differential(
            "production marker field is not unique",
        ));
    }
    let expected = production.types.replacen(PRODUCTION_FIELD, PROBE_FIELD, 1);
    if probe.types != expected {
        return Err(Refusal::Differential(
            "types differ outside the nested marker sentinel",
        ));
    }
    Ok(())
}
