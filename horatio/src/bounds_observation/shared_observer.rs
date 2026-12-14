//! Closed reconciliation of the actual shared-policy Intuit adapter capture.
//!
//! Policy bodies retain their existing qualification. Reached Intuit carriers
//! and functions are checked before reuse, with mandatory kernel equalities for
//! every function. Adapter bodies remain verbatim, including semantic controls.
//! The emitted error discriminant uses the same generator with a scoped instance.
//! This text boundary establishes no native loan, issuance or compiler adequacy.

use super::{Error, Reason, Result, observer, shared_policy};
use serde::Serialize;
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

/// Actual adapter carriers, in emitted order.
pub const NEW_TYPES: &[&str] = &[
    "shared_bounds_intuit.ObserverError",
    "shared_bounds_intuit.SharedBoundsAnswer",
];

/// Actual constants, borrowing getters and adapter calls, in emitted order.
pub const NEW_FUNCTIONS: &[&str] = &[
    "shared_bounds_intuit.ACCESS",
    "shared_bounds_intuit.VALUES",
    "shared_bounds_intuit.SharedBoundsAnswer.impl.view",
    "shared_bounds_intuit.SharedBoundsAnswer.impl.class",
    "shared_bounds_intuit.SharedBoundsAnswer.impl.outcome",
    "shared_bounds_intuit.class_world",
    "shared_bounds_intuit.evaluate_class",
    "shared_bounds_intuit.evaluate_observed",
    "shared_bounds_intuit.observe_evaluate",
];

/// Discriminant declarations produced by the pinned generator and kernel-audited.
pub const DISCRIMINANT_DECLARATIONS: &[&str] = &[
    "shared_bounds_intuit.ObserverError.read_discriminant",
    "shared_bounds_intuit.instDiscriminantObserverErrorIsize",
];

const VOCABULARY: &[&str] = &[
    "Array",
    "Slice",
    "Frame",
    "Model",
    "Formula",
    "Query",
    "Evaluation",
    "intuit",
    "shared_bounds",
    "shared_bounds_intuit",
    "usize",
    "ACCESS",
    "VALUES",
    "class",
    "Z0",
    "Z1",
    "Z2",
    "L0",
    "L1",
    "R0",
    "R1",
    "B",
    "access",
    "values",
    "nodes",
    "scratch",
    "construction_limits",
    "evaluation_limits",
    "m",
    "j",
    "error",
    "refusal",
    "s",
];

// Aeneas's attribute emits its anonymous instance at root. Scope only that
// command so another captured ObserverError can coexist without name collision.
const ERROR_DISCRIMINANT: &str = "#eval show Lean.Elab.Command.CommandElabM Unit from do\n  let commands ← Lean.Elab.Command.liftTermElabM\n    (Aeneas.Discriminant.generateReadDiscriminantCmds\n      ``issy_lifecycle.shared_bounds_intuit.ObserverError .Isize none)\n  match commands with\n  | [helper, instanceCmd] =>\n    Lean.Elab.Command.withScope\n      (fun scope => { scope with currNamespace := .anonymous })\n      (Lean.Elab.Command.elabCommand helper)\n    Lean.Elab.Command.withScope\n      (fun scope => { scope with currNamespace := `issy_lifecycle.shared_bounds_intuit })\n      (Lean.Elab.Command.elabCommand instanceCmd)\n  | _ => throwError \"Unexpected discriminant generator output\"\n\n";

/// Exact ordered inventory of the joined capture and its additive adapter.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Inventory {
    /// Every original type and definition, in emitted order.
    pub original: shared_policy::Census,
    /// Adapter carriers and definitions retained in the caller.
    pub retained: shared_policy::Census,
    /// Canonical Intuit declarations qualified before removal.
    pub intuit: shared_policy::Census,
}

/// Prepared sources whose correspondence still requires kernel compilation.
#[derive(Debug)]
pub struct Prepared {
    /// The existing qualified shared policy, unchanged by adapter integration.
    pub policy: shared_policy::Prepared,
    /// Actual adapter using canonical shared policy and Intuit by import.
    pub caller: String,
    /// Captured Intuit functions and fifty mandatory kernel equality guards.
    pub correspondence: String,
    /// Validated Rust identity metadata for fourteen carriers and fifty functions.
    pub identities: Vec<observer::RustIdentity>,
    /// Closed declaration inventories, without a semantic adequacy claim.
    pub inventory: Inventory,
}

fn ordered_inventory(
    blocks: &BTreeMap<&str, observer::Block<'_>>,
    expected: &[String],
) -> Result<Vec<String>> {
    let mut actual: Vec<_> = blocks.iter().collect();
    actual.sort_by_key(|(_, block)| block.position);
    if !actual.iter().map(|(name, _)| **name).eq(expected.iter()) {
        return Err(Error::new(
            Reason::Inventory,
            "shared observer ordered declaration census differs",
        ));
    }
    Ok(expected.to_vec())
}

fn expected_inventory(intuit: &[&str], policy: &[&str], adapter: &[&str]) -> Vec<String> {
    intuit
        .iter()
        .map(|name| format!("intuit.{name}"))
        .chain(policy.iter().chain(adapter).map(|name| (*name).to_owned()))
        .collect()
}

fn retain_adapter(output: &mut String, block: &observer::Block<'_>, name: &str) -> Result<()> {
    let (kind, attributes): (&str, &[&str]) = match name {
        "shared_bounds_intuit.ObserverError" => ("inductive", &["discriminant isize"]),
        "shared_bounds_intuit.SharedBoundsAnswer" => ("structure", &[]),
        "shared_bounds_intuit.ACCESS" | "shared_bounds_intuit.VALUES" => {
            ("def", &["global_simps", "irreducible"])
        }
        _ => ("def", &[]),
    };
    if block.definition.split_whitespace().next() != Some(kind) || block.attributes != attributes {
        return Err(Error::new(
            Reason::Shape,
            format!("shared observer declaration kind or attributes differ: {name}"),
        ));
    }
    // Lean quotes this keyword field. Normalize only that spelling for the
    // existing lexical validator; retain the original emitted body below.
    let validation = block.definition.replace("«class»", "class");
    super::generated_declaration_with_vocabulary(&validation, VOCABULARY, &[]).map_err(
        |error| {
            Error::new(
                error.reason,
                format!("shared observer {name}: {}", error.detail),
            )
        },
    )?;
    if name == "shared_bounds_intuit.ObserverError" {
        output.push_str(&block.original.replacen("@[discriminant isize]\n", "", 1));
    } else {
        output.push_str(block.original);
    }
    output.push_str("\n\n");
    Ok(())
}

/// Separates the prepared policy from the actual generated observation adapter.
///
/// The raw envelope must be the maintained SharedBounds split capture. All
/// reached canonical declarations are qualified before removal. Semantic
/// changes to owned policy or adapter bodies remain available to kernel controls.
pub fn prepare(
    raw_types: &str,
    raw_funs: &str,
    canonical_types: &str,
    canonical_bounds: &str,
    intuit_types: &str,
    intuit_funs: &str,
) -> Result<Prepared> {
    let types = observer::blocks(raw_types, "issy_lifecycle", None)?;
    let funs = observer::blocks(raw_funs, "issy_lifecycle", None)?;
    let policy_types: Vec<_> = shared_policy::SHARED_TYPES
        .iter()
        .chain(shared_policy::NEW_TYPES)
        .copied()
        .collect();
    let policy_funs: Vec<_> = shared_policy::SHARED_FUNCTIONS
        .iter()
        .chain(shared_policy::NEW_FUNCTIONS)
        .copied()
        .collect();
    let original = shared_policy::Census {
        types: ordered_inventory(
            &types,
            &expected_inventory(observer::INTUIT_TYPES, &policy_types, NEW_TYPES),
        )?,
        functions: ordered_inventory(
            &funs,
            &expected_inventory(observer::INTUIT_FUNCTIONS, &policy_funs, NEW_FUNCTIONS),
        )?,
    };
    let policy = shared_policy::prepare(
        &observer::filtered(raw_types, &types, &policy_types)?,
        &observer::filtered(raw_funs, &funs, &policy_funs)?,
        canonical_types,
        canonical_bounds,
    )?;
    let qualified = observer::qualify_intuit(
        &types,
        &funs,
        intuit_types,
        intuit_funs,
        "issy_lifecycle.shared_bounds_intuit_capture",
    )?;
    let mut caller = "-- Generated by Aeneas; shared declarations checked by issy-bounds.\nimport Issy.Lifecycle.SharedBounds.Funs\nimport Issy.Lifecycle.SharedBoundsIntuitShared\nopen Aeneas Aeneas.Std Result ControlFlow Error\nset_option linter.dupNamespace false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\n\nnamespace issy_lifecycle\n\n".to_owned();
    for (blocks, names) in [(&types, NEW_TYPES), (&funs, NEW_FUNCTIONS)] {
        for name in names {
            retain_adapter(&mut caller, &blocks[name], name)?;
        }
        if names == NEW_TYPES {
            caller.push_str(ERROR_DISCRIMINANT);
        }
    }
    caller.push_str("end issy_lifecycle\n");
    super::bounded(&caller)?;
    Ok(Prepared {
        policy,
        caller,
        correspondence: qualified.correspondence,
        identities: qualified.identities,
        inventory: Inventory {
            original,
            retained: shared_policy::Census {
                types: NEW_TYPES.iter().map(|name| (*name).to_owned()).collect(),
                functions: NEW_FUNCTIONS
                    .iter()
                    .map(|name| (*name).to_owned())
                    .collect(),
            },
            intuit: shared_policy::Census {
                types: observer::INTUIT_TYPES
                    .iter()
                    .map(|name| format!("intuit.{name}"))
                    .collect(),
                functions: observer::INTUIT_FUNCTIONS
                    .iter()
                    .map(|name| format!("intuit.{name}"))
                    .collect(),
            },
        },
    })
}

/// One-site source controls for the actual observation adapter contact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mutation {
    /// Query a fixed world while retaining the actual observation class.
    WrongAdapterWorld,
    /// Replace one canonical valuation bit.
    WrongAdapterTable,
    /// Relabel the first actual Frame error as a Model error.
    WrongFirstErrorStage,
    /// Replace the actual evaluation refusal with a fabricated overflow refusal.
    WrongActualRefusal,
}

impl Mutation {
    /// Independent actual source controls, in stable runner order.
    pub const ALL: [Self; 4] = [
        Self::WrongAdapterWorld,
        Self::WrongAdapterTable,
        Self::WrongFirstErrorStage,
        Self::WrongActualRefusal,
    ];

    /// Stable evidence-directory name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::WrongAdapterWorld => "wrong_adapter_world",
            Self::WrongAdapterTable => "wrong_adapter_table",
            Self::WrongFirstErrorStage => "wrong_first_error_stage",
            Self::WrongActualRefusal => "wrong_actual_refusal",
        }
    }

    /// Sole mutable copied-source contact.
    pub const fn path(self) -> &'static str {
        "lifecycle/shared_bounds_intuit.rs"
    }

    /// Unchanged handwritten module required to reject the actual control.
    pub const fn expected_module(self) -> &'static str {
        "Minerva.Verification.Issy.SharedBoundsObserverGenerated"
    }

    /// Exact generated-contact theorem required to reject the actual control.
    pub const fn expected_declaration(self) -> &'static str {
        match self {
            Self::WrongAdapterTable => "canonical_tables_exact",
            _ => "reached_calls_exact",
        }
    }

    /// Mutates one exact source site, refusing absent or ambiguous inputs.
    pub fn apply(self, source: &str) -> Result<String> {
        let (before, after) = match self {
            Self::WrongAdapterWorld => ("class_world(class)", "{ let _ = class; 0 }"),
            Self::WrongAdapterTable => (
                "const VALUES: [bool; 16] = [\n    false, false, false, false, false, false, true,",
                "const VALUES: [bool; 16] = [\n    false, false, false, false, false, false, false,",
            ),
            Self::WrongFirstErrorStage => (
                "Err(error) => return Err(ObserverError::Frame(error)),",
                "Err(error) => return Err(ObserverError::Model(error)),",
            ),
            Self::WrongActualRefusal => (
                "Err(refusal) => Err(ObserverError::Evaluation(refusal)),",
                "Err(_refusal) => Err(ObserverError::Evaluation(Refusal::Overflow)),",
            ),
        };
        super::replace_once(source, before, after)
    }
}
