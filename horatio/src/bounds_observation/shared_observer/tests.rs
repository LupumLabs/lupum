//! Pure reconciliation controls over the retained actual joined capture.

use super::*;

const TYPES: &str = include_str!("../../../tests/fixtures/shared-bounds-observer/Types.lean");
const FUNS: &str = include_str!("../../../tests/fixtures/shared-bounds-observer/Funs.lean");
const CANONICAL_TYPES: &str = include_str!("../../../../proofs/Issy/Issy/Lifecycle/Types.lean");
const CANONICAL_BOUNDS: &str = include_str!("../../../../proofs/Issy/Issy/Lifecycle/Bounds.lean");
const POLICY_TYPES: &str =
    include_str!("../../../../proofs/Issy/Issy/Lifecycle/SharedBounds/Types.lean");
const POLICY_FUNS: &str =
    include_str!("../../../../proofs/Issy/Issy/Lifecycle/SharedBounds/Funs.lean");
const INTUIT_TYPES: &str = include_str!("../../../../proofs/MinervaExtract/Intuit/Types.lean");
const INTUIT_FUNS: &str = include_str!("../../../../proofs/MinervaExtract/Intuit/Funs.lean");
const SOURCE: &str = include_str!("../../../../proofs/Issy/lifecycle/shared_bounds_intuit.rs");

fn replace_once(source: &str, needle: &str, replacement: &str) -> String {
    assert_eq!(source.matches(needle).count(), 1, "one site: {needle}");
    assert_ne!(needle, replacement);
    source.replacen(needle, replacement, 1)
}

fn maintained_funs() -> String {
    // The fixture is the byte-exact probe. Only its selected output subdir
    // differs from the maintained profile; no emitted declaration is rewritten.
    replace_once(
        FUNS,
        "import Issy.Lifecycle.SharedObserverProbe.Types\n",
        "import Issy.Lifecycle.SharedBounds.Types\n",
    )
}

fn assemble(types: &str, funs: &str) -> Result<Prepared> {
    prepare(
        types,
        funs,
        CANONICAL_TYPES,
        CANONICAL_BOUNDS,
        INTUIT_TYPES,
        INTUIT_FUNS,
    )
}

fn refusal(types: &str, funs: &str) -> Error {
    assemble(types, funs).expect_err("changed input must be refused")
}

fn edit_block(source: &str, name: &str, edit: impl FnOnce(&str) -> String) -> String {
    let parsed = observer::blocks(source, "issy_lifecycle", None).unwrap();
    let original = parsed[name].original;
    replace_once(source, original, &edit(original))
}

fn adapter_blocks(caller: &str) -> String {
    let original = replace_once(caller, ERROR_DISCRIMINANT, "");
    replace_once(
        &original,
        "inductive shared_bounds_intuit.ObserverError",
        "@[discriminant isize]\ninductive shared_bounds_intuit.ObserverError",
    )
}

#[test]
fn actual_joined_capture_preserves_policy_bytes_and_complete_adapter_blocks() {
    let funs = maintained_funs();
    let prepared = assemble(TYPES, &funs).unwrap();
    assert_eq!(prepared.policy.types, POLICY_TYPES);
    assert_eq!(prepared.policy.funs, POLICY_FUNS);
    assert_eq!(prepared.policy.inventory.qualifications.len(), 10);
    assert_eq!(prepared.inventory.original.types.len(), 31);
    assert_eq!(prepared.inventory.original.functions.len(), 96);
    assert_eq!(prepared.inventory.retained.types, NEW_TYPES);
    assert_eq!(prepared.inventory.retained.functions, NEW_FUNCTIONS);
    assert_eq!(prepared.inventory.intuit.types.len(), 14);
    assert_eq!(prepared.inventory.intuit.functions.len(), 50);
    assert_eq!(
        super::super::imports(&prepared.caller).unwrap(),
        [
            "Issy.Lifecycle.SharedBounds.Funs",
            "Issy.Lifecycle.SharedBoundsIntuitShared"
        ]
    );
    let original_envelope = adapter_blocks(&prepared.caller);
    let caller = observer::blocks(&original_envelope, "issy_lifecycle", None).unwrap();
    for (source, names) in [(TYPES, NEW_TYPES), (funs.as_str(), NEW_FUNCTIONS)] {
        let original = observer::blocks(source, "issy_lifecycle", None).unwrap();
        for name in names {
            assert_eq!(caller[name].original, original[name].original, "{name}");
        }
    }
    assert_eq!(caller.len(), 11);
    assert!(!super::super::contains_forbidden(&prepared.caller));
}

#[test]
fn every_reached_intuit_identity_and_exact_kernel_guard_is_enrolled_once() {
    let prepared = assemble(TYPES, &maintained_funs()).unwrap();
    assert_eq!(prepared.identities.len(), 64);
    for name in observer::INTUIT_TYPES
        .iter()
        .chain(observer::INTUIT_FUNCTIONS)
    {
        assert_eq!(
            prepared
                .identities
                .iter()
                .filter(|identity| identity.declaration == format!("intuit.{name}"))
                .count(),
            1,
            "{name}"
        );
    }
    for (index, name) in observer::INTUIT_FUNCTIONS.iter().enumerate() {
        assert!(prepared.correspondence.contains(&format!(
            "theorem agreement_{index} : captured_{index} = _root_.intuit.{name} := by rfl\n"
        )));
        assert!(prepared.correspondence.contains(&format!(
            "#print axioms issy_lifecycle.shared_bounds_intuit_capture.agreement_{index}\n"
        )));
    }
    assert_eq!(
        prepared
            .correspondence
            .matches("theorem agreement_")
            .count(),
        50
    );
    assert_eq!(
        prepared.correspondence.matches("#guard_msgs in\n").count(),
        50
    );
    assert_eq!(
        prepared.correspondence.matches("#print axioms ").count(),
        50
    );
    assert_eq!(prepared.correspondence.matches(" := by rfl\n").count(), 50);
    assert!(!super::super::contains_forbidden(&prepared.correspondence));
    let inventory = serde_json::to_value(prepared.inventory).unwrap();
    assert_eq!(inventory["original"]["types"].as_array().unwrap().len(), 31);
}

#[test]
fn existing_bounds_observer_outputs_remain_byte_identical() {
    let old = observer::prepare(
        include_str!("../../../tests/fixtures/bounds-observer/Types.lean"),
        include_str!("../../../tests/fixtures/bounds-observer/Funs.lean"),
        CANONICAL_TYPES,
        include_str!("../../../../proofs/Issy/Issy/Lifecycle/Funs.lean"),
        INTUIT_TYPES,
        INTUIT_FUNS,
    )
    .unwrap();
    assert_eq!(old.bounds.source(), CANONICAL_BOUNDS);
    assert_eq!(
        old.caller,
        include_str!("../../../../proofs/Issy/Issy/Lifecycle/BoundsIntuit.lean")
    );
    assert_eq!(
        old.correspondence,
        include_str!("../../../../proofs/Issy/Issy/Lifecycle/BoundsIntuitShared.lean")
    );
}

#[test]
fn forged_shared_function_identity_and_matching_pattern_are_refused() {
    let funs = edit_block(&maintained_funs(), "intuit.error.bound", |block| {
        replace_once(
            &replace_once(
                block,
                "Name pattern: [intuit::error::bound]",
                "Name pattern: [foreign::bound]",
            ),
            "rust_fun \"intuit::error::bound\"",
            "rust_fun \"foreign::bound\"",
        )
    });
    assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody);
}

#[test]
fn forged_shared_carrier_identity_and_matching_pattern_are_refused() {
    let types = edit_block(TYPES, "intuit.error.Limits", |block| {
        replace_once(
            &replace_once(
                block,
                "Name pattern: [intuit::error::Limits]",
                "Name pattern: [foreign::Limits]",
            ),
            "rust_type \"intuit::error::Limits\"",
            "rust_type \"foreign::Limits\"",
        )
    });
    assert_eq!(
        refusal(&types, &maintained_funs()).reason,
        Reason::SharedBody
    );
}

#[test]
fn missing_or_wrong_kind_intuit_identity_attributes_are_refused() {
    for changed in [
        replace_once(
            &maintained_funs(),
            "@[rust_fun \"intuit::error::bound\"]\n",
            "",
        ),
        edit_block(&maintained_funs(), "intuit.error.bound", |block| {
            replace_once(block, "rust_fun", "rust_type")
        }),
    ] {
        assert_eq!(refusal(TYPES, &changed).reason, Reason::Shape);
    }
}

#[test]
fn changed_intuit_carrier_layout_is_refused() {
    let types = edit_block(TYPES, "intuit.error.Limits", |block| {
        replace_once(block, "  worlds : Std.Usize", "  worlds : Bool")
    });
    assert_eq!(
        refusal(&types, &maintained_funs()).reason,
        Reason::SharedBody
    );
}

#[test]
fn changed_intuit_function_body_is_refused() {
    let funs = edit_block(&maintained_funs(), "intuit.error.bound", |block| {
        replace_once(block, "actual > maximum", "actual < maximum")
    });
    assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody);
}

#[test]
fn canonical_bounds_duplicates_still_require_exact_body_bytes() {
    let funs = edit_block(&maintained_funs(), "bounds.Bounds.lower", |block| {
        replace_once(block, "ok self.pair.left", "ok self.pair.right")
    });
    assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody);
}

#[test]
fn every_missing_or_duplicate_joined_declaration_is_refused() {
    let funs = maintained_funs();
    for (source, is_types) in [(TYPES, true), (funs.as_str(), false)] {
        let parsed = observer::blocks(source, "issy_lifecycle", None).unwrap();
        for (name, block) in parsed {
            for changed in [
                replace_once(source, block.original, ""),
                replace_once(
                    source,
                    block.original,
                    &format!("{}\n\n{}", block.original, block.original),
                ),
            ] {
                let error = if is_types {
                    refusal(&changed, &funs)
                } else {
                    refusal(TYPES, &changed)
                };
                assert_eq!(error.reason, Reason::Inventory, "{name}");
            }
        }
    }
}

#[test]
fn reordered_adapter_intuit_and_policy_declarations_are_refused() {
    let funs = maintained_funs();
    let parsed = observer::blocks(&funs, "issy_lifecycle", None).unwrap();
    for (a, b) in [
        ("shared_bounds_intuit.ACCESS", "shared_bounds_intuit.VALUES"),
        ("intuit.error.bound", "intuit.error.product"),
        (
            "shared_bounds.Reply.into_owner",
            "shared_bounds.TwoReply.into_owner",
        ),
    ] {
        let a = parsed[a].original;
        let b = parsed[b].original;
        let changed = replace_once(&funs, &format!("{a}\n\n{b}"), &format!("{b}\n\n{a}"));
        assert_eq!(refusal(TYPES, &changed).reason, Reason::Inventory);
    }
}

#[test]
fn unowned_declarations_are_refused() {
    let funs = replace_once(
        &maintained_funs(),
        "\nend issy_lifecycle\n",
        "\n/-- additional declaration -/\ndef shared_bounds_intuit.unowned : Result Unit := do\n  ok ()\n\nend issy_lifecycle\n",
    );
    assert_eq!(refusal(TYPES, &funs).reason, Reason::Inventory);
}

#[test]
fn adapter_hidden_commands_holes_and_unowned_terms_are_refused() {
    for addition in [
        "\n  axiom hidden : False\n",
        "\n  theorem hidden : True := by trivial\n",
        "\n  set_option maxRecDepth 4096\n",
        "\n  #print axioms False\n",
        "\n  let ignored := sorry\n",
        "\n  let ignored ← unreviewed.evaluate\n",
    ] {
        let funs = edit_block(
            &maintained_funs(),
            "shared_bounds_intuit.class_world",
            |block| format!("{block}{addition}"),
        );
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape, "{addition}");
    }
}

#[test]
fn raw_envelope_import_options_and_trailing_commands_are_refused() {
    let funs = maintained_funs();
    for types in [
        replace_once(TYPES, "import Aeneas\n", "import Aeneas\nimport Foreign\n"),
        replace_once(
            TYPES,
            "set_option maxRecDepth 2048",
            "set_option maxRecDepth 4096",
        ),
        format!("{TYPES}\n#print axioms False\n"),
    ] {
        assert_eq!(refusal(&types, &funs).reason, Reason::Shape);
    }
    assert_eq!(refusal(TYPES, FUNS).reason, Reason::Shape);
}

#[test]
fn adapter_attributes_and_declaration_kinds_are_exact() {
    for name in ["shared_bounds_intuit.ACCESS", "shared_bounds_intuit.VALUES"] {
        for replacement in ["@[global_simps]\n", "@[irreducible]\n", "@[simp]\n", ""] {
            let funs = edit_block(&maintained_funs(), name, |block| {
                replace_once(block, "@[global_simps, irreducible]\n", replacement)
            });
            assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
        }
    }
    let types = edit_block(TYPES, NEW_TYPES[0], |block| {
        replace_once(block, "@[discriminant isize]\n", "@[discriminant usize]\n")
    });
    assert_eq!(refusal(&types, &maintained_funs()).reason, Reason::Shape);
    let funs = edit_block(
        &maintained_funs(),
        "shared_bounds_intuit.class_world",
        |block| {
            replace_once(
                block,
                "def shared_bounds_intuit.class_world",
                "noncomputable def shared_bounds_intuit.class_world",
            )
        },
    );
    assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
}

fn retained_semantic_change(name: &str, before: &str, after: &str) {
    let funs = maintained_funs();
    let positive = assemble(TYPES, &funs).unwrap();
    let changed = edit_block(&funs, name, |block| replace_once(block, before, after));
    let prepared = assemble(TYPES, &changed).unwrap();
    assert_eq!(prepared.policy.types, positive.policy.types);
    assert_eq!(prepared.policy.funs, positive.policy.funs);
    assert_eq!(prepared.correspondence, positive.correspondence);
    assert_eq!(prepared.identities, positive.identities);
    assert_eq!(prepared.inventory, positive.inventory);
    let raw = observer::blocks(&changed, "issy_lifecycle", None).unwrap();
    let original_envelope = adapter_blocks(&prepared.caller);
    let retained = observer::blocks(&original_envelope, "issy_lifecycle", None).unwrap();
    assert_eq!(raw[name].original, retained[name].original);
    assert_ne!(prepared.caller, positive.caller);
}

#[test]
fn wrong_adapter_world_remains_verbatim_for_kernel_rejection() {
    retained_semantic_change(
        "shared_bounds_intuit.evaluate_class",
        "let i ← shared_bounds_intuit.class_world class1",
        "let i ← ok 0#usize",
    );
}

#[test]
fn wrong_adapter_table_remains_verbatim_for_kernel_rejection() {
    retained_semantic_change(
        "shared_bounds_intuit.VALUES",
        "false, false, false, false, false, false, true, false, true, false, false,",
        "false, false, false, false, false, false, false, false, true, false, false,",
    );
}

#[test]
fn wrong_first_error_stage_remains_verbatim_for_kernel_rejection() {
    retained_semantic_change(
        "shared_bounds_intuit.evaluate_class",
        "shared_bounds_intuit.ObserverError.Frame\n      error",
        "shared_bounds_intuit.ObserverError.Model\n      error",
    );
}

#[test]
fn wrong_actual_refusal_remains_verbatim_for_kernel_rejection() {
    retained_semantic_change(
        "shared_bounds_intuit.evaluate_class",
        "shared_bounds_intuit.ObserverError.Evaluation refusal",
        "shared_bounds_intuit.ObserverError.Evaluation intuit.error.Refusal.Overflow",
    );
}

#[test]
fn owned_policy_semantic_changes_remain_available_to_existing_kernel_controls() {
    let funs = edit_block(
        &maintained_funs(),
        "shared_bounds.Observation.historical_class",
        |block| {
            replace_once(
                block,
                "self.owner.allowance.remaining = 1#u32",
                "self.owner.allowance.remaining = 0#u32",
            )
        },
    );
    let prepared = assemble(TYPES, &funs).unwrap();
    assert_ne!(prepared.policy.funs, POLICY_FUNS);
    assert_eq!(
        prepared.caller,
        assemble(TYPES, &maintained_funs()).unwrap().caller
    );
}

#[test]
fn source_controls_mutate_one_site_preserve_warnings_use_and_nominate_exact_contacts() {
    let mut names = std::collections::BTreeSet::new();
    for mutation in Mutation::ALL {
        assert!(names.insert(mutation.name()));
        assert_eq!(mutation.path(), "lifecycle/shared_bounds_intuit.rs");
        assert_eq!(
            mutation.expected_module(),
            "Minerva.Verification.Issy.SharedBoundsObserverGenerated"
        );
        assert_eq!(
            mutation.expected_declaration(),
            if mutation == Mutation::WrongAdapterTable {
                "canonical_tables_exact"
            } else {
                "reached_calls_exact"
            }
        );
        let changed = mutation.apply(SOURCE).unwrap();
        assert_ne!(changed, SOURCE);
        assert_eq!(
            mutation.apply(&changed).unwrap_err().reason,
            Reason::Mutation
        );
        assert_eq!(mutation.apply("").unwrap_err().reason, Reason::Mutation);
        assert_eq!(
            mutation
                .apply(&format!("{SOURCE}\n{SOURCE}"))
                .unwrap_err()
                .reason,
            Reason::Mutation
        );
    }
    assert!(
        Mutation::WrongAdapterWorld
            .apply(SOURCE)
            .unwrap()
            .contains("{ let _ = class; 0 }")
    );
    assert!(
        Mutation::WrongActualRefusal
            .apply(SOURCE)
            .unwrap()
            .contains("Err(_refusal)")
    );
}

#[test]
fn text_budget_remains_enforced_before_parsing() {
    let oversized = " ".repeat(super::super::MAX_TEXT_BYTES + 1);
    assert_eq!(
        refusal(&oversized, &maintained_funs()).reason,
        Reason::Limit
    );
}
