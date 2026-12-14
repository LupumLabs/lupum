//! Pure admission checks using retained, uncompiled text from the actual capture.

use super::*;

const TYPES: &str = include_str!("../../../tests/fixtures/bounds-observer/Types.lean");
const FUNS: &str = include_str!("../../../tests/fixtures/bounds-observer/Funs.lean");
const SHARED_TYPES_TEXT: &str = include_str!("../../../../proofs/Issy/Issy/Lifecycle/Types.lean");
const SHARED_FUNS_TEXT: &str = include_str!("../../../../proofs/Issy/Issy/Lifecycle/Funs.lean");
const BOUNDS: &str = include_str!("../../../../proofs/Issy/Issy/Lifecycle/Bounds.lean");
const INTUIT_TYPES_TEXT: &str = include_str!("../../../../proofs/MinervaExtract/Intuit/Types.lean");
const INTUIT_FUNS_TEXT: &str = include_str!("../../../../proofs/MinervaExtract/Intuit/Funs.lean");

fn assemble(types: &str, funs: &str) -> Result<PreparedCaller> {
    prepare(
        types,
        funs,
        SHARED_TYPES_TEXT,
        SHARED_FUNS_TEXT,
        INTUIT_TYPES_TEXT,
        INTUIT_FUNS_TEXT,
    )
}

fn refusal(types: &str, funs: &str) -> Error {
    match assemble(types, funs) {
        Ok(_) => panic!("changed capture was admitted"),
        Err(error) => error,
    }
}

fn replace_once(source: &str, needle: &str, replacement: &str) -> String {
    assert_eq!(
        source.matches(needle).count(),
        1,
        "one mutation site: {needle}"
    );
    assert_ne!(needle, replacement);
    source.replacen(needle, replacement, 1)
}

fn edit_block(source: &str, name: &str, edit: impl FnOnce(&str) -> String) -> String {
    let parsed = blocks(source, "issy_lifecycle", None).unwrap();
    let original = parsed[name].original;
    let changed = edit(original);
    replace_once(source, original, &changed)
}

#[test]
fn actual_capture_preserves_bounds_and_enrolls_every_callee_obligation() {
    let prepared = assemble(TYPES, FUNS).unwrap();
    assert_eq!(prepared.bounds.source(), BOUNDS);
    assert_eq!(prepared.bounds.inventory().types.new.len(), 5);
    assert_eq!(prepared.bounds.inventory().functions.new.len(), 11);
    assert_eq!(prepared.identities.len(), 64);
    for name in INTUIT_TYPES.iter().chain(INTUIT_FUNCTIONS) {
        assert_eq!(
            prepared
                .identities
                .iter()
                .filter(|identity| identity.declaration == format!("intuit.{name}"))
                .count(),
            1,
            "one identity for {name}"
        );
    }

    let caller = blocks(&prepared.caller, "issy_lifecycle", None).unwrap();
    let mut expected: Vec<_> = NEW_TYPES.iter().chain(NEW_FUNCTIONS).copied().collect();
    expected.sort();
    assert_eq!(caller.keys().copied().collect::<Vec<_>>(), expected);
    assert_eq!(NEW_TYPES.len(), 2);
    assert_eq!(NEW_FUNCTIONS.len(), 6);

    assert_eq!(INTUIT_FUNCTIONS.len(), 50);
    assert_eq!(
        prepared
            .correspondence
            .matches("theorem agreement_")
            .count(),
        50
    );
    assert_eq!(prepared.correspondence.matches(" := by rfl\n").count(), 50);
    assert_eq!(
        prepared.correspondence.matches("#guard_msgs in\n").count(),
        50
    );
    assert_eq!(
        prepared.correspondence.matches("#print axioms ").count(),
        50
    );
    for (index, name) in INTUIT_FUNCTIONS.iter().enumerate() {
        assert!(prepared.correspondence.contains(&format!(
            "theorem agreement_{index} : captured_{index} = _root_.intuit.{name} := by rfl\n"
        )));
        assert!(prepared.correspondence.contains(&format!(
            "#print axioms issy_lifecycle.bounds_intuit_capture.agreement_{index}\n"
        )));
    }
    assert!(!contains_forbidden(&prepared.caller));
    assert!(!contains_forbidden(&prepared.correspondence));
}

#[test]
fn actual_stale_bit_capture_prepares_without_erasing_its_negation() {
    // Exact helper definition from integration-2/stale_observer_bit capture.
    const NEGATED_HELPER: &str = r"def bounds_intuit.evaluate_observed
  (view : bounds.Bounds) (index : Std.U32) (access : Array Bool 4#usize)
  (values : Array Bool 2#usize) (nodes : Slice intuit.formula.Node)
  (scratch : Slice Bool) (construction_limits : intuit.error.Limits)
  (evaluation_limits : intuit.error.Limits) :
  Result (bounds_intuit.BoundsAnswer × ((Array Bool 4#usize) × (Array Bool
    2#usize)) × (Slice Bool))
  := do
  let b ← bounds.Bounds.contains_index view index
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ true, true, false, true ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ false, true ]))
  let (outcome, scratch1) ←
    bounds_intuit.evaluate_bit (¬ b) s s1 nodes scratch construction_limits
      evaluation_limits
  ok ({ view, index, outcome },
    (Array.make 4#usize [ true, true, false, true ],
    Array.make 2#usize [ false, true ]), scratch1)";
    let name = "bounds_intuit.evaluate_observed";
    let captured = blocks(FUNS, "issy_lifecycle", None).unwrap();
    let funs = edit_block(FUNS, name, |block| {
        replace_once(block, captured[name].definition, NEGATED_HELPER)
    });
    let positive = assemble(TYPES, FUNS).unwrap();
    let changed = assemble(TYPES, &funs).unwrap();
    assert_eq!(changed.bounds.source(), BOUNDS);
    assert_eq!(changed.bounds.source(), positive.bounds.source());
    assert_eq!(changed.correspondence, positive.correspondence);
    assert_eq!(changed.identities, positive.identities);
    assert_eq!(changed.identities.len(), 64);
    assert_ne!(changed.caller, positive.caller);

    let positive_caller = blocks(&positive.caller, "issy_lifecycle", None).unwrap();
    let changed_caller = blocks(&changed.caller, "issy_lifecycle", None).unwrap();
    assert_eq!(changed_caller[name].definition, NEGATED_HELPER);
    for other in NEW_TYPES
        .iter()
        .chain(NEW_FUNCTIONS)
        .copied()
        .filter(|other| *other != name)
    {
        assert_eq!(
            changed_caller[other].original,
            positive_caller[other].original
        );
    }
    assert_eq!(
        super::super::generated_declaration("def admitted : Bool := ¬ false")
            .unwrap_err()
            .reason,
        Reason::Shape,
    );
}

#[test]
fn actual_refusal_stage_capture_prepares_with_conversion_payload_and_scratch() {
    // Exact helper definition from integration-3/wrong_observer_refusal_stage capture.
    const RELABELLED_HELPER: &str = r"def bounds_intuit.evaluate_bit
  (bit : Bool) (access : Slice Bool) (values : Slice Bool)
  (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
  (construction_limits : intuit.error.Limits)
  (evaluation_limits : intuit.error.Limits) :
  Result ((core.result.Result intuit.evaluate.Judgement
    bounds_intuit.ObserverError) × (Slice Bool))
  := do
  let r ← intuit.frame.Frame.new 2#usize access construction_limits
  match r with
  | core.result.Result.Ok f =>
    let r1 ← intuit.model.Model.new f 1#usize values construction_limits
    match r1 with
    | core.result.Result.Ok m =>
      let r2 ← intuit.formula.Formula.new 1#usize nodes construction_limits
      match r2 with
      | core.result.Result.Ok f1 =>
        let world ← if bit
                    then ok 1#usize
                    else ok 0#usize
        let r3 ← intuit.query.Model.query m f1 world
        match r3 with
        | core.result.Result.Ok q =>
          let (r4, scratch1) ←
            intuit.evaluate.Query.evaluate q scratch evaluation_limits
          match r4 with
          | core.result.Result.Ok j => ok (core.result.Result.Ok j, scratch1)
          | core.result.Result.Err refusal =>
            let e ←
              core.convert.IntoFrom.into
                intuit.error.Error.Insts.CoreConvertFromRefusal refusal
            ok (core.result.Result.Err (bounds_intuit.ObserverError.Frame e),
              scratch1)
        | core.result.Result.Err error =>
          ok (core.result.Result.Err (bounds_intuit.ObserverError.Query error),
            scratch)
      | core.result.Result.Err error =>
        ok (core.result.Result.Err (bounds_intuit.ObserverError.Formula error),
          scratch)
    | core.result.Result.Err error =>
      ok (core.result.Result.Err (bounds_intuit.ObserverError.Model error),
        scratch)
  | core.result.Result.Err error =>
    ok (core.result.Result.Err (bounds_intuit.ObserverError.Frame error),
      scratch)";
    let name = "bounds_intuit.evaluate_bit";
    let captured = blocks(FUNS, "issy_lifecycle", None).unwrap();
    let funs = edit_block(FUNS, name, |block| {
        replace_once(block, captured[name].definition, RELABELLED_HELPER)
    });
    let positive = assemble(TYPES, FUNS).unwrap();
    let changed = assemble(TYPES, &funs).unwrap();
    assert_eq!(changed.bounds.source(), BOUNDS);
    assert_eq!(changed.bounds.source(), positive.bounds.source());
    assert_eq!(changed.correspondence, positive.correspondence);
    assert_eq!(changed.identities, positive.identities);
    assert_eq!(changed.identities.len(), 64);
    assert_ne!(changed.caller, positive.caller);

    let positive_caller = blocks(&positive.caller, "issy_lifecycle", None).unwrap();
    let changed_caller = blocks(&changed.caller, "issy_lifecycle", None).unwrap();
    assert_eq!(changed_caller[name].definition, RELABELLED_HELPER);
    for other in NEW_TYPES
        .iter()
        .chain(NEW_FUNCTIONS)
        .copied()
        .filter(|other| *other != name)
    {
        assert_eq!(
            changed_caller[other].original,
            positive_caller[other].original
        );
    }
    assert_eq!(
        super::super::generated_declaration("def admitted : Unit := do\n  let e ← ok ()\n  ok e")
            .unwrap_err()
            .reason,
        Reason::Shape,
    );
}

#[test]
fn tandem_identity_payload_and_name_pattern_forgery_is_refused() {
    let funs = edit_block(FUNS, "intuit.error.bound", |block| {
        let changed = replace_once(
            block,
            "Name pattern: [intuit::error::bound]",
            "Name pattern: [foreign::bound]",
        );
        replace_once(
            &changed,
            "rust_fun \"intuit::error::bound\"",
            "rust_fun \"foreign::bound\"",
        )
    });
    assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody);

    let types = edit_block(TYPES, "intuit.error.Limits", |block| {
        let changed = replace_once(
            block,
            "Name pattern: [intuit::error::Limits]",
            "Name pattern: [foreign::Limits]",
        );
        replace_once(
            &changed,
            "rust_type \"intuit::error::Limits\"",
            "rust_type \"foreign::Limits\"",
        )
    });
    assert_eq!(refusal(&types, FUNS).reason, Reason::SharedBody);
}

#[test]
fn identity_attribute_kind_must_match_the_actual_declaration_role() {
    for (name, original, replacement) in [
        ("intuit.error.bound", "rust_fun", "rust_type"),
        (
            "intuit.error.Error.Insts.CoreConvertFromRefusal",
            "rust_trait_impl",
            "rust_fun",
        ),
    ] {
        let funs = edit_block(FUNS, name, |block| {
            replace_once(block, original, replacement)
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
    }
    let types = edit_block(TYPES, "intuit.error.Limits", |block| {
        replace_once(block, "rust_type", "rust_fun")
    });
    assert_eq!(refusal(&types, FUNS).reason, Reason::Shape);
}

#[test]
fn all_four_from_mappings_admit_only_the_canonical_conversion_identity() {
    let prepared = assemble(TYPES, FUNS).unwrap();
    for (name, kind, payload, argument) in [
        (
            "error.Error.Insts.CoreConvertFromRefusal.from",
            "rust_fun",
            "intuit::error::{core::convert::From<intuit::error::Error, intuit::error::Refusal>}::from",
            "Refusal",
        ),
        (
            "error.Error.Insts.CoreConvertFromRefusal",
            "rust_trait_impl",
            "core::convert::From<intuit::error::Error, intuit::error::Refusal>",
            "Refusal",
        ),
        (
            "error.Error.Insts.CoreConvertFromRejection.from",
            "rust_fun",
            "intuit::error::{core::convert::From<intuit::error::Error, intuit::error::Rejection>}::from",
            "Rejection",
        ),
        (
            "error.Error.Insts.CoreConvertFromRejection",
            "rust_trait_impl",
            "core::convert::From<intuit::error::Error, intuit::error::Rejection>",
            "Rejection",
        ),
    ] {
        let qualified = format!("intuit.{name}");
        let identity = prepared
            .identities
            .iter()
            .find(|identity| identity.declaration == qualified)
            .unwrap();
        assert_eq!(identity.attribute, kind);
        assert_eq!(identity.rust_name, payload);
        let reversed = payload.replace(
            &format!("intuit::error::Error, intuit::error::{argument}"),
            &format!("intuit::error::{argument}, intuit::error::Error"),
        );
        let funs = edit_block(FUNS, &qualified, |block| {
            let changed = replace_once(
                block,
                &format!("Name pattern: [{payload}]"),
                &format!("Name pattern: [{reversed}]"),
            );
            replace_once(
                &changed,
                &format!("\"{payload}\""),
                &format!("\"{reversed}\""),
            )
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody, "{name}");
    }
}

#[test]
fn indented_commands_cannot_hide_in_local_or_shared_declarations() {
    for name in [
        "bounds_intuit.BoundsAnswer.impl.index",
        "intuit.error.bound",
    ] {
        for addition in [
            " def injected := Unit",
            "  namespace injected",
            "  end issy_lifecycle",
            "  import Unreviewed.Module",
            "  set_option maxHeartbeats 1",
            "  attribute [simp] injected",
            "  #check Unit",
        ] {
            let funs = edit_block(FUNS, name, |block| format!("{block}\n{addition}"));
            assert_eq!(
                refusal(TYPES, &funs).reason,
                Reason::Shape,
                "{name}: {addition}"
            );
        }
    }
}

#[test]
fn local_caller_vocabulary_refuses_inline_and_indented_commands_or_modifiers() {
    for (source, names, functions) in [(TYPES, NEW_TYPES, false), (FUNS, NEW_FUNCTIONS, true)] {
        for name in names {
            for command in [
                "unsafe def bounds_intuit.injected : Unit := ()",
                "assert_not_exists bounds_intuit.Unreviewed",
                "assert_not_imported Unreviewed.Module",
                "unknown_command self",
                "unknown_modifier def bounds_intuit.injected : Unit := ()",
                "uscalar def bounds_intuit.injected : Unit := ()",
            ] {
                for separator in [" ", "\n  "] {
                    let changed = edit_block(source, name, |block| {
                        format!("{}{separator}{command}", block.trim_end())
                    });
                    // The enclosing inventory scanner alone admits these forms.
                    assert!(blocks(&changed, "issy_lifecycle", None).is_ok());
                    let error = if functions {
                        refusal(TYPES, &changed)
                    } else {
                        refusal(&changed, FUNS)
                    };
                    assert_eq!(error.reason, Reason::Shape, "{name}: {command}");
                    assert!(
                        error.detail.starts_with(&format!("caller {name}: "))
                            && error.detail.contains("unsupported generated"),
                        "{name}: {separator:?}{command}: {error:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn shared_body_reconciliation_refuses_inline_and_indented_commands_or_modifiers() {
    for (source, name, functions) in [
        (TYPES, "intuit.error.Limits", false),
        (FUNS, "intuit.error.bound", true),
    ] {
        for command in [
            "unsafe def intuit.injected : Unit := ()",
            "assert_not_exists intuit.Unreviewed",
            "assert_not_imported Unreviewed.Module",
            "unknown_command self",
            "unknown_modifier def intuit.injected : Unit := ()",
            "uscalar def intuit.injected : Unit := ()",
        ] {
            for separator in [" ", "\n  "] {
                let changed = edit_block(source, name, |block| {
                    format!("{}{separator}{command}", block.trim_end())
                });
                assert!(blocks(&changed, "issy_lifecycle", None).is_ok());
                let error = if functions {
                    refusal(TYPES, &changed)
                } else {
                    refusal(&changed, FUNS)
                };
                assert_eq!(error.reason, Reason::SharedBody, "{name}: {command}");
                assert_eq!(
                    error.detail,
                    format!(
                        "changed shared Intuit body: {}",
                        name.strip_prefix("intuit.").unwrap()
                    ),
                    "{name}: {separator:?}{command}"
                );
            }
        }
    }
}

#[test]
fn source_comment_closure_cannot_hide_a_command_before_the_declaration() {
    for name in [
        "bounds_intuit.BoundsAnswer.impl.index",
        "intuit.error.bound",
    ] {
        let funs = edit_block(FUNS, name, |block| {
            replace_once(block, " -/\n", " -/ def injected := Unit /-\n-/\n")
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
    }
}

#[test]
fn body_comment_close_cannot_hide_an_indented_declaration() {
    for name in [
        "bounds_intuit.BoundsAnswer.impl.index",
        "intuit.error.bound",
    ] {
        let funs = edit_block(FUNS, name, |block| {
            format!("{block}\n  /- benign comment -/ def injected := Unit")
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
    }
}

#[test]
fn semantic_shared_function_body_drift_is_refused() {
    for (name, original, replacement) in [
        (
            "intuit.error.bound",
            "if actual > maximum",
            "if actual >= maximum",
        ),
        (
            "intuit.error.Budget.spend",
            "if self.remaining = 0#usize",
            "if self.remaining = 1#usize",
        ),
    ] {
        let funs = edit_block(FUNS, name, |block| {
            replace_once(block, original, replacement)
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody);
    }
}

#[test]
fn token_equal_field_indentation_or_merge_does_not_establish_carrier_agreement() {
    for replacement in [
        "    worlds : Std.Usize\n  atoms : Std.Usize",
        "  worlds : Std.Usize\n    atoms : Std.Usize",
        "  worlds : Std.Usize atoms : Std.Usize",
    ] {
        let types = edit_block(TYPES, "intuit.error.Limits", |block| {
            replace_once(
                block,
                "  worlds : Std.Usize\n  atoms : Std.Usize",
                replacement,
            )
        });
        let original = blocks(TYPES, "issy_lifecycle", None).unwrap();
        let changed = blocks(&types, "issy_lifecycle", None).unwrap();
        assert_eq!(
            comparison_tokens(original["intuit.error.Limits"].definition, true).unwrap(),
            comparison_tokens(changed["intuit.error.Limits"].definition, true).unwrap(),
        );
        assert_eq!(refusal(&types, FUNS).reason, Reason::Shape);
    }
}

#[test]
fn actual_constructor_continuations_may_be_wrapped_or_joined_without_drift() {
    let joined = edit_block(TYPES, "intuit.error.Rejection", |block| {
        replace_once(
            block,
            "| RowEnd :\n  Std.Usize →\n  Std.Usize →\n  Std.Usize →\n  Std.Usize →\n  intuit.error.Rejection",
            "| RowEnd : Std.Usize → Std.Usize → Std.Usize → Std.Usize → intuit.error.Rejection",
        )
    });
    let wrapped = edit_block(TYPES, "intuit.error.Refusal", |block| {
        replace_once(
            block,
            "| Storage : Std.Usize → Std.Usize → intuit.error.Refusal",
            "| Storage :\n  Std.Usize →\n  Std.Usize →\n  intuit.error.Refusal",
        )
    });
    let original = assemble(TYPES, FUNS).unwrap();
    for types in [joined, wrapped] {
        let prepared = assemble(&types, FUNS).unwrap();
        assert_eq!(prepared.bounds.source(), BOUNDS);
        assert_eq!(prepared.identities, original.identities);
        assert_eq!(prepared.caller, original.caller);
        assert_eq!(prepared.correspondence, original.correspondence);
    }
}

#[test]
fn constructor_continuation_cannot_reindent_or_merge_another_member() {
    for (name, original, replacement) in [
        (
            "intuit.error.Rejection",
            "| RowEnd :\n  Std.Usize →",
            "| RowEnd :\n Std.Usize →",
        ),
        (
            "intuit.error.Refusal",
            "| Overflow : intuit.error.Refusal\n| Storage :",
            "| Overflow : intuit.error.Refusal\n  | Storage :",
        ),
        (
            "intuit.error.Refusal",
            "| Overflow : intuit.error.Refusal\n| Storage :",
            "| Overflow : intuit.error.Refusal | Storage :",
        ),
    ] {
        let types = edit_block(TYPES, name, |block| {
            replace_once(block, original, replacement)
        });
        assert_eq!(refusal(&types, FUNS).reason, Reason::Shape);
    }
}

#[test]
fn missing_extra_or_duplicate_declarations_refuse_the_closed_inventory() {
    for name in [
        "bounds_intuit.BoundsAnswer.impl.index",
        "intuit.error.bound",
    ] {
        let parsed = blocks(FUNS, "issy_lifecycle", None).unwrap();
        let funs = FUNS.replacen(parsed[name].original, "", 1);
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Inventory);
    }
    let types = replace_once(
        TYPES,
        "\nend issy_lifecycle\n",
        "\n\n/-- [foreign::Extra] -/\nstructure foreign.Extra where\n  value : Std.Usize\n\nend issy_lifecycle\n",
    );
    assert_eq!(refusal(&types, FUNS).reason, Reason::Inventory);
    let types = edit_block(TYPES, "intuit.error.Limits", |block| {
        format!("{block}\n\n{block}")
    });
    assert_eq!(refusal(&types, FUNS).reason, Reason::Inventory);
}

#[test]
fn malformed_missing_or_duplicate_identity_attributes_are_refused() {
    for (original, replacement) in [
        ("    Name pattern: [intuit::error::bound]\n", ""),
        ("@[rust_fun \"intuit::error::bound\"]\n", ""),
        (
            "@[rust_fun \"intuit::error::bound\"]",
            "@[rust_fun \"intuit::error::bound\", rust_fun \"intuit::error::bound\"]",
        ),
        (
            "@[rust_fun \"intuit::error::bound\"]",
            "@[rust_fun \"intuit::error::bound\\\"]",
        ),
        (
            "@[rust_fun \"intuit::error::bound\"]",
            "@[simp, rust_fun \"intuit::error::bound\"]",
        ),
    ] {
        let funs = edit_block(FUNS, "intuit.error.bound", |block| {
            replace_once(block, original, replacement)
        });
        assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape, "{replacement}");
    }
}

#[test]
fn conflicting_duplicate_name_patterns_are_not_identity_evidence() {
    let funs = edit_block(FUNS, "intuit.error.bound", |block| {
        replace_once(
            block,
            "    Name pattern: [intuit::error::bound]\n",
            "    Name pattern: [intuit::error::bound]\n    Name pattern: [foreign::bound]\n",
        )
    });
    assert_eq!(refusal(TYPES, &funs).reason, Reason::Shape);
}
