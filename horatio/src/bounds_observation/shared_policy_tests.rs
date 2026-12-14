//! Reconciliation controls use the retained successful capture, without extraction.

use super::{Reason, Result, shared_policy as policy};

const TYPES: &str = include_str!("../../tests/fixtures/shared-bounds/Types.lean");
const FUNS: &str = include_str!("../../tests/fixtures/shared-bounds/Funs.lean");
const CANONICAL_TYPES: &str = include_str!("../../../proofs/Issy/Issy/Lifecycle/Types.lean");
const CANONICAL_BOUNDS: &str = include_str!("../../../proofs/Issy/Issy/Lifecycle/Bounds.lean");
const SOURCE: &str = include_str!("../../../proofs/Issy/lifecycle/shared_bounds.rs");
const ENUMS: &[&str] = &[
    "shared_bounds.HistoricalClass",
    "shared_bounds.Side",
    "shared_bounds.RefusalReason",
    "shared_bounds.Decision",
];

fn prepare(types: &str, funs: &str) -> Result<policy::Prepared> {
    policy::prepare(types, funs, CANONICAL_TYPES, CANONICAL_BOUNDS)
}

fn refusal(types: &str, funs: &str) -> super::Error {
    prepare(types, funs).expect_err("changed capture must be refused")
}

// Locate a declaration for test edits; this is not an admission parser.
fn block<'a>(source: &'a str, name: &str) -> &'a str {
    let tail = source.rfind("\nend issy_lifecycle\n").unwrap();
    let starts: Vec<_> = source[..tail]
        .match_indices("/--")
        .map(|(offset, _)| offset)
        .collect();
    for (index, start) in starts.iter().copied().enumerate() {
        let end = starts.get(index + 1).copied().unwrap_or(tail);
        let candidate = &source[start..end];
        let code = super::source_comment_body(candidate).unwrap();
        if code.lines().any(|line| {
            let declaration = line
                .strip_prefix("def ")
                .or_else(|| line.strip_prefix("structure "))
                .or_else(|| line.strip_prefix("inductive "))
                .or_else(|| line.split_once("] def ").map(|(_, rest)| rest));
            declaration.is_some_and(|rest| {
                rest.strip_prefix(name).is_some_and(|rest| {
                    rest.is_empty()
                        || rest.starts_with(char::is_whitespace)
                        || rest.starts_with(':')
                })
            })
        }) {
            return candidate;
        }
    }
    panic!("missing fixture block {name}")
}

fn edit(source: &str, before: &str, after: &str) -> String {
    assert_eq!(
        source.matches(before).count(),
        1,
        "unique test site: {before}"
    );
    source.replacen(before, after, 1)
}

#[test]
fn actual_capture_qualifies_exact_census_and_preserves_all_new_blocks() {
    let prepared = prepare(TYPES, FUNS).unwrap();
    assert_eq!(prepared.inventory.original.types.len(), 15);
    assert_eq!(prepared.inventory.original.functions.len(), 37);
    assert_eq!(prepared.inventory.retained.types.len(), 11);
    assert_eq!(prepared.inventory.retained.functions.len(), 31);
    assert_eq!(prepared.inventory.qualifications.len(), 10);
    assert_eq!(prepared.inventory.retained.types, policy::NEW_TYPES);
    assert_eq!(prepared.inventory.retained.functions, policy::NEW_FUNCTIONS);
    assert_eq!(prepared.inventory.qualified_discriminants, ENUMS);
    for (source, retained, names) in [
        (TYPES, prepared.types.as_str(), policy::NEW_TYPES),
        (FUNS, prepared.funs.as_str(), policy::NEW_FUNCTIONS),
    ] {
        for name in names {
            let original = block(source, name);
            let expected = if ENUMS.contains(name) {
                edit(
                    original,
                    "@[discriminant isize]\n",
                    "@[desc_discriminant isize]\n",
                )
            } else {
                original.to_owned()
            };
            assert_eq!(
                block(retained, name),
                expected,
                "only the declared attribute may change: {name}"
            );
        }
    }
    for name in policy::SHARED_TYPES {
        assert!(!prepared.types.contains(block(TYPES, name)));
    }
    for name in policy::SHARED_FUNCTIONS {
        assert!(!prepared.funs.contains(block(FUNS, name)));
    }
    assert_eq!(
        super::imports(&prepared.types).unwrap(),
        ["Aeneas", "Desc.Discriminant", "Issy.Lifecycle.Bounds"]
    );
    assert_eq!(
        super::imports(&prepared.funs).unwrap(),
        ["Aeneas", "Issy.Lifecycle.SharedBounds.Types"]
    );
    let serialized = serde_json::to_value(&prepared.inventory).unwrap();
    assert_eq!(serialized["qualifications"].as_array().unwrap().len(), 10);
    assert_eq!(
        prepared
            .types
            .matches("@[desc_discriminant isize]\n")
            .count(),
        4
    );
    assert!(!prepared.types.contains("@[discriminant isize]"));
    for evidence in &prepared.inventory.qualifications {
        assert!(evidence.body_bytes > 0);
        assert_eq!(evidence.body_sha256.len(), 64);
        assert!(
            evidence
                .body_sha256
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit())
        );
    }
}

#[test]
fn only_source_locator_comments_may_change_on_canonical_duplicates() {
    let original = block(TYPES, "bounds.Bounds");
    let changed = original.replace("lifecycle/bounds.rs", "copied/other/bounds.rs");
    let types = edit(TYPES, original, &changed);
    let prepared = prepare(&types, FUNS).unwrap();
    let positive = prepare(TYPES, FUNS).unwrap();
    assert_eq!(prepared.types, positive.types);
    assert_eq!(prepared.funs, positive.funs);
    assert_eq!(prepared.inventory, positive.inventory);
}

#[test]
fn every_canonical_duplicate_body_change_is_refused() {
    for name in policy::SHARED_TYPES {
        let original = block(TYPES, name);
        let code = super::source_comment_body(original).unwrap();
        let changed = edit(original, code, &code.replacen(" : ", "  : ", 1));
        let types = edit(TYPES, original, &changed);
        assert_eq!(refusal(&types, FUNS).reason, Reason::SharedBody, "{name}");
    }
    for name in policy::SHARED_FUNCTIONS {
        let original = block(FUNS, name);
        let code = super::source_comment_body(original).unwrap();
        let changed = edit(original, code, &code.replacen("Result ", "Result  ", 1));
        let funs = edit(FUNS, original, &changed);
        assert_eq!(refusal(TYPES, &funs).reason, Reason::SharedBody, "{name}");
    }
}

#[test]
fn missing_duplicate_extra_and_reordered_declarations_are_refused() {
    for name in policy::SHARED_TYPES.iter().chain(policy::NEW_TYPES) {
        let original = block(TYPES, name);
        assert!(
            prepare(&edit(TYPES, original, ""), FUNS).is_err(),
            "missing {name}"
        );
        let duplicate = edit(TYPES, original, &format!("{original}\n{original}"));
        assert_eq!(
            refusal(&duplicate, FUNS).reason,
            Reason::Inventory,
            "duplicate {name}"
        );
    }
    for name in policy::SHARED_FUNCTIONS.iter().chain(policy::NEW_FUNCTIONS) {
        let original = block(FUNS, name);
        assert!(
            prepare(TYPES, &edit(FUNS, original, "")).is_err(),
            "missing {name}"
        );
        let duplicate = edit(FUNS, original, &format!("{original}\n{original}"));
        assert_eq!(
            refusal(TYPES, &duplicate).reason,
            Reason::Inventory,
            "duplicate {name}"
        );
    }
    let extra = FUNS.replacen("\nend issy_lifecycle\n", "\n\n/-- extra -/\ndef shared_bounds.extra : Result Unit := do\n  ok ()\n\nend issy_lifecycle\n", 1);
    assert_eq!(refusal(TYPES, &extra).reason, Reason::Inventory);
    let a = block(TYPES, "shared_bounds.Allowance");
    let b = block(TYPES, "shared_bounds.SharedBounds");
    let reordered = edit(TYPES, &format!("{a}{b}"), &format!("{b}{a}"));
    assert_eq!(refusal(&reordered, FUNS).reason, Reason::Inventory);
}

#[test]
fn import_namespace_and_option_envelope_changes_are_refused() {
    for changed in [
        TYPES.replace("import Aeneas\n", "import Aeneas\nimport Unreviewed\n"),
        TYPES.replace("set_option maxRecDepth 2048", "set_option maxRecDepth 4096"),
        TYPES.replace("namespace issy_lifecycle\n", "namespace other\n"),
        format!("{TYPES}\n#print axioms False\n"),
    ] {
        assert_eq!(refusal(&changed, FUNS).reason, Reason::Shape);
    }
    let wrong_import = FUNS.replace(
        "import Issy.Lifecycle.SharedBounds.Types\n",
        "import SharedBoundsPilot.Types\n",
    );
    assert_eq!(refusal(TYPES, &wrong_import).reason, Reason::Shape);
    let canonical_import =
        CANONICAL_TYPES.replace("import Aeneas\n", "import Aeneas\nimport Unreviewed\n");
    assert_eq!(
        policy::prepare(TYPES, FUNS, &canonical_import, CANONICAL_BOUNDS)
            .unwrap_err()
            .reason,
        Reason::Shape
    );
}

#[test]
fn only_exact_declared_attributes_are_admitted() {
    for name in ENUMS {
        for replacement in [
            "@[simp]\n",
            "",
            "@[discriminant usize]\n",
            "@[discriminant isize [1, 2]]\n",
            "@[desc_discriminant isize]\n",
            "@[discriminant isize]\n@[reducible]\n",
        ] {
            let original = block(TYPES, name);
            let changed = edit(original, "@[discriminant isize]\n", replacement);
            assert_eq!(
                refusal(&edit(TYPES, original, &changed), FUNS).reason,
                Reason::Shape,
                "{name}: {replacement}"
            );
        }
    }
    for replacement in ["@[global_simps] ", "@[irreducible] ", ""] {
        let original = block(FUNS, "shared_bounds.LEFT_INDEX");
        let changed = edit(original, "@[global_simps, irreducible] ", replacement);
        assert_eq!(
            refusal(TYPES, &edit(FUNS, original, &changed)).reason,
            Reason::Shape
        );
    }
}

#[test]
fn discriminant_qualification_preserves_locator_text_and_requires_enum_shape() {
    for name in ENUMS {
        let original = block(TYPES, name);
        let code = super::source_comment_body(original).unwrap();
        let locator = &original[..original.len() - code.len()];
        let changed_locator = locator.replacen("/--", "/-- @[discriminant isize]", 1);
        let changed = format!("{changed_locator}{code}");
        let prepared = prepare(&edit(TYPES, original, &changed), FUNS).unwrap();
        assert_eq!(
            block(&prepared.types, name),
            format!(
                "{changed_locator}{}",
                code.replacen("@[discriminant isize]\n", "@[desc_discriminant isize]\n", 1)
            )
        );
        for replacement in ["structure ", "opaque "] {
            let malformed = edit(original, "inductive ", replacement);
            assert_eq!(
                refusal(&edit(TYPES, original, &malformed), FUNS).reason,
                Reason::Shape
            );
        }
    }
}

#[test]
fn hidden_commands_proof_holes_and_opaque_substitutions_are_refused() {
    let original = block(FUNS, "shared_bounds.SharedBounds.observe");
    for addition in [
        "\n  axiom injected : False\n",
        "\n  opaque injected : False\n",
        "\n  abbrev injected := false\n",
        "\n  #print axioms False\n",
        "\n  set_option warningAsError false\n",
        "\n  by sorry\n",
        "\n  by admit\n",
        "\n  by native_decide\n",
        "; theorem injected : False := by sorry\n",
    ] {
        let changed = format!("{original}{addition}");
        assert_eq!(
            refusal(TYPES, &edit(FUNS, original, &changed)).reason,
            Reason::Shape,
            "{addition}"
        );
    }
    let opaque = edit(
        original,
        "def shared_bounds.SharedBounds.observe",
        "opaque shared_bounds.SharedBounds.observe",
    );
    assert_eq!(
        refusal(TYPES, &edit(FUNS, original, &opaque)).reason,
        Reason::Shape
    );
    let unknown = edit(
        original,
        "ok { owner := self }",
        "unreviewed { owner := self }",
    );
    assert_eq!(
        refusal(TYPES, &edit(FUNS, original, &unknown)).reason,
        Reason::Shape
    );
}

#[test]
fn comments_delimiters_and_text_limits_fail_closed() {
    let original = block(FUNS, "shared_bounds.SharedBounds.observe");
    for replacement in [
        "ok { owner := self",
        "ok ([)]",
        "ok { owner := self } /- unclosed",
        "ok { owner := self } /-- hidden doc -/",
    ] {
        let changed = edit(original, "ok { owner := self }", replacement);
        assert_eq!(
            refusal(TYPES, &edit(FUNS, original, &changed)).reason,
            Reason::Shape
        );
    }
    let large = " ".repeat(super::MAX_TEXT_BYTES + 1);
    assert_eq!(refusal(&large, FUNS).reason, Reason::Limit);
    assert_eq!(
        policy::prepare(TYPES, FUNS, &large, CANONICAL_BOUNDS)
            .unwrap_err()
            .reason,
        Reason::Limit
    );
}

#[test]
fn semantic_model_changes_are_retained_for_kernel_rejection() {
    for (name, before, after) in [
        (
            "shared_bounds.SharedBounds.invoke",
            "let i ← a.remaining - 1#u32",
            "let i ← a.remaining - 0#u32",
        ),
        (
            "shared_bounds.SharedBounds.invoke",
            "request := { request with side := s },",
            "request := { request with side := s, payload := 0#u32 },",
        ),
        (
            "shared_bounds.Observation.historical_class",
            "self.owner.allowance.remaining = 0#u32",
            "0#u32 = 0#u32",
        ),
    ] {
        let original = block(FUNS, name);
        let changed = original.replacen(before, after, 1);
        assert_ne!(changed, original);
        let prepared = prepare(TYPES, &edit(FUNS, original, &changed)).unwrap();
        assert_eq!(block(&prepared.funs, name), changed);
        assert_eq!(prepared.types, prepare(TYPES, FUNS).unwrap().types);
        assert_eq!(prepared.inventory, prepare(TYPES, FUNS).unwrap().inventory);
    }
}

#[test]
fn source_controls_change_one_real_contact_and_name_exact_contracts() {
    let mut names = std::collections::BTreeSet::new();
    for mutation in policy::Mutation::ALL {
        assert!(names.insert(mutation.name()));
        assert_eq!(mutation.path(), "lifecycle/shared_bounds.rs");
        let expected_module = match mutation {
            policy::Mutation::SecondUsesRequestedLower => {
                "Minerva.Verification.Issy.SharedBoundsFollowup"
            }
            _ => "Minerva.Verification.Issy.SharedBoundsGenerated",
        };
        assert_eq!(mutation.expected_module(), expected_module);
        let changed = mutation.apply(SOURCE).unwrap();
        assert_ne!(changed, SOURCE);
        assert_eq!(
            mutation.apply(&changed).unwrap_err().reason,
            Reason::Mutation
        );
        assert_eq!(mutation.apply("").unwrap_err().reason, Reason::Mutation);
        assert_eq!(
            mutation
                .apply(&format!("{SOURCE}{SOURCE}"))
                .unwrap_err()
                .reason,
            Reason::Mutation
        );
        match mutation {
            policy::Mutation::SkipDebit => {
                assert_eq!(mutation.expected_declaration(), "invoke_complete");
                assert!(changed.contains("self.allowance.remaining -= 0;"));
            }
            policy::Mutation::WrongRetainedPayload => {
                assert_eq!(mutation.expected_declaration(), "invoke_complete");
                assert!(changed.contains("request: Request { payload: 0, ..request }"));
            }
            policy::Mutation::StaleHistoricalClass => {
                assert_eq!(mutation.expected_declaration(), "historical_class_exact");
                assert!(changed.contains("let credits = 0_u32;"));
            }
            policy::Mutation::SecondUsesRequestedLower => {
                let anchor = "Ok(previous_lower) => Request {\n                side: first.request.side,\n                lower: *previous_lower,";
                let replacement = "Ok(_previous_lower) => Request {\n                side: first.request.side,\n                lower: first.request.lower,";
                assert_eq!(SOURCE.matches(anchor).count(), 1);
                assert_eq!(mutation.expected_declaration(), "followup_complete");
                assert_eq!(changed, SOURCE.replacen(anchor, replacement, 1));
            }
        }
    }
}
