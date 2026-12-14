//! Fixture coverage for the exact-shape erasure: one acceptance, and one
//! refusal per fenced deviation. The fixtures are synthetic documents in
//! Charon's serialization shape; end-to-end pipeline correspondence is
//! verified by MerCI capture runs.

use horatio::{LlbcDocument, Refusal, Rewrites, rewrite};
use serde_json::{Value, json};

/// The reviewed marker argument: a defining `fn(G) -> G` arrow node.
fn arrow_argument() -> Value {
    json!({
        "HashConsedValue": [85, {
            "FnPtr": {
                "regions": [],
                "skip_binder": {
                    "is_unsafe": false,
                    "abi": "Rust",
                    "is_variadic": false,
                    "inputs": [{ "HashConsedValue": [84, { "TypeVar": { "Free": 1 } }] }],
                    "output": { "Deduplicated": 84 }
                }
            }
        }]
    })
}

/// A declaration name in Charon's ident spelling.
fn name(path: &[&str]) -> Value {
    Value::Array(
        path.iter()
            .map(|ident| json!({ "Ident": [ident, 0] }))
            .collect(),
    )
}

/// The name the pinned Charon gives a method of an inherent impl block in
/// `module`: the module path, one `Impl` element whose `Ty` carries the impl
/// block's generics and the implemented type under `skip_binder` with kind
/// `InherentImplBlock`, then the method ident. The shape is the one observed
/// in the extracted `Released::new`; the impl type lives inside the `Impl`
/// element, and no separate type ident precedes it.
fn method_name(module: &[&str], method: &str) -> Value {
    let mut path = name(module);
    let elements = path.as_array_mut().unwrap();
    elements.push(impl_element());
    elements.push(json!({ "Ident": [method, 0] }));
    path
}

/// The `Impl` name element in the shape the pinned Charon emits.
fn impl_element() -> Value {
    json!({ "Impl": { "Ty": {
        "params": { "regions": [], "types": [{ "index": 0, "name": "T", "variance": "Unknown" }],
                    "const_generics": [], "trait_clauses": [], "regions_outlive": [],
                    "types_outlive": [], "trait_type_constraints": [] },
        "skip_binder": { "HashConsedValue": [90, { "Adt": {
            "id": { "Adt": 3 },
            "generics": { "regions": [], "types": [{ "Deduplicated": 84 }],
                          "const_generics": [], "trait_refs": [] } } }] },
        "kind": "InherentImplBlock" } } })
}

/// A whole synthetic document around the given marker argument, with a
/// downstream reference to the arrow node the way `Released::new` holds
/// one.
fn document(argument: Value) -> Value {
    json!({
        "translated": {
            "type_decls": [
                {
                    "def_id": 8,
                    "item_meta": { "name": name(&["core", "marker", "PhantomData"]) },
                    "kind": { "Struct": [] }
                },
                {
                    "def_id": 5,
                    "item_meta": { "name": name(&["minerva", "metis", "event", "Event"]) },
                    "kind": { "Struct": [] }
                },
                {
                    "def_id": 3,
                    "item_meta": {
                        "name": name(&["minerva", "metis", "ideal", "released", "Released"]),
                        "is_local": true,
                        "opacity": "Transparent",
                        "lang_item": null
                    },
                    "generics": {
                        "types": [
                            { "index": 0, "name": "T", "variance": "Covariant" },
                            { "index": 1, "name": "G", "variance": "Invariant" },
                            { "index": 2, "name": "Clause0_Dep", "variance": "Invariant" },
                            { "index": 3, "name": "Clause0_Progress", "variance": "Invariant" }
                        ]
                    },
                    "kind": {
                        "Struct": [
                            {
                                "name": "event",
                                "attr_info": { "public": false },
                                "ty": {
                                    "HashConsedValue": [82, {
                                        "Adt": {
                                            "id": { "Adt": 5 },
                                            "generics": {
                                                "regions": [],
                                                "types": [
                                                    { "HashConsedValue": [80, { "TypeVar": { "Free": 0 } }] },
                                                    { "HashConsedValue": [81, { "TypeVar": { "Free": 2 } }] }
                                                ],
                                                "const_generics": [],
                                                "trait_refs": []
                                            }
                                        }
                                    }]
                                }
                            },
                            {
                                "name": "_gate",
                                "attr_info": { "public": false },
                                "ty": {
                                    "HashConsedValue": [86, {
                                        "Adt": {
                                            "id": { "Adt": 8 },
                                            "generics": {
                                                "regions": [],
                                                "types": [argument],
                                                "const_generics": [],
                                                "trait_refs": []
                                            }
                                        }
                                    }]
                                }
                            }
                        ]
                    }
                }
            ],
            "fun_decls": [
                { "item_meta": { "name": method_name(&["minerva", "metis", "ideal", "released"], "new") },
                  "body": { "mint": {
                    "id": { "Adt": 8 },
                    "generics": {
                        "regions": [],
                        "types": [{ "Deduplicated": 85 }],
                        "const_generics": [],
                        "trait_refs": []
                    }
                } } },
                { "body": { "binder_use": { "Deduplicated": 84 } } }
            ]
        }
    })
}

fn rewrite_document(document: Value) -> Result<Rewrites, Refusal> {
    let input = serde_json::to_string(&document).unwrap();
    rewrite(LlbcDocument::try_from(input.as_str()).unwrap())
}

#[test]
fn the_reviewed_shape_is_erased_and_nothing_else_moves() {
    let rewrites = rewrite_document(document(arrow_argument())).unwrap();
    let report = rewrites.report();
    assert_eq!(report.arrow_id().get(), 85);
    assert_eq!(report.brand_id().get(), 84);
    assert_eq!(report.redirected_references().get(), 1);

    let erased: Value = serde_json::from_str(rewrites.production().as_str()).unwrap();
    let mut expected = document(json!({
        "HashConsedValue": [84, { "TypeVar": { "Free": 1 } }]
    }));
    *expected
        .pointer_mut("/translated/fun_decls/0/body/mint/generics/types/0")
        .unwrap() = json!({ "Deduplicated": 84 });
    assert_eq!(erased, expected);

    let probe: Value = serde_json::from_str(rewrites.probe().as_str()).unwrap();
    let expected_probe = document(json!({
        "HashConsedValue": [85, {
            "Adt": {
                "id": { "Adt": 8 },
                "generics": {
                    "regions": [],
                    "types": [{
                        "HashConsedValue": [84, { "TypeVar": { "Free": 1 } }]
                    }],
                    "const_generics": [],
                    "trait_refs": []
                }
            }
        }]
    }));
    assert_eq!(probe, expected_probe);
}

#[test]
fn a_reformatted_document_is_refused_before_any_edit() {
    let pretty = serde_json::to_string_pretty(&document(arrow_argument())).unwrap();
    assert_eq!(
        rewrite(LlbcDocument::try_from(pretty.as_str()).unwrap()),
        Err(Refusal::RoundTrip)
    );
}

#[test]
fn a_document_without_the_wrapper_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/type_decls/2/item_meta/name")
        .map(|slot| *slot = name(&["minerva", "metis", "ideal", "released", "Renamed"]))
        .unwrap();
    assert_eq!(rewrite_document(fixture), Err(Refusal::WrapperCount(0)));
}

#[test]
fn a_duplicate_wrapper_is_refused() {
    let mut fixture = document(arrow_argument());
    let duplicate = fixture.pointer("/translated/type_decls/2").unwrap().clone();
    fixture
        .pointer_mut("/translated/type_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(duplicate);
    assert_eq!(rewrite_document(fixture), Err(Refusal::WrapperCount(2)));
}

#[test]
fn an_owning_phantom_spelling_is_refused() {
    let owning = json!({ "HashConsedValue": [85, { "TypeVar": { "Free": 1 } }] });
    assert_eq!(
        rewrite_document(document(owning)),
        Err(Refusal::ArrowShape("argument is not a defining arrow node"))
    );
}

#[test]
fn an_argument_only_arrow_is_refused() {
    let mut argument = arrow_argument();
    *argument
        .pointer_mut("/HashConsedValue/1/FnPtr/skip_binder/output")
        .unwrap() = json!({ "Deduplicated": 99 });
    assert_eq!(
        rewrite_document(document(argument)),
        Err(Refusal::ArrowShape(
            "output is not the same binder occurrence"
        ))
    );
}

#[test]
fn a_nullary_arrow_is_refused() {
    let mut argument = arrow_argument();
    argument
        .pointer_mut("/HashConsedValue/1/FnPtr/skip_binder/inputs")
        .and_then(Value::as_array_mut)
        .unwrap()
        .clear();
    assert_eq!(
        rewrite_document(document(argument)),
        Err(Refusal::ArrowShape("arrow does not have exactly one input"))
    );
}

#[test]
fn an_unsafe_arrow_is_refused() {
    let mut argument = arrow_argument();
    *argument
        .pointer_mut("/HashConsedValue/1/FnPtr/skip_binder/is_unsafe")
        .unwrap() = Value::Bool(true);
    assert_eq!(
        rewrite_document(document(argument)),
        Err(Refusal::ArrowShape("arrow is unsafe"))
    );
}

#[test]
fn an_arrow_over_another_binder_is_refused() {
    let mut argument = arrow_argument();
    *argument
        .pointer_mut("/HashConsedValue/1/FnPtr/skip_binder/inputs/0/HashConsedValue/1/TypeVar/Free")
        .unwrap() = json!(0);
    assert_eq!(
        rewrite_document(document(argument)),
        Err(Refusal::ArrowShape("input is not the brand binder"))
    );
}

#[test]
fn an_added_field_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/type_decls/2/kind/Struct")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "name": "later",
            "attr_info": { "public": false },
            "ty": { "Deduplicated": 82 }
        }));
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::FieldList("not exactly two fields"))
    );
}

#[test]
fn a_public_marker_field_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/type_decls/2/kind/Struct/1/attr_info/public")
        .unwrap() = Value::Bool(true);
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::FieldList("a field is public"))
    );
}

#[test]
fn a_lost_invariance_record_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/type_decls/2/generics/types/1/variance")
        .unwrap() = json!("Covariant");
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::BrandShape("recorded variance is not invariant"))
    );
}

#[test]
fn a_marker_that_is_not_the_phantom_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/type_decls/0/item_meta/name")
        .map(|slot| *slot = name(&["core", "marker", "PhantomPinned"]))
        .unwrap();
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::MarkerShape(
            "field type is not core::marker::PhantomData"
        ))
    );
}

#[test]
fn a_stray_arrow_elsewhere_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "body": { "FnPtr": {} } }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::StrayArrow(2)));
}

#[test]
fn an_arrow_reference_outside_the_marker_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "body": { "alias": { "Deduplicated": 85 } } }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn an_altered_event_field_type_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/type_decls/2/kind/Struct/0/ty/HashConsedValue/1/Adt/id/Adt")
        .unwrap() = json!(8);
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::EventShape("field type is not the event structure"))
    );
}

#[test]
fn an_extra_generic_parameter_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/type_decls/2/generics/types")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "index": 4, "name": "Later", "variance": "Invariant" }));
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::Roster("parameter count deviates"))
    );
}

#[test]
fn a_sibling_alias_beside_the_sanctioned_argument_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls/0/body/mint")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert("alias".into(), json!({ "Deduplicated": 85 }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn altered_event_arguments_are_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut(
            "/translated/type_decls/2/kind/Struct/0/ty/HashConsedValue/1/Adt/generics/types/1/HashConsedValue/1/TypeVar/Free",
        )
        .unwrap() = json!(1);
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::EventShape("event arguments deviate"))
    );
}

#[test]
fn extra_data_inside_the_sanctioned_argument_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls/0/body/mint/generics/types/0")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert("extra".into(), json!(1));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_reference_outside_the_wrapper_module_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "item_meta": { "name": name(&["minerva", "other", "module", "mint"]) },
            "body": {
                "id": { "Adt": 8 },
                "generics": {
                    "regions": [],
                    "types": [{ "Deduplicated": 85 }],
                    "const_generics": [],
                    "trait_refs": []
                }
            }
        }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_reference_in_a_nested_wrapper_module_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name/4")
        .unwrap() = json!({ "Ident": ["nested", 0] });
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_reference_in_a_free_function_of_the_wrapper_module_is_admitted() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name")
        .unwrap() = name(&["minerva", "metis", "ideal", "released", "new"]);
    assert!(rewrite_document(fixture).is_ok());
}

#[test]
fn an_impl_element_with_extra_keys_is_refused() {
    let mut fixture = document(arrow_argument());
    let mut element = impl_element();
    element
        .as_object_mut()
        .unwrap()
        .insert("Ident".into(), json!(["new", 0]));
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name/4")
        .unwrap() = element;
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_method_whose_terminal_element_is_not_an_ident_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name/5")
        .unwrap() = impl_element();
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_type_ident_before_the_impl_element_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name")
        .and_then(Value::as_array_mut)
        .unwrap()
        .insert(4, json!({ "Ident": ["Released", 0] }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_free_function_whose_terminal_element_is_not_an_ident_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name")
        .unwrap() = name(&["minerva", "metis", "ideal", "released", "new"]);
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name/4")
        .unwrap() = impl_element();
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_reference_two_levels_below_the_wrapper_module_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name")
        .and_then(Value::as_array_mut)
        .unwrap()
        .insert(4, json!({ "Ident": ["nested", 0] }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_top_level_alias_outside_translated_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .as_object_mut()
        .unwrap()
        .insert("rogue".into(), json!({ "Deduplicated": 85 }));
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn a_disambiguated_module_prefix_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/item_meta/name/3/Ident/1")
        .unwrap() = json!(1);
    assert_eq!(rewrite_document(fixture), Err(Refusal::AliasedArrow));
}

#[test]
fn an_unreferenced_arrow_is_refused() {
    let mut fixture = document(arrow_argument());
    *fixture
        .pointer_mut("/translated/fun_decls/0/body/mint/generics/types/0/Deduplicated")
        .unwrap() = json!(84);
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::HashCons("arrow node has no sanctioned references"))
    );
}

#[test]
fn a_duplicate_brand_definition_is_refused() {
    let mut fixture = document(arrow_argument());
    fixture
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "body": {
                "duplicate": {
                    "HashConsedValue": [84, { "TypeVar": { "Free": 1 } }]
                }
            }
        }));
    assert_eq!(
        rewrite_document(fixture),
        Err(Refusal::HashCons("brand id is not defined exactly once"))
    );
}
