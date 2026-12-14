//! Synthetic coverage for the checked owned-producer bridge.

use horatio::{LlbcDocument, ProducerBridgeInputs, Refusal, bridge_producer};
use serde_json::{Value, json};

const PRODUCER_RS: &str = include_str!("../../minerva/src/metis/producer.rs");
const CLOCK_RS: &str = include_str!("../../minerva/src/kairos/clock/mod.rs");

fn name(path: &[&str]) -> Value {
    Value::Array(
        path.iter()
            .map(|ident| json!({ "Ident": [ident, 0] }))
            .collect(),
    )
}

fn method_name(module: &[&str], type_id: u64, method: &str) -> Value {
    let mut elements: Vec<Value> = module
        .iter()
        .map(|ident| json!({ "Ident": [ident, 0] }))
        .collect();
    let (params, type_arguments) = if type_id == 2 {
        (
            json!({
                "regions": [],
                "types": [{ "index": 0, "name": "TS", "variance": "Unknown" }],
                "const_generics": [],
                "trait_clauses": [{
                    "clause_id": 0,
                    "origin": "WhereClauseOnImpl",
                    "trait_": {
                        "regions": [],
                        "skip_binder": {
                            "id": 0,
                            "generics": {
                                "regions": [],
                                "types": [bound_type_var(1, 0)],
                                "const_generics": [],
                                "trait_refs": []
                            }
                        }
                    }
                }],
                "regions_outlive": [],
                "types_outlive": [],
                "trait_type_constraints": []
            }),
            vec![bound_type_var(0, 0)],
        )
    } else {
        (
            json!({
                "regions": [],
                "types": [],
                "const_generics": [],
                "trait_clauses": [],
                "regions_outlive": [],
                "types_outlive": [],
                "trait_type_constraints": []
            }),
            Vec::new(),
        )
    };
    elements.push(json!({
        "Impl": {
            "Ty": {
                "params": params,
                "skip_binder": {
                    "Untagged": {
                        "Adt": {
                            "id": { "Adt": type_id },
                            "generics": {
                                "regions": [],
                                "types": type_arguments,
                                "const_generics": [],
                                "trait_refs": []
                            }
                        }
                    }
                },
                "kind": "InherentImplBlock"
            }
        }
    }));
    elements.push(json!({ "Ident": [method, 0] }));
    Value::Array(elements)
}

fn function_source(file: &str, start: &str) -> String {
    let start = file.find(start).expect("fixture function exists");
    let source = &file[start..];
    let mut depth = 0usize;
    let mut opened = false;
    for (offset, byte) in source.bytes().enumerate() {
        match byte {
            b'{' => {
                opened = true;
                depth += 1;
            }
            b'}' if opened => {
                depth -= 1;
                if depth == 0 {
                    return source[..=offset].to_owned();
                }
            }
            _ => {}
        }
    }
    panic!("fixture function is unbalanced")
}

fn root(path: &[&str], source: &str, id: u64, inputs: Vec<Value>, output: Value) -> Value {
    json!({
        "def_id": id,
        "item_meta": {
            "name": name(path),
            "source_text": source,
            "is_local": true,
            "opacity": "Transparent",
            "lang_item": null
        },
        "signature": {
            "is_unsafe": false,
            "abi": "Rust",
            "is_variadic": false,
            "inputs": inputs,
            "output": output
        },
        "src": "TopLevel",
        "body": { "Structured": {} }
    })
}

fn roots() -> Vec<Value> {
    [
        "producer_clock_new_extraction_root",
        "producer_clock_observe_extraction_root",
        "producer_clock_produce_extraction_root",
    ]
    .into_iter()
    .enumerate()
    .map(|(index, function)| {
        let producer = owned_producer();
        let event = unit_event();
        let (inputs, output) = match function {
            "producer_clock_new_extraction_root" => (
                vec![uint("U64"), uint("U32")],
                adt(0, vec![producer, adt(4, Vec::new())]),
            ),
            "producer_clock_observe_extraction_root" => (
                vec![producer.clone(), event.clone()],
                tuple(vec![producer, event]),
            ),
            "producer_clock_produce_extraction_root" => (
                vec![producer.clone(), uint("U16")],
                tuple(vec![producer, event]),
            ),
            _ => unreachable!(),
        };
        root(
            &["minerva", "metis", "producer", function],
            &function_source(PRODUCER_RS, &format!("pub(super) fn {function}")),
            index as u64,
            inputs,
            output,
        )
    })
    .collect()
}

fn options(opacity: &[&str], destination: &str) -> Value {
    json!({
        "start_from": [
            "crate::metis::producer::producer_clock_new_extraction_root",
            "crate::metis::producer::producer_clock_observe_extraction_root",
            "crate::metis::producer::producer_clock_produce_extraction_root"
        ],
        "opaque": opacity,
        "no_dedup_serialized_ast": true,
        "dest_file": destination,
        "preset": "Aeneas"
    })
}

fn files() -> Value {
    json!([
        {
            "id": 0,
            "name": { "Local": "src/metis/producer.rs" },
            "crate_name": "minerva",
            "contents": PRODUCER_RS
        },
        {
            "id": 1,
            "name": { "Local": "src/kairos/clock/mod.rs" },
            "crate_name": "minerva",
            "contents": CLOCK_RS
        }
    ])
}

fn clock_type(kind: Value, opacity: &str) -> Value {
    json!({
        "def_id": 2,
        "item_meta": {
            "name": name(&["minerva", "kairos", "clock", "Clock"]),
            "opacity": opacity
        },
        "kind": kind
    })
}

fn source_document() -> Value {
    let fields = [
        "time_source",
        "station_id",
        "state",
        "max_forward_skew",
        "max_backward_skew",
        "peak_attempts",
        "config",
    ]
    .map(|field| json!({ "name": field, "attr_info": { "public": false } }));
    let calls: Vec<Value> = [100, 101, 102, 103, 104, 104, 105, 106, 107, 104, 108, 109]
        .map(|id| {
            json!({
                "kind": {
                    "Call": {
                        "call": {
                            "func": { "Regular": { "kind": { "Fun": { "Regular": id } } } }
                        }
                    }
                }
            })
        })
        .into();
    let mut functions = roots();
    functions.push(json!({
        "def_id": 50,
        "item_meta": {
            "name": method_name(&["minerva", "kairos", "clock"], 2, "advance_from"),
            "source_text": function_source(CLOCK_RS, "fn advance_from"),
            "is_local": true,
            "opacity": "Transparent",
            "lang_item": null
        },
        "signature": {
            "is_unsafe": false,
            "abi": "Rust",
            "is_variadic": false,
            "inputs": [0, 1, 2]
        },
        "src": "TopLevel",
        "body": {
            "Structured": {
                "calls": calls
            }
        }
    }));
    functions.extend([
        source_clock_method(
            55,
            "with_default_config",
            "pub fn with_default_config",
            vec![],
        ),
        source_clock_method(51, "now", "pub fn now", vec![call(52), call(53)]),
        source_clock_method(54, "observe", "pub fn observe", vec![call(52)]),
        source_clock_method(56, "station_id", "pub const fn station_id", vec![]),
        structured_clock_method(
            52,
            2,
            "advance",
            "fn advance",
            2,
            vec![trait_call(0), call(50)],
        ),
    ]);
    functions.extend([
        terminal_function(100, &["core"], "map"),
        terminal_function(101, &["portable_atomic"], "load"),
        method_function(102, 24, "last", "Transparent"),
        named_function(103, &["minerva", "kairos", "clock", "fold", "advance"]),
        terminal_function(104, &["core", "sync", "atomic"], "fetch_max"),
        method_function(105, 24, "minted", "Transparent"),
        terminal_function(106, &["portable_atomic"], "compare_exchange"),
        terminal_function(107, &["core", "result"], "is_ok"),
        terminal_function(108, &["minerva", "kairos", "backoff"], "backoff"),
        terminal_function(109, &["core", "num"], "saturating_add"),
        terminal_function(53, &["minerva", "kairos", "stamp"], "new"),
    ]);
    document(
        options(&[], "/tmp/source.llbc"),
        carrier_types()
            .into_iter()
            .chain([
                clock_type(json!({ "Struct": fields }), "Transparent"),
                json!({
                    "def_id": 24,
                    "item_meta": {
                        "name": name(&["minerva", "kairos", "clock", "state", "ClockState"])
                    },
                    "kind": { "Struct": [] }
                }),
            ])
            .collect(),
        functions,
    )
}

fn opaque_document() -> Value {
    let mut functions = roots();
    functions.extend([
        opaque_clock_method(20, "with_default_config"),
        opaque_clock_method(21, "observe"),
        opaque_clock_method(22, "station_id"),
        opaque_clock_method(23, "now"),
    ]);
    document(
        options(&["crate::kairos::clock"], "/tmp/opaque.llbc"),
        carrier_types()
            .into_iter()
            .chain([clock_type(json!("Opaque"), "Opaque")])
            .collect(),
        functions,
    )
}

fn document(options: Value, types: Vec<Value>, functions: Vec<Value>) -> Value {
    let traits = vec![
        json!({
            "def_id": 0,
            "item_meta": {
                "name": name(&["minerva", "kairos", "time", "TimeSource"])
            },
            "methods": [{
                "skip_binder": {
                    "name": "unreviewed",
                    "item_meta": {
                        "name": name(&[
                            "minerva",
                            "kairos",
                            "time",
                            "TimeSource",
                            "unreviewed"
                        ])
                    }
                },
                "kind": { "TraitMethod": [0, 0] }
            }]
        }),
        json!({
            "def_id": 1,
            "item_meta": {
                "name": name(&["minerva", "kairos", "stamp", "ToU16"])
            }
        }),
    ];
    json!({
        "charon_version": "test-pin",
        "has_errors": false,
        "translated": {
            "crate_name": "minerva",
            "target_information": [{ "target": "test" }],
            "options": options,
            "files": files(),
            "type_decls": indexed_declarations(types),
            "trait_decls": indexed_declarations(traits),
            "trait_impls": [],
            "global_decls": [],
            "fun_decls": indexed_declarations(functions)
        }
    })
}

fn indexed_declarations(declarations: Vec<Value>) -> Vec<Value> {
    let size = declarations
        .iter()
        .filter_map(|declaration| declaration.pointer("/def_id").and_then(Value::as_u64))
        .max()
        .map_or(0, |id| id as usize + 1);
    let mut indexed = vec![Value::Null; size];
    for declaration in declarations {
        let id = declaration
            .pointer("/def_id")
            .and_then(Value::as_u64)
            .unwrap() as usize;
        assert!(indexed[id].is_null());
        indexed[id] = declaration;
    }
    indexed
}

fn named_function(id: u64, path: &[&str]) -> Value {
    json!({ "def_id": id, "item_meta": { "name": name(path) }, "body": "Opaque" })
}

fn terminal_function(id: u64, prefix: &[&str], terminal: &str) -> Value {
    let mut path = prefix.to_vec();
    path.push(terminal);
    named_function(id, &path)
}

fn method_function(id: u64, type_id: u64, method: &str, opacity: &str) -> Value {
    let module = if type_id == 24 {
        &["minerva", "kairos", "clock", "state"][..]
    } else {
        &["minerva", "kairos", "clock"][..]
    };
    json!({
        "def_id": id,
        "item_meta": {
            "name": method_name(module, type_id, method),
            "opacity": opacity,
            "attr_info": { "public": true }
        },
        "body": "Opaque"
    })
}

fn trait_impl_name(implementation_id: u64) -> Value {
    let mut implementation_name = name(&["minerva", "kairos", "clock"])
        .as_array()
        .unwrap()
        .clone();
    implementation_name.push(json!({ "Impl": { "Trait": implementation_id } }));
    Value::Array(implementation_name)
}

fn trait_method_function(id: u64, implementation_id: u64, method: &str) -> Value {
    let mut method_name = trait_impl_name(implementation_id)
        .as_array()
        .unwrap()
        .clone();
    method_name.push(json!({ "Ident": [method, 0] }));
    json!({
        "def_id": id,
        "item_meta": {
            "name": method_name,
            "opacity": "Opaque",
            "is_local": true
        },
        "src": {
            "TraitImpl": {
                "impl_ref": { "id": implementation_id },
                "trait_ref": { "id": 0 },
                "item_id": { "Method": 0 }
            }
        },
        "body": "Opaque"
    })
}

fn trait_method_reference(function_id: u64) -> Value {
    json!({
        "skip_binder": { "id": function_id },
        "kind": { "TraitMethod": [0, 0] }
    })
}

fn add_foreign_borrow_method(document: &mut Value) {
    document
        .pointer_mut("/translated/trait_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 2,
            "item_meta": {
                "name": name(&["core", "borrow", "Borrow"]),
                "is_local": false,
                "opacity": "Foreign",
                "lang_item": null,
                "diagnostic_item": "Borrow"
            },
            "generics": foreign_type_generics(&["Self", "Borrowed"]),
            "implied_clauses": [],
            "consts": [],
            "types": [],
            "methods": [{
                "params": borrow_method_params(),
                "skip_binder": {
                    "name": "borrow",
                    "item_meta": {
                        "name": name(&["core", "borrow", "Borrow", "borrow"]),
                        "is_local": false,
                        "opacity": "Foreign",
                        "lang_item": null,
                        "diagnostic_item": null
                    },
                    "signature": {
                        "is_unsafe": false,
                        "abi": "Rust",
                        "is_variadic": false,
                        "inputs": [bound_shared_type_var(0)],
                        "output": bound_shared_type_var(1)
                    },
                    "default": null
                },
                "kind": { "TraitMethod": [2, 0] }
            }]
        }));
    let implementation_name = foreign_borrow_impl_name(0);
    document
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": {
                "name": implementation_name,
                "is_local": false,
                "opacity": "Foreign",
                "lang_item": null,
                "diagnostic_item": null
            },
            "impl_trait": {
                "id": 2,
                "generics": {
                    "regions": [],
                    "types": [type_var(0), type_var(0)],
                    "const_generics": [],
                    "trait_refs": []
                }
            },
            "generics": foreign_type_generics(&["T"]),
            "implied_trait_refs": [],
            "consts": [],
            "types": [],
            "methods": [{
                "params": borrow_method_params(),
                "skip_binder": {
                    "id": 24,
                    "generics": {
                        "regions": [{ "Var": { "Bound": [0, 0] } }],
                        "types": [type_var(0)],
                        "const_generics": [],
                        "trait_refs": []
                    }
                },
                "kind": { "TraitMethod": [2, 0] }
            }]
        }));
    let mut function_name = foreign_borrow_impl_name(0).as_array().unwrap().clone();
    function_name.push(json!({ "Ident": ["borrow", 0] }));
    let function = json!({
        "def_id": 24,
        "item_meta": {
            "name": function_name,
            "is_local": false,
            "opacity": "Foreign",
            "lang_item": null,
            "diagnostic_item": "noop_method_borrow"
        },
        "generics": {
            "regions": [{
                "index": 0,
                "name": null,
                "variance": "Invariant",
                "mutability": "Unknown"
            }],
            "types": [{ "index": 0, "name": "T", "variance": "Unknown" }],
            "const_generics": [],
            "trait_clauses": [],
            "regions_outlive": [],
            "types_outlive": [{
                "regions": [],
                "skip_binder": [type_var(0), { "Var": { "Free": 0 } }]
            }],
            "trait_type_constraints": []
        },
        "signature": {
            "is_unsafe": false,
            "abi": "Rust",
            "is_variadic": false,
            "inputs": [shared_type_var(0)],
            "output": shared_type_var(0)
        },
        "src": {
            "TraitImpl": {
                "impl_ref": {
                    "id": 0,
                    "generics": {
                        "regions": [],
                        "types": [type_var(0)],
                        "const_generics": [],
                        "trait_refs": []
                    }
                },
                "trait_ref": {
                    "id": 2,
                    "generics": {
                        "regions": [],
                        "types": [type_var(0), type_var(0)],
                        "const_generics": [],
                        "trait_refs": []
                    }
                },
                "item_id": { "Method": 0 },
                "reuses_default": true
            }
        },
        "is_global_initializer": null,
        "body": "Opaque"
    });
    let functions = document
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap();
    if functions.len() <= 24 {
        functions.resize(25, Value::Null);
    }
    functions[24] = function;
}

fn foreign_borrow_impl_name(implementation_id: u64) -> Value {
    let mut implementation_name = name(&["core", "borrow"]).as_array().unwrap().clone();
    implementation_name.push(json!({ "Impl": { "Trait": implementation_id } }));
    Value::Array(implementation_name)
}

fn shared_type_var(index: u64) -> Value {
    json!({ "Untagged": { "Ref": [{ "Var": { "Free": 0 } }, type_var(index), "Shared"] } })
}

fn bound_shared_type_var(index: u64) -> Value {
    json!({ "Untagged": { "Ref": [{ "Var": { "Bound": [0, 0] } }, type_var(index), "Shared"] } })
}

fn foreign_type_generics(names: &[&str]) -> Value {
    json!({
        "regions": [],
        "types": names
            .iter()
            .enumerate()
            .map(|(index, name)| json!({
                "index": index,
                "name": name,
                "variance": "Unknown"
            }))
            .collect::<Vec<_>>(),
        "const_generics": [],
        "trait_clauses": [],
        "regions_outlive": [],
        "types_outlive": [],
        "trait_type_constraints": []
    })
}

fn borrow_method_params() -> Value {
    json!({
        "regions": [{
            "index": 0,
            "name": null,
            "variance": "Invariant",
            "mutability": "Unknown"
        }],
        "types": [],
        "const_generics": [],
        "trait_clauses": [],
        "regions_outlive": [],
        "types_outlive": [],
        "trait_type_constraints": []
    })
}

fn opaque_clock_method(id: u64, method: &str) -> Value {
    let (type_names, has_receiver, bounds, inputs, output) = match method {
        "with_default_config" => (
            &["TS"][..],
            false,
            &[(0, 0)][..],
            vec![type_var(0), uint("U32")],
            adt(0, vec![adt(2, vec![type_var(0)]), adt(4, Vec::new())]),
        ),
        "observe" => (
            &["TS"][..],
            true,
            &[(0, 0)][..],
            vec![shared_clock_ref(), adt(7, Vec::new())],
            tuple(Vec::new()),
        ),
        "station_id" => (
            &["TS"][..],
            true,
            &[(0, 0)][..],
            vec![shared_clock_ref()],
            uint("U32"),
        ),
        "now" => (
            &["TS", "T"][..],
            true,
            &[(0, 0), (1, 1)][..],
            vec![shared_clock_ref(), type_var(1)],
            adt(7, Vec::new()),
        ),
        _ => unreachable!(),
    };
    let mut method = method_function(id, 2, method, "Opaque");
    let object = method.as_object_mut().unwrap();
    object.insert(
        "generics".into(),
        method_generics(type_names, has_receiver, bounds),
    );
    object.insert(
        "signature".into(),
        json!({
            "is_unsafe": false,
            "abi": "Rust",
            "is_variadic": false,
            "inputs": inputs,
            "output": output
        }),
    );
    object.insert("src".into(), json!("TopLevel"));
    object.insert("is_global_initializer".into(), Value::Null);
    let item_meta = object
        .get_mut("item_meta")
        .and_then(Value::as_object_mut)
        .unwrap();
    item_meta.insert("is_local".into(), json!(true));
    item_meta.insert("lang_item".into(), Value::Null);
    method
}

fn source_clock_method(id: u64, method: &str, source_start: &str, calls: Vec<Value>) -> Value {
    let mut method = opaque_clock_method(id, method);
    *method.pointer_mut("/item_meta/opacity").unwrap() = json!("Transparent");
    method
        .pointer_mut("/item_meta")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert(
            "source_text".into(),
            json!(function_source(CLOCK_RS, source_start)),
        );
    *method.pointer_mut("/body").unwrap() = json!({ "Structured": { "calls": calls } });
    method
}

fn method_generics(type_names: &[&str], has_receiver: bool, bounds: &[(u64, u64)]) -> Value {
    let regions = if has_receiver {
        vec![json!({ "index": 0, "name": null })]
    } else {
        Vec::new()
    };
    let types: Vec<Value> = type_names
        .iter()
        .enumerate()
        .map(|(index, name)| json!({ "index": index, "name": name }))
        .collect();
    let trait_clauses: Vec<Value> = bounds
        .iter()
        .enumerate()
        .map(|(clause_id, (trait_id, type_index))| {
            json!({
                "clause_id": clause_id,
                "trait_": {
                    "regions": [],
                    "skip_binder": {
                        "id": trait_id,
                        "generics": {
                            "regions": [],
                            "types": [type_var(*type_index)],
                            "const_generics": [],
                            "trait_refs": []
                        }
                    }
                }
            })
        })
        .collect();
    let types_outlive = if has_receiver {
        vec![json!({
            "regions": [],
            "skip_binder": [type_var(0), { "Var": { "Free": 0 } }]
        })]
    } else {
        Vec::new()
    };
    json!({
        "regions": regions,
        "types": types,
        "const_generics": [],
        "trait_clauses": trait_clauses,
        "regions_outlive": [],
        "types_outlive": types_outlive,
        "trait_type_constraints": []
    })
}

fn adt(id: u64, types: Vec<Value>) -> Value {
    json!({
        "Untagged": {
            "Adt": {
                "id": { "Adt": id },
                "generics": {
                    "regions": [],
                    "types": types,
                    "const_generics": [],
                    "trait_refs": []
                }
            }
        }
    })
}

fn tuple(types: Vec<Value>) -> Value {
    json!({
        "Untagged": {
            "Adt": {
                "id": "Tuple",
                "generics": {
                    "regions": [],
                    "types": types,
                    "const_generics": [],
                    "trait_refs": []
                }
            }
        }
    })
}

fn uint(width: &str) -> Value {
    json!({ "Untagged": { "Literal": { "UInt": width } } })
}

fn type_var(index: u64) -> Value {
    json!({ "Untagged": { "TypeVar": { "Free": index } } })
}

fn bound_type_var(debruijn: u64, index: u64) -> Value {
    json!({ "Untagged": { "TypeVar": { "Bound": [debruijn, index] } } })
}

fn shared_clock_ref() -> Value {
    json!({
        "Untagged": {
            "Ref": [
                { "Var": { "Free": 0 } },
                adt(2, vec![type_var(0)]),
                "Shared"
            ]
        }
    })
}

fn owned_producer() -> Value {
    adt(1, vec![adt(2, vec![adt(3, Vec::new())])])
}

fn unit_event() -> Value {
    adt(5, vec![tuple(Vec::new()), adt(6, Vec::new())])
}

fn carrier_types() -> Vec<Value> {
    [
        (0, &["core", "result", "Result"] as &[_]),
        (1, &["minerva", "metis", "producer", "Producer"] as &[_]),
        (
            3,
            &["minerva", "metis", "producer", "ExtractionTimeSource"] as &[_],
        ),
        (
            4,
            &["minerva", "kairos", "clock", "error", "ClockError"] as &[_],
        ),
        (5, &["minerva", "metis", "event", "Event"] as &[_]),
        (
            6,
            &["minerva", "metis", "version_vector", "VersionVector"] as &[_],
        ),
        (7, &["minerva", "kairos", "stamp", "Kairos"] as &[_]),
    ]
    .map(|(id, path)| {
        json!({
            "def_id": id,
            "item_meta": { "name": name(path) },
            "kind": { "Struct": [] }
        })
    })
    .into()
}

fn structured_clock_method(
    id: u64,
    type_id: u64,
    method: &str,
    source_start: &str,
    inputs: usize,
    calls: Vec<Value>,
) -> Value {
    json!({
        "def_id": id,
        "item_meta": {
            "name": method_name(&["minerva", "kairos", "clock"], type_id, method),
            "source_text": function_source(CLOCK_RS, source_start),
            "is_local": true,
            "opacity": "Transparent",
            "lang_item": null
        },
        "signature": {
            "is_unsafe": false,
            "abi": "Rust",
            "is_variadic": false,
            "inputs": vec![json!(null); inputs]
        },
        "src": "TopLevel",
        "body": { "Structured": { "calls": calls } }
    })
}

fn call(id: u64) -> Value {
    json!({
        "kind": {
            "Call": {
                "call": {
                    "func": { "Regular": { "kind": { "Fun": { "Regular": id } } } }
                }
            }
        }
    })
}

fn trait_call(trait_id: u64) -> Value {
    json!({
        "kind": {
            "Call": {
                "call": {
                    "func": {
                        "Regular": {
                            "kind": {
                                "Trait": [{
                                    "Untagged": {
                                        "trait_decl_ref": {
                                            "skip_binder": { "id": trait_id }
                                        }
                                    }
                                }, 0]
                            }
                        }
                    }
                }
            }
        }
    })
}

fn bridge(source: &Value, opaque: &Value) -> Result<horatio::ProducerBridge, Refusal> {
    let source = serde_json::to_string(source).unwrap();
    let opaque = serde_json::to_string(opaque).unwrap();
    bridge_producer(ProducerBridgeInputs {
        source: LlbcDocument::try_from(source.as_str()).unwrap(),
        opaque: LlbcDocument::try_from(opaque.as_str()).unwrap(),
    })
}

#[test]
fn exact_views_release_the_opaque_document_unchanged() {
    let source = source_document();
    let opaque = opaque_document();
    let expected = serde_json::to_string(&opaque).unwrap();
    let bridge = bridge(&source, &opaque).unwrap();
    assert_eq!(bridge.report().source_function_id().get(), 50);
    assert_eq!(bridge.report().checked_calls().get(), 12);
    assert_eq!(bridge.report().opaque_clock_methods().get(), 4);
    assert_eq!(bridge.llbc().as_str(), expected);
}

#[test]
fn a_changed_atomic_call_census_is_refused() {
    let mut source = source_document();
    source
        .pointer_mut("/translated/fun_decls/50/body/Structured/calls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .pop();
    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerLoop("saturating_add"))
    );
}

#[test]
fn a_different_producer_carrier_is_refused() {
    let mut source = source_document();
    *source
        .pointer_mut("/translated/fun_decls/2/signature/inputs/0")
        .unwrap() = adt(1, vec![adt(2, vec![adt(6, Vec::new())])]);
    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerRoot("owned carrier signature deviates"))
    );
}

#[test]
fn a_second_or_missing_time_sample_is_refused() {
    let mut source = source_document();
    source
        .pointer_mut("/translated/fun_decls/52/body/Structured/calls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .remove(0);
    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerLoop("single time-source sample"))
    );
}

#[test]
fn a_deduplicated_source_graph_is_refused() {
    let mut source = source_document();
    source
        .as_object_mut()
        .unwrap()
        .insert("rogue".into(), json!({ "Deduplicated": 1 }));
    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerSource("serialized graph is deduplicated"))
    );
}

#[test]
fn a_non_aeneas_preset_is_refused_in_both_views() {
    let mut source = source_document();
    *source.pointer_mut("/translated/options/preset").unwrap() = json!("Other");
    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerSource("translation preset deviates"))
    );

    let mut opaque = opaque_document();
    *opaque.pointer_mut("/translated/options/preset").unwrap() = json!("Other");
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("translation preset deviates"))
    );
}

#[test]
fn source_content_drift_between_views_is_refused() {
    let source = source_document();
    let mut opaque = opaque_document();
    *opaque.pointer_mut("/translated/files/0/contents").unwrap() = json!("different source");
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerCorrespondence(
            "shared source file contents differ"
        ))
    );
}

#[test]
fn malformed_or_duplicate_source_file_identities_are_refused() {
    let cases = [
        (
            "/translated/files/0/name",
            Value::Null,
            "source file name is malformed",
        ),
        (
            "/translated/files/0/name",
            json!({ "Virtual": "src/metis/producer.rs" }),
            "source file name is not local",
        ),
        (
            "/translated/files/0/crate_name",
            Value::Null,
            "source file crate is malformed",
        ),
        (
            "/translated/files/0/contents",
            json!(17),
            "source file contents are malformed",
        ),
        (
            "/translated/files/1/id",
            json!(0),
            "source file id is not unique",
        ),
        (
            "/translated/files/1/name",
            json!({ "Local": "src/metis/producer.rs" }),
            "source file identity is not unique",
        ),
    ];

    for (pointer, replacement, detail) in cases {
        let mut source = source_document();
        *source.pointer_mut(pointer).unwrap() = replacement;
        assert_eq!(
            bridge(&source, &opaque_document()),
            Err(Refusal::ProducerSource(detail))
        );
    }

    let mut opaque = opaque_document();
    *opaque.pointer_mut("/translated/files/0/name").unwrap() = Value::Null;
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("source file name is malformed"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/options")
        .and_then(Value::as_object_mut)
        .unwrap()
        .remove("dest_file");
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("destination option is absent"))
    );
}

#[test]
fn unavailable_shared_source_contents_are_accepted() {
    let mut source = source_document();
    let mut opaque = opaque_document();
    *source.pointer_mut("/translated/files/1/contents").unwrap() = Value::Null;
    *opaque.pointer_mut("/translated/files/1/contents").unwrap() = Value::Null;

    assert!(bridge(&source, &opaque).is_ok());
}

#[test]
fn an_empty_source_file_table_is_refused() {
    for opaque in [false, true] {
        let mut source = source_document();
        let mut opaque_document = opaque_document();
        let document = if opaque {
            &mut opaque_document
        } else {
            &mut source
        };
        *document.pointer_mut("/translated/files").unwrap() = json!([]);

        let expected = if opaque {
            Refusal::ProducerOpaque("source file table is empty")
        } else {
            Refusal::ProducerSource("source file table is empty")
        };
        assert_eq!(bridge(&source, &opaque_document), Err(expected));
    }
}

#[test]
fn opaque_view_may_omit_source_only_files() {
    let source = source_document();
    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/files")
        .and_then(Value::as_array_mut)
        .unwrap()
        .pop();

    assert!(bridge(&source, &opaque).is_ok());
}

#[test]
fn an_extra_opaque_clock_method_is_refused() {
    let source = source_document();
    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(method_function(24, 2, "advance_from", "Opaque"));
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    let mut opaque = opaque_document();
    let mut extra = method_function(24, 2, "advance_from", "Transparent");
    *extra.pointer_mut("/body").unwrap() = json!({ "Structured": {} });
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(extra);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    let mut opaque = opaque_document();
    let mut extra = opaque_clock_method(24, "now");
    *extra.pointer_mut("/item_meta/name/4/Ident/0").unwrap() = json!("advance_from");
    *extra.pointer_mut("/item_meta/name/3/Impl/Ty/kind").unwrap() = json!("Other");
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(extra);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": {
                "name": trait_impl_name(0)
            },
            "impl_trait": {
                "id": 0,
                "generics": {
                    "regions": [],
                    "types": [adt(2, vec![type_var(0)])],
                    "const_generics": [],
                    "trait_refs": []
                }
            },
            "methods": [trait_method_reference(24)]
        }));
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(trait_method_function(24, 0, "unreviewed"));
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );
    for locality in [Some(false), None] {
        let mut changed = opaque.clone();
        let item_meta = changed
            .pointer_mut("/translated/fun_decls/24/item_meta")
            .and_then(Value::as_object_mut)
            .unwrap();
        match locality {
            Some(is_local) => {
                item_meta.insert("is_local".into(), json!(is_local));
            }
            None => {
                item_meta.remove("is_local");
            }
        }
        assert_eq!(
            bridge(&source, &changed),
            Err(Refusal::ProducerOpaque("clock method surface deviates"))
        );
    }
    for body in ["Missing", "Extern", "Intrinsic"] {
        let mut changed = opaque.clone();
        *changed
            .pointer_mut("/translated/fun_decls/24/body")
            .unwrap() = json!(body);
        assert_eq!(
            bridge(&source, &changed),
            Err(Refusal::ProducerOpaque("clock method surface deviates"))
        );
    }
    *opaque
        .pointer_mut("/translated/fun_decls/24/item_meta/name/4/Ident/0")
        .unwrap() = json!("renamed");
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("trait method identity deviates"))
    );
    *opaque
        .pointer_mut("/translated/fun_decls/24/item_meta/name/4/Ident/0")
        .unwrap() = json!("unreviewed");
    *opaque
        .pointer_mut("/translated/trait_impls/0/impl_trait/id")
        .unwrap() = json!(2);
    *opaque
        .pointer_mut("/translated/trait_impls/0/methods/0/kind/TraitMethod/0")
        .unwrap() = json!(2);
    *opaque
        .pointer_mut("/translated/fun_decls/24/src/TraitImpl/trait_ref/id")
        .unwrap() = json!(2);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("trait method identity deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": { "name": trait_impl_name(0) },
            "impl_trait": {
                "id": 0,
                "generics": {
                    "types": [type_var(0)]
                }
            },
            "methods": [trait_method_reference(24)]
        }));
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(trait_method_function(24, 0, "unreviewed"));
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );
    *opaque
        .pointer_mut("/translated/fun_decls/24/item_meta/is_local")
        .unwrap() = json!(false);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );
    let mut external_impl_local_trait = opaque.clone();
    let implementation_name = foreign_borrow_impl_name(0);
    *external_impl_local_trait
        .pointer_mut("/translated/trait_impls/0/item_meta/name")
        .unwrap() = implementation_name.clone();
    let mut function_name = implementation_name.as_array().unwrap().clone();
    function_name.push(json!({ "Ident": ["unreviewed", 0] }));
    *external_impl_local_trait
        .pointer_mut("/translated/fun_decls/24/item_meta/name")
        .unwrap() = Value::Array(function_name);
    assert_eq!(
        bridge(&source, &external_impl_local_trait),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    let mut source_with_foreign_method = source_document();
    let mut opaque_with_foreign_method = opaque_document();
    add_foreign_borrow_method(&mut source_with_foreign_method);
    add_foreign_borrow_method(&mut opaque_with_foreign_method);
    let result = bridge(&source_with_foreign_method, &opaque_with_foreign_method);
    assert!(result.is_ok(), "{result:?}");
    let mut owned_impl_foreign_trait = opaque_with_foreign_method.clone();
    let implementation_name = trait_impl_name(0);
    *owned_impl_foreign_trait
        .pointer_mut("/translated/trait_impls/0/item_meta/name")
        .unwrap() = implementation_name.clone();
    let mut function_name = implementation_name.as_array().unwrap().clone();
    function_name.push(json!({ "Ident": ["borrow", 0] }));
    *owned_impl_foreign_trait
        .pointer_mut("/translated/fun_decls/24/item_meta/name")
        .unwrap() = Value::Array(function_name);
    assert_eq!(
        bridge(&source_with_foreign_method, &owned_impl_foreign_trait),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    for implementation_id in [0, 1] {
        let mut opaque = opaque_document();
        opaque
            .pointer_mut("/translated/trait_impls")
            .and_then(Value::as_array_mut)
            .unwrap()
            .push(Value::Null);
        opaque
            .pointer_mut("/translated/fun_decls")
            .and_then(Value::as_array_mut)
            .unwrap()
            .push(trait_method_function(24, implementation_id, "unresolved"));
        assert_eq!(
            bridge(&source, &opaque),
            Err(Refusal::ProducerOpaque("trait method identity deviates"))
        );
    }

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "def_id": 0 }));
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque(
            "trait method implementation is unresolved"
        ))
    );

    let mut opaque = opaque_document();
    let mut extra = trait_method_function(24, 0, "unresolved");
    *extra.pointer_mut("/item_meta/opacity").unwrap() = json!("Transparent");
    *extra.pointer_mut("/body").unwrap() = json!({ "Structured": {} });
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(extra);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("trait method identity deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": {
                "name": trait_impl_name(0)
            },
            "impl_trait": {
                "id": 0,
                "generics": {
                    "types": [adt(2, vec![type_var(0)])]
                }
            },
            "methods": [trait_method_reference(24)]
        }));
    let mut extra = trait_method_function(24, 0, "unreviewed");
    *extra.pointer_mut("/item_meta/name").unwrap() =
        name(&["minerva", "kairos", "clock", "unreviewed"]);
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(extra);
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("trait method identity deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": { "name": trait_impl_name(0) },
            "impl_trait": {
                "id": 0,
                "generics": {
                    "types": [adt(2, vec![type_var(0)])]
                }
            },
            "methods": []
        }));
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push({
            let mut method = trait_method_function(24, 0, "unreviewed");
            *method.pointer_mut("/item_meta/name").unwrap() =
                name(&["minerva", "kairos", "clock", "unreviewed"]);
            method
        });
    assert_eq!(
        bridge(&source, &opaque),
        Err(Refusal::ProducerOpaque("trait method identity deviates"))
    );
}

#[test]
fn an_opaque_clock_signature_deviation_is_refused() {
    let cases = [
        ("/translated/fun_decls/20/signature/inputs/1", uint("U64")),
        (
            "/translated/fun_decls/21/signature/inputs/0/Untagged/Ref/2",
            json!("Mut"),
        ),
        ("/translated/fun_decls/22/signature/output", uint("U64")),
        ("/translated/fun_decls/23/signature/inputs/1", type_var(0)),
        (
            "/translated/fun_decls/23/generics/trait_clauses/1/trait_/skip_binder/id",
            json!(0),
        ),
        ("/translated/fun_decls/23/signature/is_unsafe", json!(true)),
        (
            "/translated/fun_decls/20/item_meta/attr_info/public",
            json!(false),
        ),
        ("/translated/fun_decls/23/item_meta/is_local", json!(false)),
        ("/translated/fun_decls/23/is_global_initializer", json!(0)),
    ];

    for (pointer, replacement) in cases {
        let mut opaque = opaque_document();
        *opaque.pointer_mut(pointer).unwrap() = replacement;
        assert_eq!(
            bridge(&source_document(), &opaque),
            Err(Refusal::ProducerOpaque("clock method signature deviates"))
        );
    }
}

#[test]
fn a_source_clock_signature_deviation_is_refused() {
    let cases = [
        ("/translated/fun_decls/55/signature/inputs/1", uint("U64")),
        ("/translated/fun_decls/54/signature/inputs/1", uint("U32")),
        ("/translated/fun_decls/56/signature/output", uint("U64")),
        ("/translated/fun_decls/51/signature/inputs/1", type_var(0)),
        (
            "/translated/fun_decls/55/item_meta/attr_info/public",
            json!(false),
        ),
    ];

    for (pointer, replacement) in cases {
        let mut source = source_document();
        *source.pointer_mut(pointer).unwrap() = replacement;
        assert_eq!(
            bridge(&source, &opaque_document()),
            Err(Refusal::ProducerSource(
                "source clock method signature deviates"
            ))
        );
    }
}

#[test]
fn a_noncanonical_opaque_clock_method_name_is_refused() {
    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls/20/item_meta/name")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "Ident": ["extra", 0] }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls/20/item_meta/name")
        .and_then(Value::as_array_mut)
        .unwrap()
        .swap(2, 3);
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("clock method surface deviates"))
    );

    for (pointer, replacement) in [
        (
            "/translated/fun_decls/20/item_meta/name/3/Impl/Ty/params/types/0/name",
            json!("Other"),
        ),
        (
            "/translated/fun_decls/20/item_meta/name/3/Impl/Ty/skip_binder/Untagged/Adt/generics/types/0/Untagged/TypeVar/Bound/1",
            json!(1),
        ),
        (
            "/translated/fun_decls/20/item_meta/name/3/Impl/Ty/kind",
            json!("Other"),
        ),
    ] {
        let mut opaque = opaque_document();
        *opaque.pointer_mut(pointer).unwrap() = replacement;
        assert_eq!(
            bridge(&source_document(), &opaque),
            Err(Refusal::ProducerOpaque("clock method surface deviates"))
        );
    }
}

#[test]
fn a_noncanonical_source_clock_impl_is_refused() {
    let mut source = source_document();
    *source
        .pointer_mut("/translated/fun_decls/55/item_meta/name/3/Impl/Ty/params/types/0/name")
        .unwrap() = json!("Other");

    assert_eq!(
        bridge(&source, &opaque_document()),
        Err(Refusal::ProducerSource(
            "source clock method surface deviates"
        ))
    );
}

#[test]
fn off_slot_trait_clause_ids_anywhere_are_refused() {
    for clause_id in [0, 2] {
        let mut opaque = opaque_document();
        *opaque
            .pointer_mut("/translated/fun_decls/23/generics/trait_clauses/1/clause_id")
            .unwrap() = json!(clause_id);
        assert_eq!(
            bridge(&source_document(), &opaque),
            Err(Refusal::ProducerOpaque(
                "trait clause ids are absent or off-slot"
            ))
        );
    }

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls/23/generics/trait_clauses")
        .and_then(Value::as_array_mut)
        .unwrap()
        .swap(0, 1);
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait clause ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls/0")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert(
            "generics".into(),
            json!({ "trait_clauses": [{ "clause_id": 1 }] }),
        );
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait clause ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_decls/0")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert("implied_clauses".into(), json!([{ "clause_id": 1 }]));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait clause ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_decls/0")
        .and_then(Value::as_object_mut)
        .unwrap()
        .insert(
            "types".into(),
            json!([{
                "skip_binder": {
                    "implied_clauses": [{ "clause_id": 1 }]
                }
            }]),
        );
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait clause ids are absent or off-slot"
        ))
    );
}

#[test]
fn ambiguous_declaration_identities_are_refused() {
    let mut opaque = opaque_document();
    *opaque
        .pointer_mut("/translated/fun_decls/20/def_id")
        .unwrap() = Value::Null;
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "function declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/fun_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .swap(20, 21);
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "function declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    *opaque
        .pointer_mut("/translated/fun_decls/20/def_id")
        .unwrap() = json!(0);
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "function declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 0,
            "item_meta": { "name": name(&["other", "Trait"]) }
        }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/type_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 7,
            "item_meta": { "name": name(&["other", "Type"]) },
            "kind": { "Struct": [] }
        }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "type declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/type_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 8,
            "item_meta": {
                "name": name(&["minerva", "kairos", "stamp", "Kairos"])
            },
            "kind": { "Struct": [] }
        }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("clock method signature deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({
            "def_id": 2,
            "item_meta": {
                "name": name(&["minerva", "kairos", "stamp", "ToU16"])
            }
        }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque("clock method signature deviates"))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/global_decls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .push(json!({ "def_id": 1 }));
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "global declaration ids are absent or off-slot"
        ))
    );

    let mut opaque = opaque_document();
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .extend([json!({ "def_id": 0 }), json!({ "def_id": 1 })]);
    opaque
        .pointer_mut("/translated/trait_impls")
        .and_then(Value::as_array_mut)
        .unwrap()
        .swap(0, 1);
    assert_eq!(
        bridge(&source_document(), &opaque),
        Err(Refusal::ProducerOpaque(
            "trait implementation ids are absent or off-slot"
        ))
    );
}

#[test]
fn a_reformatted_view_is_refused_before_validation() {
    let source = serde_json::to_string_pretty(&source_document()).unwrap();
    let opaque = serde_json::to_string(&opaque_document()).unwrap();
    assert_eq!(
        bridge_producer(ProducerBridgeInputs {
            source: LlbcDocument::try_from(source.as_str()).unwrap(),
            opaque: LlbcDocument::try_from(opaque.as_str()).unwrap(),
        }),
        Err(Refusal::RoundTrip)
    );
}
