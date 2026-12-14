use serde_json::{Value, json};

use super::{
    BODY, CHOOSE, EXECUTE, INDEX, MAX_DEPTH, MAX_LLBC_BYTES, RUN, Reason, SELECT, SELECTION,
    SOURCE_PATH, encoding, input, reflection, source_hash,
};

fn empty_crate() -> Value {
    json!({
        "charon_version":"0.1.232", "has_errors":false,
        "translated":{"crate_name":"vave", "type_decls":[], "fun_decls":[]}
    })
}

fn empty_generics() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
        "regions_outlive":[],"types_outlive":[],"trait_type_constraints":[]})
}

fn nominal_declaration(id: usize, name: &str) -> Value {
    json!({"def_id":id,"item_meta":{"name":name.split("::")
        .map(|part| json!({"Ident":[part,0]})).collect::<Vec<_>>()},
        "generics":empty_generics(),"kind":{"Struct":[]}})
}

fn inherent_path(name: &str, id: usize) -> Value {
    let mut path: Vec<_> = name
        .split("::")
        .map(|part| json!({"Ident":[part,0]}))
        .collect();
    let slot = path.len() - 2;
    path[slot] = json!({"Impl":{"Ty":{
        "params":empty_generics(),"kind":"InherentImplBlock",
        "skip_binder":{"Adt":{"id":{"Adt":id},"generics":{
            "regions":[],"types":[],"const_generics":[],"trait_refs":[]
        }}}
    }}});
    json!(path)
}

// Keep each test's explicit nominal IDs, then append only missing helper
// declarations and bind method paths to those declarations.
fn projection_types(document: &mut Value, mut declarations: Vec<Value>) {
    for (nominal, methods) in [
        ("vave::petri::Prepared", &[(0, RUN), (1, BODY)][..]),
        ("vave::petri::Choice", &[(2, CHOOSE)][..]),
        ("vave::petri::Selection", &[(5, SELECTION)][..]),
    ] {
        let path: Vec<_> = nominal
            .split("::")
            .map(|part| json!({"Ident":[part,0]}))
            .collect();
        let matching: Vec<_> = declarations
            .iter()
            .enumerate()
            .filter_map(|(id, declaration)| {
                (declaration["item_meta"]["name"] == json!(path)).then_some(id)
            })
            .collect();
        assert!(matching.len() <= 1, "unique fixture nominal {nominal}");
        let id = if let Some(id) = matching.first() {
            *id
        } else {
            let id = declarations.len();
            declarations.push(nominal_declaration(id, nominal));
            id
        };
        if declarations[id].get("generics").is_none() {
            declarations[id]["generics"] = empty_generics();
        }
        for &(function, name) in methods {
            document["translated"]["fun_decls"][function]["item_meta"]["name"] =
                inherent_path(name, id);
        }
    }
    document["translated"]["type_decls"] = json!(declarations);
}

fn projection_fixture() -> Value {
    let mut value = empty_crate();
    value["translated"]["fun_decls"] = Value::Array(
        [RUN, BODY, CHOOSE, INDEX, SELECT, SELECTION].iter().enumerate().map(|(id, name)| {
            let path: Vec<_> = name.split("::").map(|part| json!({"Ident":[part,0]})).collect();
            json!({"def_id":id,"item_meta":{"name":path},
                "generics":{"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"regions_outlive":[],"types_outlive":[],"trait_type_constraints":[]},
                "signature":{"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[],"output":{"Literal":"Bool"}},
                "body":{"Structured":{
                    "locals":{"arg_count":0,"locals":(0..43).map(|index| json!({"index":index,"ty":{"Literal":"Bool"}})).collect::<Vec<_>>()},
                    "body":{"statements":[{"id":0,"kind":"Return"}]}
                }}})
        }).collect(),
    );
    projection_types(&mut value, Vec::new());
    value
}

fn call_pointer(id: usize, types: &[Value]) -> Value {
    json!({"kind":{"Fun":{"Regular":id}},"generics":{
        "regions":[],"types":types,"const_generics":[],"trait_refs":[]
    }})
}

pub(super) fn option_declaration(id: u64) -> Value {
    json!({"def_id":id,"item_meta":{"name":[
        {"Ident":["core",0]},{"Ident":["option",0]},{"Ident":["Option",0]}
    ]},"generics":{
        "regions":[],"types":[{"index":0,"name":"T","variance":"Covariant"}],
        "const_generics":[],"trait_clauses":[],"regions_outlive":[],
        "types_outlive":[],"trait_type_constraints":[]
    },"kind":{"Enum":[
        {"id":0,"name":"None","fields":[],"discriminant":{"Scalar":{"Signed":["Isize","0"]}}},
        {"id":1,"name":"Some","fields":[{"name":null,"ty":{"TypeVar":{"Free":0}}}],
            "discriminant":{"Scalar":{"Signed":["Isize","1"]}}}
    ]}})
}

pub(super) fn option_layout_mutants(declaration: &Value) -> Vec<(Value, &'static str)> {
    let mut mutants = Vec::new();
    for (case, detail) in [
        (0, "option layout variant count differs"),
        (1, "option layout variant count differs"),
        (2, "option layout variant IDs differ"),
        (3, "option layout variant IDs differ"),
        (4, "option layout variant names differ"),
        (5, "option layout variant names differ"),
        (6, "option layout None payload differs"),
        (7, "option layout Some payload differs"),
        (8, "option layout Some payload differs"),
        (9, "option layout Some payload differs"),
        (10, "option layout Some payload differs"),
        (11, "option layout Some payload differs"),
    ] {
        let mut mutant = declaration.clone();
        let variants = &mut mutant["kind"]["Enum"];
        match case {
            0 => variants
                .as_array_mut()
                .unwrap()
                .push(json!({"id":2,"name":"Third","fields":[]})),
            1 => {
                variants.as_array_mut().unwrap().pop();
            }
            2 => variants[0]["id"] = json!(1),
            3 => variants.as_array_mut().unwrap().swap(0, 1),
            4 => variants[0]["name"] = json!("Absent"),
            5 => variants[1]["name"] = json!("Present"),
            6 => variants[0]["fields"] = json!([{"name":null,"ty":{"TypeVar":{"Free":0}}}]),
            7 => variants[1]["fields"] = json!([]),
            8 => variants[1]["fields"]
                .as_array_mut()
                .unwrap()
                .push(json!({"name":null,"ty":{"TypeVar":{"Free":0}}})),
            9 => variants[1]["fields"][0]["name"] = json!("payload"),
            10 => variants[1]["fields"][0]["ty"] = json!({"TypeVar":{"Free":1}}),
            11 => variants[1]["fields"][0]["ty"] = json!({"Literal":"Bool"}),
            _ => unreachable!(),
        }
        mutants.push((mutant, detail));
    }
    mutants
}

fn option_match_fixture() -> Value {
    let mut document = projection_fixture();
    let option = json!({"Adt":{"id":{"Adt":0},"generics":{
        "regions":[],"types":[{"Literal":"Bool"}],"const_generics":[],"trait_refs":[]
    }}});
    projection_types(&mut document, vec![option_declaration(0)]);
    let function = &mut document["translated"]["fun_decls"][2];
    function["body"]["Structured"]["locals"]["locals"][42]["ty"] = option.clone();
    function["body"]["Structured"]["body"]["statements"] = json!([
        {"id":100,"kind":{"Switch":{"Match":[{"kind":{"Local":42},"ty":option},[
            [[0],{"statements":[{"id":101,"kind":"Return"}]}],
            [[1],{"statements":[{"id":102,"kind":"Return"}]}]
        ],null]}}}
    ]);
    document
}

fn call_fixture(opaque: bool) -> (Value, usize) {
    let mut document = projection_fixture();
    let boolean = json!({"Literal":"Bool"});
    let target = if opaque { 6 } else { 3 };
    if opaque {
        let mut declaration = document["translated"]["fun_decls"][3].clone();
        declaration["def_id"] = json!(6);
        declaration["item_meta"]["name"] = json!([{"Ident":["opaque",0]}]);
        declaration["body"] = json!("Opaque");
        document["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .push(declaration);
    } else {
        document["translated"]["fun_decls"][target]["body"]["Structured"]["locals"]["arg_count"] =
            json!(1);
    }
    document["translated"]["fun_decls"][target]["signature"]["inputs"] = json!([boolean]);
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] = json!([
        {"id":70,"kind":{"Call":{"call":{
            "func":{"Regular":call_pointer(target,&[])},
            "args":[{"Copy":{"kind":{"Local":42},"ty":boolean}}],
            "dest":{"kind":{"Local":0},"ty":boolean}
        },"on_unwind":{"statements":[]}}}},
        {"id":71,"kind":"Return"}
    ]);
    (document, target)
}

#[test]
fn parses_whitespace_and_consumes_the_complete_document() {
    assert_eq!(encoding::parse(" \n {\"a\":1} \t").unwrap(), json!({"a":1}));
    for input in ["{} {}", "{} false", "{} trailing"] {
        assert_eq!(
            encoding::parse(input).unwrap_err().reason(),
            Reason::Encoding
        );
    }
}

#[test]
fn serialization_cannot_turn_an_object_into_a_numeric_identifier() {
    let input = r#"{"$serde_json::private::Number":"0"}"#;
    let value = encoding::parse(input);
    assert!(value.is_err() || value.unwrap().is_object());
}

#[test]
fn rejects_duplicate_raw_keys_even_when_values_agree() {
    for input in [
        "{\"has_errors\":true,\"has_errors\":false}",
        "{\"nested\":[{\"id\":1,\"id\":1}]}",
        "{\"a\":0,\"\\u0061\":0}",
    ] {
        assert!(
            encoding::parse(input)
                .unwrap_err()
                .detail()
                .contains("duplicate JSON key")
        );
    }
    let key = serde_json::to_string(&"SENSITIVE\nforged diagnostic\n".repeat(1024)).unwrap();
    let error = encoding::parse(&format!("{{{key}:0,{key}:0}}"))
        .expect_err("duplicate input contents must be refused without disclosure");
    assert_eq!(error.reason(), Reason::Encoding);
    assert!(
        error
            .detail()
            .starts_with("duplicate JSON key at line 1 column ")
    );
    assert!(!error.detail().contains("SENSITIVE"));
    assert!(!error.detail().contains('\n'));
    assert!(error.detail().len() < 128);
}

#[test]
fn unsupported_operation_diagnostics_do_not_echo_input_tags() {
    let tag = "SENSITIVE\nforged diagnostic\n".repeat(4096);
    let block = json!({"statements":[{"id":42,"kind":{tag:null}}]});
    let mut document = projection_fixture();
    let source = "x";
    document["translated"]["files"] = json!([
        {"id":0,"name":{"Local":SOURCE_PATH},"contents":source}
    ]);
    document["translated"]["fun_decls"][0]["item_meta"]["is_local"] = json!(true);
    document["translated"]["fun_decls"][0]["item_meta"]["span"] = json!({
        "generated_from_span":null,"data":{
            "file_id":0,"beg":{"line":1,"col":0},"end":{"line":1,"col":1}
        }
    });
    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = block.clone();
    let mut krate = input::Crate::new(&document, source).unwrap();
    let error = krate.census_all().unwrap_err();
    assert_eq!(error.reason(), Reason::Operation);
    assert_eq!(error.detail(), "unreviewed helper statement");
    assert_eq!(error.function(), Some(RUN));
    assert_eq!(error.statement(), Some(42));

    let mut krate = input::Crate::new(&document, source).unwrap();
    let error = krate.cleanup(&block, 0).unwrap_err();
    assert_eq!(error.reason(), Reason::Operation);
    assert_eq!(error.detail(), "unreviewed cleanup operation");
    assert_eq!(error.statement(), Some(42));

    let mut krate = input::Crate::new(&document, source).unwrap();
    let error = reflection::project(&mut krate).err().unwrap();
    assert_eq!(error.reason(), Reason::Operation);
    assert_eq!(error.detail(), "unreviewed reflected statement");
    assert_eq!(error.function(), Some(RUN));
    assert_eq!(error.statement(), Some(42));
}

#[test]
fn input_bound_is_inclusive_and_distinct_from_the_general_llbc_cap() {
    let mut input = String::from("{}");
    input.extend(std::iter::repeat_n(' ', MAX_LLBC_BYTES - 2));
    assert_eq!(encoding::parse(&input).unwrap(), json!({}));
    input.push(' ');
    assert_eq!(encoding::parse(&input).unwrap_err().reason(), Reason::Limit);
}

#[test]
fn nested_encoding_is_bounded_before_structural_traversal() {
    let input = format!(
        "{}0{}",
        "[".repeat(MAX_DEPTH + 1),
        "]".repeat(MAX_DEPTH + 1)
    );
    assert!(
        encoding::parse(&input)
            .unwrap_err()
            .detail()
            .contains("depth bound")
    );
}

#[test]
fn rejects_duplicate_dangling_and_cyclic_interned_nodes() {
    for extra in [
        json!([{"HashConsedValue":[7,{}]},{"HashConsedValue":[7,{}]}]),
        json!({"Deduplicated":7}),
        json!({"HashConsedValue":[7,{}],"extra":true}),
    ] {
        let mut document = empty_crate();
        document["extra"] = extra;
        assert!(input::Crate::new(&document, "").is_err());
    }
    let mut document = empty_crate();
    document["extra"] = json!({"HashConsedValue":[7,{"Deduplicated":7}]});
    let krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        krate.resolve(&document["extra"]).unwrap_err().detail(),
        "cyclic interned value"
    );
}

#[test]
fn rejects_misindexed_and_duplicate_declarations() {
    for declarations in [json!([{"def_id":1}]), json!([{"def_id":0},{"def_id":0}])] {
        let mut document = empty_crate();
        document["translated"]["type_decls"] = declarations;
        assert!(input::Crate::new(&document, "").is_err());
    }
}

#[test]
fn projector_preserves_instructions_without_running_the_frame_normalizer() {
    // These synthetic bodies have no return value or reviewed frame paths;
    // projection is still available privately to distinguishing kernel controls.
    let mut document = projection_fixture();
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] = json!([
        {"id":7,"kind":{"StorageDead":42}}, {"id":8,"kind":"Return"}
    ]);
    let mut krate = input::Crate::new(&document, "").unwrap();
    let rendered = reflection::project(&mut krate)
        .unwrap()
        .render(&source_hash(""))
        .unwrap();
    assert!(rendered.contains("def choose : Code :=\n  .storage 42 false <|\n  .ret"));
    assert_eq!(rendered.matches(" : Code :=").count(), 6);
    assert!(!rendered.contains("bodyPaths"));
    assert!(!rendered.ends_with('\n'));
}

#[test]
fn projector_refuses_statements_after_return() {
    let mut document = projection_fixture();
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] = json!([
        {"id":7,"kind":"Return"}, {"id":8,"kind":{"StorageDead":42}}
    ]);
    let mut krate = input::Crate::new(&document, "").unwrap();
    let error = reflection::project(&mut krate).err().unwrap();
    assert_eq!(error.detail(), "statements after reflected return");
    assert_eq!(error.function(), Some(CHOOSE));
    assert_eq!(error.statement(), Some(7));
}

#[test]
fn source_digest_uses_exact_utf8_bytes() {
    assert_eq!(
        source_hash("abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_ne!(source_hash("abc"), source_hash("abc\n"));
}

#[test]
fn symbol_depth_is_carried_through_nominal_impl_type_names() {
    let mut document = empty_crate();
    let ty = json!({"Adt":{"id":{"Adt":0},"generics":{"types":[],"const_generics":[],"trait_refs":[],"regions":[]}}});
    document["translated"]["type_decls"] = json!([
        {"def_id":0,"item_meta":{"name":[{"Impl":{"Ty":{"skip_binder":ty}}}]}}
    ]);
    assert_eq!(
        input::Crate::new(&document, "").err().unwrap().reason(),
        Reason::Limit
    );
}

#[test]
fn shared_type_expansion_has_a_budget_independent_of_serialized_size() {
    let mut document = empty_crate();
    let mut nodes = vec![json!({"HashConsedValue":[0,{"Literal":"Bool"}]})];
    for id in 1..22 {
        nodes.push(
            json!({"HashConsedValue":[id,{"Adt":{"id":"Tuple","generics":{
                "types":[{"Deduplicated":id-1},{"Deduplicated":id-1}],
                "const_generics":[],"trait_refs":[],"regions":[]
            }}}]}),
        );
    }
    document["extra"] = json!(nodes);
    let krate = input::Crate::new(&document, "").unwrap();
    let error = krate.type_key(&json!({"Deduplicated":21})).unwrap_err();
    assert_eq!(error.reason(), Reason::Limit);
    assert_eq!(error.detail(), "frame type expansion bound exceeded");
}

#[test]
fn acyclic_shared_nominal_names_have_a_cumulative_traversal_budget() {
    let mut document = empty_crate();
    let adt = |id| json!({"Adt":{"id":{"Adt":id},"generics":{"types":[],"const_generics":[],"trait_refs":[],"regions":[]}}});
    let mut declarations = vec![json!({"def_id":0,"item_meta":{"name":[{"Ident":["leaf",0]}]}})];
    for id in 1..31 {
        let component = json!({"Impl":{"Ty":{"skip_binder":adt(id-1)}}});
        declarations.push(json!({"def_id":id,"item_meta":{"name":[component.clone(),component]}}));
    }
    document["translated"]["type_decls"] = json!(declarations);
    document["translated"]["fun_decls"] = json!([
        {"def_id":0,"item_meta":{"name":[{"Impl":{"Ty":{"skip_binder":adt(30)}}},{"Ident":["unused",0]}]}}
    ]);
    let error = input::Crate::new(&document, "").err().unwrap();
    assert_eq!(error.reason(), Reason::Limit);
    assert_eq!(error.detail(), "nominal traversal bound exceeded");
}

#[test]
fn repeated_large_projected_field_labels_are_bounded_before_retention() {
    let mut document = projection_fixture();
    let boolean = json!({"Literal":"Bool"});
    let choice = json!({"Adt":{"id":{"Adt":0},"generics":{"types":[],"const_generics":[],"trait_refs":[],"regions":[]}}});
    projection_types(
        &mut document,
        vec![json!(
            {"def_id":0,"item_meta":{"name":[{"Ident":["UninterpretedCarrier",0]}]},"kind":{"Struct":[{"name":"x".repeat(4*1024*1024),"ty":boolean}]}}
        )],
    );
    document["translated"]["fun_decls"][2]["signature"]["inputs"] = json!([choice]);
    document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"] = json!({
        "arg_count":1,"locals":[{"index":0,"ty":boolean},{"index":1,"ty":choice},{"index":2,"ty":boolean}]
    });
    let source = json!({"kind":{"Projection":[{"kind":{"Local":1},"ty":choice},{"Field":[{"Adt":[0,null]},0]}]},"ty":boolean});
    let destination = json!({"kind":{"Local":2},"ty":boolean});
    let mut statements: Vec<_> = (0..1000)
        .map(|id| json!({"id":id,"kind":{"Assign":[destination,{"Use":[{"Copy":source},"Yes"]}]}}))
        .collect();
    statements.push(json!({"id":1000,"kind":"Return"}));
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] =
        json!(statements);
    let raw = serde_json::to_string(&document).unwrap();
    assert!(raw.len() < MAX_LLBC_BYTES);
    let document = encoding::parse(&raw).unwrap();
    let mut krate = input::Crate::new(&document, "").unwrap();
    let error = reflection::project(&mut krate).err().unwrap();
    assert_eq!(error.reason(), Reason::Limit);
    assert_eq!(error.detail(), "nominal output byte bound exceeded");
    assert_eq!(error.function(), Some(CHOOSE));
}

#[test]
fn bounded_json_stops_before_allocating_an_escaped_literal_past_its_limit() {
    let value = "\0".repeat(1024);
    let error = encoding::bounded_json(&value, false, 1024).unwrap_err();
    assert_eq!(error.reason(), Reason::Limit);
    assert!(error.detail().contains("JSON output byte bound exceeded"));
}

#[test]
fn nominal_ids_and_used_name_bindings_cannot_be_aliased() {
    let adt = |id| {
        json!({"Adt":{"id":{"Adt":id},"generics":{
            "types":[],"const_generics":[],"trait_refs":[],"regions":[]
        }}})
    };
    let declaration = |id, name| json!({"def_id":id,"item_meta":{"name":[{"Ident":[name,0]}]}});
    let mut document = empty_crate();
    document["translated"]["type_decls"] = json!([
        declaration(0, "selected"), declaration(1, "unused"), declaration(2, "unused"),
        {"def_id":3,"item_meta":{"name":[{"Ident":["generated",1]}]}}
    ]);
    let krate = input::Crate::new(&document, "").unwrap();
    let selected = krate.type_key(&adt(0)).unwrap();
    assert!(matches!(&selected, input::Ty::Adt { id: 0, .. }));
    let mut changed_id = selected.clone();
    let input::Ty::Adt { id, .. } = &mut changed_id else {
        panic!("missing nominal ID")
    };
    *id = 1;
    assert_ne!(selected, changed_id);
    assert_eq!(krate.canonical_type("selected").unwrap(), selected);
    for operation in [krate.type_key(&adt(1)), krate.canonical_type("unused")] {
        let error = operation.unwrap_err();
        assert_eq!(error.reason(), Reason::Declaration);
        assert_eq!(error.detail(), "duplicate nominal type name");
    }
    assert_eq!(
        krate.type_key(&adt(3)).unwrap_err().detail(),
        "disambiguated symbol"
    );
}

#[test]
fn helper_declarations_bind_signatures_and_every_projected_local() {
    let boolean = json!({"Literal":"Bool"});
    let usize = json!({"Literal":{"Integer":"Usize"}});
    for (id, name) in [(2, CHOOSE), (3, INDEX), (4, SELECT), (5, SELECTION)] {
        let mut baseline = projection_fixture();
        let function = &mut baseline["translated"]["fun_decls"][id];
        function["signature"]["inputs"] = json!([boolean]);
        function["body"]["Structured"]["locals"]["arg_count"] = json!(1);
        function["body"]["Structured"]["body"]["statements"] = json!([
            {"id":7,"kind":{"Assign":[{"kind":{"Local":0},"ty":boolean},
                {"Use":[{"Copy":{"kind":{"Local":42},"ty":boolean}},"Yes"]}]}},
            {"id":8,"kind":"Return"}
        ]);
        let mut krate = input::Crate::new(&baseline, "").unwrap();
        assert!(reflection::project(&mut krate).is_ok());
        for (case, reason, detail) in [
            (
                0,
                Reason::Declaration,
                "local argument count differs from signature",
            ),
            (1, Reason::Type, "argument local types differ"),
            (2, Reason::Type, "return local type differs"),
            (
                3,
                Reason::Declaration,
                "local declaration indices are not contiguous",
            ),
            (
                4,
                Reason::Place,
                "local place type differs from its declaration",
            ),
            (
                5,
                Reason::Declaration,
                "storage operation on undeclared local",
            ),
            (6, Reason::Place, "undeclared local"),
        ] {
            let mut document = baseline.clone();
            let function = &mut document["translated"]["fun_decls"][id];
            let locals = &mut function["body"]["Structured"]["locals"];
            match case {
                0 => locals["arg_count"] = json!(2),
                1 => locals["locals"][1]["ty"] = usize.clone(),
                2 => locals["locals"][0]["ty"] = usize.clone(),
                3 => locals["locals"][42]["index"] = json!(43),
                4 => locals["locals"][42]["ty"] = usize.clone(),
                5 => {
                    function["body"]["Structured"]["body"]["statements"][0] =
                        json!({"id":7,"kind":{"StorageDead":1000}})
                }
                6 => {
                    function["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"][1]["Use"]
                        [0]["Copy"]["kind"]["Local"] = json!(1000)
                }
                _ => unreachable!(),
            }
            let mut krate = input::Crate::new(&document, "").unwrap();
            let error = reflection::project(&mut krate).err().unwrap();
            assert_eq!(error.reason(), reason, "{name} case {case}");
            assert_eq!(error.detail(), detail, "{name} case {case}");
            assert_eq!(error.function(), Some(name));
        }
        let tuple = json!({"Adt":{"id":"Tuple","generics":{
            "regions":[],"types":[boolean,boolean],"const_generics":[],"trait_refs":[]
        }}});
        let function = &mut baseline["translated"]["fun_decls"][id];
        function["body"]["Structured"]["locals"]["locals"][42]["ty"] = tuple.clone();
        function["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"][1]["Use"][0] = json!({"Copy":{"kind":{"Projection":[{"kind":{"Local":42},"ty":tuple},
                {"Field":[{"Tuple":2},0]}]},"ty":boolean}});
        let mut krate = input::Crate::new(&baseline, "").unwrap();
        assert!(reflection::project(&mut krate).is_ok());
        for owner in [json!({"Tuple":2,"Adt":[0,null]}), json!({}), json!([])] {
            let mut document = baseline.clone();
            document["translated"]["fun_decls"][id]["body"]["Structured"]["body"]["statements"]
                [0]["kind"]["Assign"][1]["Use"][0]["Copy"]["kind"]["Projection"][1]["Field"][0] =
                owner;
            let mut krate = input::Crate::new(&document, "").unwrap();
            let error = reflection::project(&mut krate).err().unwrap();
            assert_eq!(error.reason(), Reason::Encoding);
            assert_eq!(error.detail(), "expected one LLBC variant");
            assert_eq!(error.function(), Some(name));
            assert_eq!(error.statement(), Some(7));
        }
    }
    check_duplicate_field_projections();
}

fn check_duplicate_field_projections() {
    let mut baseline = interpreted_layout_fixture();
    let choice = baseline["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"]
        [7]["ty"]
        .clone();
    let request = baseline["translated"]["type_decls"][1]["kind"]["Struct"][1]["ty"].clone();
    let projection = json!({"kind":{"Projection":[{"kind":{"Local":7},"ty":choice},
        {"Field":[{"Adt":[1,null]},1]}]},"ty":request});
    let function = &mut baseline["translated"]["fun_decls"][2];
    function["signature"]["output"] = request.clone();
    function["body"]["Structured"]["locals"]["locals"][0]["ty"] = request.clone();
    function["body"]["Structured"]["body"]["statements"] = json!([
        {"id":140,"kind":{"Assign":[{"kind":{"Local":0},"ty":request},
            {"Use":[{"Copy":projection},"Yes"]}]}},
        {"id":141,"kind":"Return"}
    ]);
    let mut krate = input::Crate::new(&baseline, "").unwrap();
    assert!(reflection::project(&mut krate).is_ok());
    for redirected in [false, true] {
        let mut document = baseline.clone();
        let duplicate = document["translated"]["type_decls"][1]["kind"]["Struct"][1].clone();
        document["translated"]["type_decls"][1]["kind"]["Struct"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
        let mut place = projection.clone();
        if redirected {
            place["kind"]["Projection"][1]["Field"][1] = json!(2);
        }
        document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]["kind"]
            ["Assign"][1]["Use"][0]["Copy"] = place.clone();
        let mut krate = input::Crate::new(&document, "").unwrap();
        let locals = krate.local_types(krate.function(CHOOSE).unwrap()).unwrap();
        for fragment in [input::Fragment::Frame, input::Fragment::Reflection] {
            let error = krate
                .operand_type(&json!({"Copy":place}), &locals, fragment)
                .unwrap_err();
            assert_eq!(error.reason(), Reason::Place);
            assert_eq!(error.detail(), "duplicate struct field name");
        }
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Place);
        assert_eq!(error.detail(), "duplicate struct field name");
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(140));
    }
    let mut unconsumed = interpreted_layout_fixture();
    let duplicate = unconsumed["translated"]["type_decls"][1]["kind"]["Struct"][1].clone();
    unconsumed["translated"]["type_decls"][1]["kind"]["Struct"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    let mut krate = input::Crate::new(&unconsumed, "").unwrap();
    assert!(
        reflection::project(&mut krate).is_ok(),
        "unconsumed Choice fields remain outside projection validation"
    );
}

#[test]
fn primitive_census_rejects_excess_and_unexpected_calls_before_span_work() {
    let first = "owner.execute(request, commit)";
    let second = "owner.execute(request, next_commit)";
    let padding = " ".repeat(1024 * 1024);
    let source = format!("{padding}{first};{second}");
    let span = |start, end| {
        json!({"generated_from_span":null,"data":{
            "file_id":0,"beg":{"line":1,"col":start},"end":{"line":1,"col":end}
        }})
    };
    let call = |id, target, span| {
        json!({"id":id,"span":span,"kind":{"Call":{
            "call":{"func":{"Regular":{"kind":{"Fun":{"Regular":target}},
                "generics":{"types":[],"const_generics":[],"trait_refs":[],"regions":[]}}}},
            "on_unwind":{"statements":[]}
        }}})
    };
    let mut document = projection_fixture();
    document["translated"]["files"] = json!([
        {"id":0,"name":{"Local":SOURCE_PATH},"contents":source}
    ]);
    for function in document["translated"]["fun_decls"].as_array_mut().unwrap() {
        function["item_meta"]["is_local"] = json!(true);
        function["item_meta"]["span"] = span(0, 0);
    }
    let declarations = document["translated"]["type_decls"].as_array_mut().unwrap();
    let execution_id = declarations.len();
    declarations.push(nominal_declaration(
        execution_id,
        "minerva::metis::petri::fusion::Execution",
    ));
    document["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "def_id":6,"item_meta":{"name":inherent_path(EXECUTE, execution_id)},"body":"Opaque"
        }));
    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"] =
        json!([call(0, 1, json!(null))]);
    document["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"] = json!([
        {"id":1,"kind":{"Switch":{"If":[null,
            {"statements":[call(2,6,span(padding.len(),padding.len()+first.len())),
                call(3,6,span(padding.len()+first.len()+1,source.len()))]},
            {"statements":[call(4,6,json!(null))]}
        ]}}}
    ]);
    let mut krate = input::Crate::new(&document, &source).unwrap();
    let error = krate.census_all().unwrap_err();
    assert_eq!(error.reason(), Reason::Call);
    assert_eq!(
        error.detail(),
        format!("direct call census differs: {BODY}")
    );
    assert_eq!(error.statement(), Some(4));

    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"] =
        json!([call(5, 6, json!(null))]);
    let mut krate = input::Crate::new(&document, &source).unwrap();
    let error = krate.census_all().unwrap_err();
    assert_eq!(error.reason(), Reason::Call);
    assert_eq!(error.detail(), format!("direct call census differs: {RUN}"));
    assert_eq!(error.statement(), Some(5));
}

#[test]
fn projected_local_and_opaque_calls_bind_arguments_results_and_signature_flags() {
    let usize = json!({"Literal":{"UInt":"Usize"}});
    for opaque in [false, true] {
        let (baseline, target) = call_fixture(opaque);
        let mut krate = input::Crate::new(&baseline, "").unwrap();
        let profile = reflection::project(&mut krate)
            .unwrap()
            .render(&source_hash(""))
            .unwrap();
        assert!(profile.contains(".call "));
        for (case, reason, detail) in [
            (0, Reason::Type, "call argument types differ"),
            (
                1,
                Reason::Type,
                "assignment or call result type differs from destination",
            ),
            (2, Reason::Declaration, "unsafe call signature"),
            (3, Reason::Declaration, "unsupported call signature"),
            (4, Reason::Declaration, "unsupported call signature"),
        ] {
            let mut document = baseline.clone();
            let signature = &mut document["translated"]["fun_decls"][target]["signature"];
            match case {
                0 => signature["inputs"] = json!([usize]),
                1 => signature["output"] = usize.clone(),
                2 => signature["is_unsafe"] = json!(true),
                3 => signature["abi"] = json!("C"),
                4 => signature["is_variadic"] = json!(true),
                _ => unreachable!(),
            }
            let mut krate = input::Crate::new(&document, "").unwrap();
            let error = reflection::project(&mut krate).err().unwrap();
            assert_eq!(error.reason(), reason, "opaque={opaque}, case={case}");
            assert_eq!(error.detail(), detail);
            assert_eq!(error.function(), Some(CHOOSE));
            assert_eq!(error.statement(), Some(70));
        }
    }
}

#[test]
fn call_generics_are_instantiated_and_even_unused_arguments_have_declared_arity() {
    let (mut document, target) = call_fixture(true);
    let boolean = json!({"Literal":"Bool"});
    let bool_ty = input::Ty::Literal(json!("Bool"));
    let usize_ty = input::Ty::Literal(json!({"UInt":"Usize"}));
    document["translated"]["fun_decls"][target]["generics"]["types"] =
        json!([{"index":0,"name":"T"}]);
    document["translated"]["fun_decls"][target]["signature"]["inputs"] =
        json!([{"TypeVar":{"Free":0}}]);
    document["translated"]["fun_decls"][target]["signature"]["output"] =
        json!({"TypeVar":{"Free":0}});
    let pointer = call_pointer(target, std::slice::from_ref(&boolean));
    let krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&bool_ty), &bool_ty)
            .unwrap()
            .1,
        bool_ty
    );
    assert_eq!(
        krate
            .call_contract(&pointer, &[usize_ty], &bool_ty)
            .unwrap_err()
            .detail(),
        "call argument types differ"
    );
    for supplied in [vec![], vec![boolean.clone(), boolean.clone()]] {
        let error = krate
            .call_contract(
                &call_pointer(target, &supplied),
                std::slice::from_ref(&bool_ty),
                &bool_ty,
            )
            .unwrap_err();
        assert_eq!(error.reason(), Reason::Call);
        assert_eq!(error.detail(), "call type argument arity differs");
    }
    // A declared but unused parameter still binds exactly one supplied type.
    document["translated"]["fun_decls"][target]["signature"]["inputs"] = json!([boolean]);
    document["translated"]["fun_decls"][target]["signature"]["output"] = boolean.clone();
    let krate = input::Crate::new(&document, "").unwrap();
    assert!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&bool_ty), &bool_ty)
            .is_ok()
    );
    assert_eq!(
        krate
            .call_contract(
                &call_pointer(target, &[]),
                std::slice::from_ref(&bool_ty),
                &bool_ty
            )
            .unwrap_err()
            .detail(),
        "call type argument arity differs"
    );
    document["translated"]["fun_decls"][target]["generics"]["types"] = json!([]);
    let krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&bool_ty), &bool_ty)
            .unwrap_err()
            .detail(),
        "call type argument arity differs"
    );
    for key in ["const_generics", "trait_clauses", "trait_type_constraints"] {
        let mut mutant = document.clone();
        mutant["translated"]["fun_decls"][target]["generics"][key] = json!([{}]);
        let krate = input::Crate::new(&mutant, "").unwrap();
        assert_eq!(
            krate
                .call_contract(
                    &call_pointer(target, &[]),
                    std::slice::from_ref(&bool_ty),
                    &bool_ty
                )
                .unwrap_err()
                .detail(),
            "unreviewed call generic constraints"
        );
    }
    document["translated"]["fun_decls"][target]["generics"]["types"] =
        json!([{"index":1,"name":"T"}]);
    let krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&bool_ty), &bool_ty)
            .unwrap_err()
            .detail(),
        "call type parameter indices are not contiguous"
    );
}

#[test]
fn supplied_nominal_arguments_bind_declaration_identity_arity_and_constraints() {
    let (mut document, target) = call_fixture(true);
    let boolean = json!({"Literal":"Bool"});
    let generics = document["translated"]["fun_decls"][target]["generics"].clone();
    projection_types(
        &mut document,
        vec![json!(
            {"def_id":0,"item_meta":{"name":[{"Ident":["nominal",0]}]},"generics":generics}
        )],
    );
    document["translated"]["type_decls"][0]["generics"]["types"] = json!([{"index":0,"name":"T"}]);
    document["translated"]["fun_decls"][target]["generics"]["types"] =
        json!([{"index":0,"name":"T"}]);
    document["translated"]["fun_decls"][target]["signature"]["inputs"] =
        json!([{"TypeVar":{"Free":0}}]);
    document["translated"]["fun_decls"][target]["signature"]["output"] =
        json!({"TypeVar":{"Free":0}});
    let adt = |types: &[Value]| {
        json!({"Adt":{"id":{"Adt":0},"generics":{
            "regions":[],"types":types,"const_generics":[],"trait_refs":[]
        }}})
    };
    let supplied = adt(std::slice::from_ref(&boolean));
    let pointer = call_pointer(target, std::slice::from_ref(&supplied));
    let krate = input::Crate::new(&document, "").unwrap();
    let ty = krate.type_key(&supplied).unwrap();
    assert!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&ty), &ty)
            .is_ok()
    );
    let malformed = adt(&[]);
    let malformed_ty = krate.type_key(&malformed).unwrap();
    assert_eq!(
        krate
            .call_contract(
                &call_pointer(target, &[malformed]),
                std::slice::from_ref(&malformed_ty),
                &malformed_ty
            )
            .unwrap_err()
            .detail(),
        "call nominal type argument arity differs"
    );
    let mut false_identity = ty.clone();
    let input::Ty::Adt { id, .. } = &mut false_identity else {
        panic!("missing nominal type")
    };
    *id = 1;
    assert_eq!(
        krate
            .call_contract(&pointer, &[false_identity], &ty)
            .unwrap_err()
            .detail(),
        "call nominal type identity differs"
    );
    for key in ["const_generics", "trait_clauses", "trait_type_constraints"] {
        let mut mutant = document.clone();
        mutant["translated"]["type_decls"][0]["generics"][key] = json!([{}]);
        let krate = input::Crate::new(&mutant, "").unwrap();
        assert_eq!(
            krate
                .call_contract(&pointer, std::slice::from_ref(&ty), &ty)
                .unwrap_err()
                .detail(),
            "unreviewed call nominal constraints"
        );
    }
    document["translated"]["type_decls"][0]
        .as_object_mut()
        .unwrap()
        .remove("generics");
    let krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        krate
            .call_contract(&pointer, std::slice::from_ref(&ty), &ty)
            .unwrap_err()
            .reason(),
        Reason::Encoding
    );
}

#[test]
fn zero_call_projected_roots_keep_safe_nongeneric_signature_contracts() {
    for (id, name) in [RUN, BODY, CHOOSE, INDEX, SELECT, SELECTION]
        .iter()
        .enumerate()
    {
        for case in 0..4 {
            let mut document = projection_fixture();
            let function = &mut document["translated"]["fun_decls"][id];
            match case {
                0 => function["signature"]["is_unsafe"] = json!(true),
                1 => function["signature"]["abi"] = json!("C"),
                2 => function["signature"]["is_variadic"] = json!(true),
                3 => function["generics"]["types"] = json!([{"index":0,"name":"unused"}]),
                _ => unreachable!(),
            }
            let mut krate = input::Crate::new(&document, "").unwrap();
            let error = reflection::project(&mut krate).err().unwrap();
            assert_eq!(error.reason(), Reason::Declaration);
            assert_eq!(error.function(), Some(*name));
            assert_eq!(error.statement(), None);
            assert_eq!(
                error.detail(),
                match case {
                    0 if id < 2 => "unsafe client root",
                    0 => "unsafe call signature",
                    1 | 2 if id < 2 => "client ABI drift",
                    1 | 2 => "unsupported call signature",
                    3 => "generic projected root",
                    _ => unreachable!(),
                }
            );
        }
    }
}

#[test]
fn reflected_constants_have_the_reviewed_unsigned_literal_type() {
    let (mut document, target) = call_fixture(true);
    let usize = json!({"Literal":{"UInt":"Usize"}});
    document["translated"]["fun_decls"][target]["signature"]["inputs"] = json!([usize]);
    let mut constant =
        json!({"Const":{"kind":{"Literal":{"Scalar":{"Unsigned":["Usize","0"]}}},"ty":usize}});
    for scalar in ["0", "1"] {
        constant["Const"]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = json!(scalar);
        document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]["kind"]
            ["Call"]["call"]["args"] = json!([constant]);
        let mut krate = input::Crate::new(&document, "").unwrap();
        assert!(reflection::project(&mut krate).is_ok());
    }
    let valid_constant = constant.clone();
    for (path, alternative) in [
        ("/Const/kind", json!({"Adt":[null,[]]})),
        ("/Const/kind/Literal", json!({"Bool":false})),
        (
            "/Const/kind/Literal/Scalar",
            json!({"Signed":["Isize","0"]}),
        ),
    ] {
        for ambiguous in [true, false] {
            let mut mutant = valid_constant.clone();
            let selected = mutant.pointer_mut(path).unwrap();
            if ambiguous {
                selected
                    .as_object_mut()
                    .unwrap()
                    .extend(alternative.as_object().unwrap().clone());
            } else {
                *selected = alternative.clone();
            }
            document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]
                ["kind"]["Call"]["call"]["args"] = json!([mutant]);
            let mut krate = input::Crate::new(&document, "").unwrap();
            let error = reflection::project(&mut krate).err().unwrap();
            assert_eq!(
                error.reason(),
                if ambiguous {
                    Reason::Encoding
                } else {
                    Reason::Operation
                }
            );
            assert_eq!(
                error.detail(),
                if ambiguous {
                    "expected one LLBC variant"
                } else {
                    "unreviewed reflected constant"
                }
            );
            assert_eq!(error.function(), Some(CHOOSE));
            assert_eq!(error.statement(), Some(70));
        }
    }
    for ty in [json!({"Literal":"Bool"}), json!({"Literal":{"UInt":"U64"}})] {
        constant["Const"]["ty"] = ty;
        document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]["kind"]
            ["Call"]["call"]["args"] = json!([constant]);
        let mut krate = input::Crate::new(&document, "").unwrap();
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Type);
        assert_eq!(error.detail(), "reflected constant type differs");
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(70));
    }
}

#[test]
fn coherent_call_result_retyping_still_checks_the_aggregate_consumer() {
    let (mut document, target) = call_fixture(true);
    let boolean = json!({"Literal":"Bool"});
    let usize = json!({"Literal":{"UInt":"Usize"}});
    let adt = json!({"id":{"Adt":0},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}});
    let nominal = json!({"Adt":adt});
    let generics = document["translated"]["fun_decls"][target]["generics"].clone();
    projection_types(
        &mut document,
        vec![json!(
            {"def_id":0,"item_meta":{"name":[{"Ident":["pair",0]}]},
                "generics":generics,
                "kind":{"Struct":[{"name":"value","ty":boolean}]}}
        )],
    );
    let function = &mut document["translated"]["fun_decls"][2];
    function["signature"]["output"] = nominal.clone();
    function["body"]["Structured"]["locals"]["locals"][0]["ty"] = nominal.clone();
    function["body"]["Structured"]["body"]["statements"][0]["kind"]["Call"]["call"]["dest"]["kind"]
        ["Local"] = json!(2);
    function["body"]["Structured"]["body"]["statements"] .as_array_mut().unwrap().insert(1,
        json!({"id":72,"kind":{"Assign":[{"kind":{"Local":0},"ty":nominal},
            {"Aggregate":[{"Adt":[adt,null,null]},[{"Move":{"kind":{"Local":2},"ty":boolean}}]]}]}}));
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert!(reflection::project(&mut krate).is_ok());
    let valid_kind = document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][1]
        ["kind"]["Assign"][1]["Aggregate"][0].clone();
    let array = json!({"Array":[boolean,{"kind":{"Literal":{"Scalar":{"Unsigned":["Usize","1"]}}},"ty":usize}]});
    let locals = krate.local_types(krate.function(CHOOSE).unwrap()).unwrap();
    for form in ["Adt+Array", "Array", "empty", "array"] {
        let replacement = match form {
            "Adt+Array" => {
                let mut value = valid_kind.clone();
                value["Array"] = array["Array"].clone();
                value
            }
            "Array" => array.clone(),
            "empty" => json!({}),
            "array" => json!([]),
            _ => unreachable!(),
        };
        let mut mutant = document.clone();
        let rvalue = &mut mutant["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"]
            [1]["kind"]["Assign"][1];
        rvalue["Aggregate"][0] = replacement;
        for fragment in [input::Fragment::Frame, input::Fragment::Reflection] {
            let error = krate.rvalue_type(rvalue, &locals, fragment).unwrap_err();
            assert_eq!(
                error.reason(),
                if form == "Array" {
                    Reason::Operation
                } else {
                    Reason::Encoding
                }
            );
            assert_eq!(
                error.detail(),
                if form == "Array" {
                    "unreviewed aggregate kind"
                } else {
                    "expected one LLBC variant"
                }
            );
        }
        let mut mutant_krate = input::Crate::new(&mutant, "").unwrap();
        let error = reflection::project(&mut mutant_krate).err().unwrap();
        assert_eq!(
            error.reason(),
            if form == "Array" {
                Reason::Operation
            } else {
                Reason::Encoding
            }
        );
        assert_eq!(
            error.detail(),
            if form == "Array" {
                "unreviewed aggregate kind"
            } else {
                "expected one LLBC variant"
            }
        );
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(72));
    }
    for kind in [
        json!({"Struct":document["translated"]["type_decls"][0]["kind"]["Struct"],"Enum":[]}),
        json!({}),
        json!([]),
    ] {
        let mut mutant = document.clone();
        mutant["translated"]["type_decls"][0]["kind"] = kind;
        let mut mutant_krate = input::Crate::new(&mutant, "").unwrap();
        let rvalue = &mutant["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"]
            [1]["kind"]["Assign"][1];
        for fragment in [input::Fragment::Frame, input::Fragment::Reflection] {
            let error = mutant_krate
                .rvalue_type(rvalue, &locals, fragment)
                .unwrap_err();
            assert_eq!(error.reason(), Reason::Encoding);
            assert_eq!(error.detail(), "expected one LLBC variant");
        }
        let error = reflection::project(&mut mutant_krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Encoding);
        assert_eq!(error.detail(), "expected one LLBC variant");
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(72));
    }
    document["translated"]["fun_decls"][target]["signature"]["output"] = usize.clone();
    let function = &mut document["translated"]["fun_decls"][2];
    function["body"]["Structured"]["locals"]["locals"][2]["ty"] = usize.clone();
    function["body"]["Structured"]["body"]["statements"][0]["kind"]["Call"]["call"]["dest"]["ty"] =
        usize.clone();
    function["body"]["Structured"]["body"]["statements"][1]["kind"]["Assign"][1]["Aggregate"][1]
        [0]["Move"]["ty"] = usize;
    let mut krate = input::Crate::new(&document, "").unwrap();
    let error = reflection::project(&mut krate).err().unwrap();
    assert_eq!(error.reason(), Reason::Type);
    assert_eq!(error.detail(), "aggregate payload types differ");
    assert_eq!(error.function(), Some(CHOOSE));
    assert_eq!(error.statement(), Some(72));
    check_interpreted_constructor_layouts();
}

fn interpreted_layout_fixture() -> Value {
    let nominal = |id| {
        json!({"Adt":{"id":{"Adt":id},"generics":{
            "regions":[],"types":[],"const_generics":[],"trait_refs":[]
        }}})
    };
    let boolean = json!({"Literal":"Bool"});
    let usize = json!({"Literal":{"UInt":"Usize"}});
    let shared = json!({"Ref":["Erased",nominal(0),"Shared"]});
    let field = |name: &str, ty: Value| json!({"name":name,"ty":ty});
    let mut declarations: Vec<_> = [
        "vave::petri::Prepared",
        "vave::petri::Choice",
        "vave::petri::Selection",
        "vave::petri::Report",
        "vave::petri::State",
        "minerva::metis::petri::fusion::Request",
        "minerva::metis::petri::fusion::Record",
        "vav::vector::CapturedView",
    ]
    .iter()
    .enumerate()
    .map(|(id, name)| nominal_declaration(id, name))
    .collect();
    declarations[0]["kind"] = json!({"Struct":[field("source",nominal(7)),field("first_index",usize.clone()),field("first",nominal(1)),field("then",nominal(1))]});
    declarations[1]["kind"] =
        json!({"Struct":[field("when_false",nominal(5)),field("when_true",nominal(5))]});
    declarations[2]["kind"] =
        json!({"Struct":[field("index",usize),field("value",boolean.clone())]});
    declarations[3]["kind"] = json!({"Struct":[field("source",shared.clone()),field("commit",boolean.clone()),field("next_commit",boolean.clone()),field("state",nominal(4))]});
    declarations[4]["kind"] = json!({"Enum":[
        {"id":0,"name":"NotSelected","fields":[]},
        {"id":1,"name":"Stopped","fields":[field("selection",nominal(2)),field("first",nominal(6))]},
        {"id":2,"name":"SelectionRefused","fields":[field("selection",nominal(2)),field("first",nominal(6)),field("index",json!({"Literal":{"UInt":"Usize"}}))]},
        {"id":3,"name":"Continued","fields":[field("selection",nominal(2)),field("first",nominal(6)),field("next",nominal(2)),field("tail",nominal(6))]}
    ]});
    for declaration in &mut declarations[5..] {
        declaration["kind"] = json!("Opaque");
    }
    let mut document = projection_fixture();
    projection_types(&mut document, declarations);
    let function = &mut document["translated"]["fun_decls"][2];
    let report = nominal(3);
    function["signature"]["output"] = report.clone();
    for (index, ty) in [
        (0, report.clone()),
        (1, shared.clone()),
        (4, nominal(4)),
        (5, nominal(2)),
        (6, nominal(6)),
        (7, nominal(1)),
        (8, json!({"Literal":{"UInt":"Usize"}})),
    ] {
        function["body"]["Structured"]["locals"]["locals"][index]["ty"] = ty;
    }
    let copy = |index, ty| json!({"Copy":{"kind":{"Local":index},"ty":ty}});
    function["body"]["Structured"]["body"]["statements"] = json!([
        {"id":130,"kind":{"Assign":[{"kind":{"Local":0},"ty":report},
            {"Aggregate":[{"Adt":[report["Adt"],null,null]},[copy(1,shared),copy(2,boolean.clone()),copy(3,boolean),copy(4,nominal(4))]]}]}},
        {"id":131,"kind":"Return"}
    ]);
    document
}

fn check_interpreted_constructor_layouts() {
    let baseline = interpreted_layout_fixture();
    let mut krate = input::Crate::new(&baseline, "").unwrap();
    assert!(reflection::project(&mut krate).is_ok());
    for case in [
        "Report swap",
        "Report unnamed",
        "Report generic",
        "Selection index Bool",
        "State selection/next",
        "State first/tail",
        "State duplicate Continued",
    ] {
        let mut document = baseline.clone();
        let (nominal_id, variant, payload, detail) = match case {
            "Report swap" => {
                document["translated"]["type_decls"][3]["kind"]["Struct"][1]["name"] =
                    json!("next_commit");
                document["translated"]["type_decls"][3]["kind"]["Struct"][2]["name"] =
                    json!("commit");
                (
                    3,
                    Value::Null,
                    vec![1, 2, 3, 4],
                    "interpreted field identities differ",
                )
            }
            "Report unnamed" => {
                document["translated"]["type_decls"][3]["kind"]["Struct"][1]["name"] = Value::Null;
                (
                    3,
                    Value::Null,
                    vec![1, 2, 3, 4],
                    "interpreted field identities differ",
                )
            }
            "Report generic" => {
                document["translated"]["type_decls"][3]["generics"]["types"] =
                    json!([{"index":0,"name":"T"}]);
                (
                    3,
                    Value::Null,
                    vec![1, 2, 3, 4],
                    "interpreted layout generic arity differs",
                )
            }
            "Selection index Bool" => {
                document["translated"]["type_decls"][2]["kind"]["Struct"][0]["ty"] =
                    json!({"Literal":"Bool"});
                document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"]
                    [8]["ty"] = json!({"Literal":"Bool"});
                (2, Value::Null, vec![8, 9], "interpreted field types differ")
            }
            "State duplicate Continued" => {
                let mut duplicate =
                    document["translated"]["type_decls"][4]["kind"]["Enum"][3].clone();
                duplicate["id"] = json!(4);
                document["translated"]["type_decls"][4]["kind"]["Enum"]
                    .as_array_mut()
                    .unwrap()
                    .push(duplicate);
                (4, json!(1), vec![5, 6], "state variant identities differ")
            }
            _ => {
                let (left, right) = if case == "State selection/next" {
                    (0, 2)
                } else {
                    (1, 3)
                };
                let fields =
                    &mut document["translated"]["type_decls"][4]["kind"]["Enum"][3]["fields"];
                let name = fields[left]["name"].clone();
                fields[left]["name"] = fields[right]["name"].clone();
                fields[right]["name"] = name;
                (
                    4,
                    json!(1),
                    vec![5, 6],
                    "interpreted field identities differ",
                )
            }
        };
        let nominal = json!({"Adt":{"id":{"Adt":nominal_id},"generics":{
            "regions":[],"types":if case == "Report generic" { vec![json!({"Literal":"Bool"})] } else { vec![] },"const_generics":[],"trait_refs":[]
        }}});
        let function = &mut document["translated"]["fun_decls"][2];
        function["signature"]["output"] = nominal.clone();
        function["body"]["Structured"]["locals"]["locals"][0]["ty"] = nominal.clone();
        let operands: Vec<_> = payload.into_iter().map(|index| json!({"Copy":{"kind":{"Local":index},"ty":function["body"]["Structured"]["locals"]["locals"][index]["ty"]}})).collect();
        let rvalue = json!({"Aggregate":[{"Adt":[nominal["Adt"],variant,null]},operands]});
        function["body"]["Structured"]["body"]["statements"][0]["kind"]["Assign"] =
            json!([{"kind":{"Local":0},"ty":nominal},rvalue]);
        let mut krate = input::Crate::new(&document, "").unwrap();
        let locals = krate.local_types(krate.function(CHOOSE).unwrap()).unwrap();
        for fragment in [input::Fragment::Frame, input::Fragment::Reflection] {
            let error = krate.rvalue_type(&rvalue, &locals, fragment).unwrap_err();
            assert_eq!(error.reason(), Reason::Type, "{case}");
            assert_eq!(error.detail(), detail, "{case}");
        }
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Type, "{case}");
        assert_eq!(error.detail(), detail, "{case}");
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(130));
    }
}

#[test]
fn reflected_equality_and_conditions_keep_the_reviewed_scalar_types() {
    let mut document = projection_fixture();
    let boolean = json!({"Literal":"Bool"});
    let usize = json!({"Literal":{"UInt":"Usize"}});
    let local = |index, ty: &Value| json!({"Copy":{"kind":{"Local":index},"ty":ty}});
    let function = &mut document["translated"]["fun_decls"][2];
    function["body"]["Structured"]["locals"]["locals"][41]["ty"] = usize.clone();
    function["body"]["Structured"]["locals"]["locals"][42]["ty"] = usize.clone();
    function["body"]["Structured"]["body"]["statements"] = json!([
        {"id":80,"kind":{"Assign":[{"kind":{"Local":0},"ty":boolean},
            {"BinaryOp":["Eq",local(41,&usize),local(42,&usize)]}]}},
        {"id":81,"kind":"Return"}
    ]);
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert!(reflection::project(&mut krate).is_ok());
    document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"][42]["ty"] =
        boolean.clone();
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]["kind"]
        ["Assign"][1]["BinaryOp"][2] = local(42, &boolean);
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        reflection::project(&mut krate).err().unwrap().detail(),
        "equality operand types differ"
    );
    let tuple = json!({"Adt":{"id":"Tuple","generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}});
    for index in [41, 42] {
        document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"][index]["ty"] =
            tuple.clone();
    }
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"][0]["kind"]
        ["Assign"][1]["BinaryOp"] = json!(["Eq", local(41, &tuple), local(42, &tuple)]);
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        reflection::project(&mut krate).err().unwrap().detail(),
        "unreviewed equality type"
    );
    for ty in [boolean, usize] {
        document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"][42]["ty"] =
            ty.clone();
        document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] = json!([
            {"id":82,"kind":{"Switch":{"If":[local(42,&ty),
                {"statements":[{"id":83,"kind":"Return"}]},
                {"statements":[{"id":84,"kind":"Return"}]}]}}}
        ]);
        let mut krate = input::Crate::new(&document, "").unwrap();
        let result = reflection::project(&mut krate);
        if ty["Literal"] == "Bool" {
            assert!(result.is_ok());
        } else {
            let error = result.err().unwrap();
            assert_eq!(error.reason(), Reason::Type);
            assert_eq!(error.detail(), "non-bool reflected condition");
            assert_eq!(error.statement(), Some(82));
        }
    }
}

#[test]
fn both_fragments_check_unit_pointer_metadata_before_erasing_borrows() {
    let mut document = projection_fixture();
    let boolean = json!({"Literal":"Bool"});
    let reference = json!({"Ref":["Erased",boolean,"Shared"]});
    let unit = json!({"Adt":{"id":"Tuple","generics":{
        "regions":[],"types":[],"const_generics":[],"trait_refs":[]
    }}});
    document["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"][2]["ty"] =
        reference.clone();
    let borrow = json!({"Ref":{"kind":"Shared",
        "place":{"kind":{"Local":42},"ty":boolean},
        "ptr_metadata":{"Const":{"kind":{"Adt":[null,[]]},"ty":unit}}
    }});
    document["translated"]["fun_decls"][2]["body"]["Structured"]["body"]["statements"] = json!([
        {"id":90,"kind":{"Assign":[{"kind":{"Local":2},"ty":reference},borrow]}},
        {"id":91,"kind":"Return"}
    ]);
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert!(reflection::project(&mut krate).is_ok());
    let locals = krate.local_types(krate.function(CHOOSE).unwrap()).unwrap();
    for fragment in [input::Fragment::Frame, input::Fragment::Reflection] {
        assert!(krate.rvalue_type(&borrow, &locals, fragment).is_ok());
        for case in 0..2 {
            let mut mutant = borrow.clone();
            if case == 0 {
                mutant["Ref"]["ptr_metadata"]["Const"]["kind"] =
                    json!({"Literal":{"Scalar":{"Unsigned":["Usize","0"]}}});
            } else {
                mutant["Ref"]["ptr_metadata"]["Const"]["ty"] = boolean.clone();
            }
            let error = krate.rvalue_type(&mutant, &locals, fragment).unwrap_err();
            assert_eq!(error.reason(), Reason::Operation);
            assert_eq!(error.detail(), "non-unit pointer metadata");
        }
        for metadata in [
            json!({"Const":borrow["Ref"]["ptr_metadata"]["Const"],
                "Move":borrow["Ref"]["place"]}),
            json!({"Const":borrow["Ref"]["ptr_metadata"]["Const"],
                "Copy":borrow["Ref"]["place"]}),
            json!({}),
            json!([]),
        ] {
            let mut mutant = borrow.clone();
            mutant["Ref"]["ptr_metadata"] = metadata;
            let error = krate.rvalue_type(&mutant, &locals, fragment).unwrap_err();
            assert_eq!(error.reason(), Reason::Encoding);
            assert_eq!(error.detail(), "expected one LLBC variant");
        }
        for kind in ["Move", "Copy"] {
            let mut mutant = borrow.clone();
            mutant["Ref"]["ptr_metadata"] = json!({kind:borrow["Ref"]["place"]});
            let error = krate.rvalue_type(&mutant, &locals, fragment).unwrap_err();
            assert_eq!(error.reason(), Reason::Operation);
            assert_eq!(error.detail(), "non-unit pointer metadata");
        }
    }
}

#[test]
fn option_layout_binds_variant_slots_names_and_raw_generic_payload() {
    let baseline = option_match_fixture();
    let mut krate = input::Crate::new(&baseline, "").unwrap();
    let ty =
        krate
            .type_key(
                &baseline["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"]
                    [42]["ty"],
            )
            .unwrap();
    assert!(krate.option_layout(&ty).is_ok());
    assert!(reflection::project(&mut krate).is_ok());
    for (declaration, detail) in option_layout_mutants(&baseline["translated"]["type_decls"][0]) {
        let mut document = baseline.clone();
        document["translated"]["type_decls"][0] = declaration;
        let mut krate = input::Crate::new(&document, "").unwrap();
        let error = krate.option_layout(&ty).unwrap_err();
        assert_eq!(error.reason(), Reason::Type);
        assert_eq!(error.detail(), detail);
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Type);
        assert_eq!(error.detail(), detail);
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(100));
    }

    for kind in [
        json!({"Enum":baseline["translated"]["type_decls"][0]["kind"]["Enum"],"Struct":[]}),
        json!({}),
        json!([]),
    ] {
        let mut document = baseline.clone();
        document["translated"]["type_decls"][0]["kind"] = kind;
        let mut krate = input::Crate::new(&document, "").unwrap();
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), Reason::Encoding);
        assert_eq!(error.detail(), "expected one LLBC variant");
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(100));
    }

    let mut document = baseline;
    let function = &mut document["translated"]["fun_decls"][2];
    function["body"]["Structured"]["locals"]["locals"][42]["ty"] = json!({"Literal":"Bool"});
    function["body"]["Structured"]["body"]["statements"][0]["kind"]["Switch"]["Match"][0]["ty"] =
        json!({"Literal":"Bool"});
    let mut krate = input::Crate::new(&document, "").unwrap();
    let error = reflection::project(&mut krate).err().unwrap();
    assert_eq!(error.reason(), Reason::Control);
    assert_eq!(error.detail(), "non-option reflected match");
}

#[test]
fn option_layout_checks_generics_and_erases_representation_metadata() {
    let baseline = option_match_fixture();
    let mut krate = input::Crate::new(&baseline, "").unwrap();
    let baseline_profile = reflection::project(&mut krate)
        .unwrap()
        .render(&source_hash(""))
        .unwrap();
    let ty =
        krate
            .type_key(
                &baseline["translated"]["fun_decls"][2]["body"]["Structured"]["locals"]["locals"]
                    [42]["ty"],
            )
            .unwrap();
    let mut false_identity = ty.clone();
    let input::Ty::Adt { id, .. } = &mut false_identity else {
        panic!("missing Option type")
    };
    *id = 9;
    assert_eq!(
        krate.option_layout(&false_identity).unwrap_err().detail(),
        "option layout identity differs"
    );

    for case in 0..5 {
        let mut document = baseline.clone();
        let declaration = &mut document["translated"]["type_decls"][0];
        let (reason, detail) = match case {
            0 => {
                declaration["generics"]["types"] = json!([]);
                (Reason::Type, "option layout generic arity differs")
            }
            1 => {
                declaration["generics"]["types"][0]["index"] = json!(1);
                (
                    Reason::Declaration,
                    "call nominal type parameter indices are not contiguous",
                )
            }
            2 => {
                declaration["generics"]["trait_clauses"] = json!([{}]);
                (Reason::Type, "unreviewed call nominal constraints")
            }
            3 => {
                declaration["kind"] = json!({"Struct":[]});
                (Reason::Type, "option layout is not an enum")
            }
            4 => {
                declaration["generics"]["types"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"index":1}));
                (Reason::Type, "option layout generic arity differs")
            }
            _ => unreachable!(),
        };
        let mut krate = input::Crate::new(&document, "").unwrap();
        let error = reflection::project(&mut krate).err().unwrap();
        assert_eq!(error.reason(), reason);
        assert_eq!(error.detail(), detail);
        assert_eq!(error.function(), Some(CHOOSE));
        assert_eq!(error.statement(), Some(100));
    }

    let mut document = baseline;
    let declaration = &mut document["translated"]["type_decls"][0];
    declaration["kind"]["Enum"][0]["discriminant"] = json!({"Scalar":{"Signed":["Isize","37"]}});
    declaration["kind"]["Enum"][1]["discriminant"] = json!({"Scalar":{"Signed":["Isize","91"]}});
    declaration["generics"]["types"][0]["name"] = json!("Renamed");
    declaration["generics"]["types"][0]["variance"] = json!("Invariant");
    declaration["kind"]["Enum"][1]["fields"][0]["ty"] = json!({"Deduplicated":100});
    document["retained_node"] = json!({"HashConsedValue":[100,{"TypeVar":{"Free":0}}]});
    let mut krate = input::Crate::new(&document, "").unwrap();
    assert_eq!(
        reflection::project(&mut krate)
            .unwrap()
            .render(&source_hash(""))
            .unwrap(),
        baseline_profile
    );
}
