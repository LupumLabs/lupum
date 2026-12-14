use std::sync::OnceLock;

use proptest::prelude::*;
use serde_json::{Map, Value, json};

use super::{Cone, ConeDigest, ItemKind, Llbc, NodeKind, ParseError, Refusal, RustPath};
use crate::LlbcDocument;

/// crate pairs extracted with the pinned Charon; see `fixtures/README.adoc`.
const CORPUS: &str = include_str!("fixtures/cone-pairs.json");

fn corpus(name: &str) -> String {
    static DOCUMENTS: OnceLock<Map<String, Value>> = OnceLock::new();
    let documents = DOCUMENTS.get_or_init(|| {
        let mut corpus: Value = serde_json::from_str(CORPUS).expect("corpus decodes");
        match corpus["documents"].take() {
            Value::Object(documents) => documents,
            _ => panic!("corpus documents"),
        }
    });
    serde_json::to_string(&documents[name]).expect("document encodes")
}

/// Cone-canonicity lab crate pairs extracted with the pinned Charon; see
/// `fixtures/README.adoc`.
const LAB: &str = include_str!("fixtures/cone-canon-lab.json");

/// One crate captured by the pinned Charon in both serializations; see
/// `fixtures/README.adoc`.
const POSITIONS: &str = include_str!("fixtures/positions.json");

fn lab(name: &str) -> String {
    let bundle: Value = serde_json::from_str(LAB).expect("lab bundle decodes");
    bundle["documents"][name].to_string()
}

fn path(text: &str) -> RustPath {
    RustPath::try_from(text).expect("valid path")
}

fn parse(text: &str) -> Result<Llbc, ParseError> {
    Llbc::parse(LlbcDocument::try_from(text).expect("bounded document"))
}

/// Asserts that every declaration of a captured document passes the shape check.
fn assert_known_shapes(text: &str, label: &str) {
    let llbc = parse(text).expect("capture");
    for kind in ItemKind::ALL {
        for slot in 0..llbc.tables[kind as usize].len() {
            if llbc.declaration(kind, slot).is_some() {
                assert_eq!(
                    llbc.check_shapes(kind, slot),
                    Ok(()),
                    "{label} {kind:?} {slot}"
                );
            }
        }
    }
}

fn cone_of(text: &str, root: &str) -> Result<Cone, Refusal> {
    Cone::canonicalize(&parse(text).expect("document parses"), &path(root))
}

fn subject(name: &str) -> Result<Cone, Refusal> {
    cone_of(&corpus(name), "app::subject")
}

fn lab_subject(name: &str) -> Result<Cone, Refusal> {
    cone_of(&lab(name), "app::subject")
}

fn digest(name: &str) -> ConeDigest {
    subject(name)
        .unwrap_or_else(|refusal| panic!("{name}: {refusal}"))
        .digest()
}

#[test]
fn meaning_preserving_edits_keep_the_digest() {
    // S5, an unrelated dependency bump, reduces to the base document on both sides.
    let base = digest("s-base");
    for edited in [
        "s1-comment-above",
        "s1b-comment-inside",
        "s2-reformat",
        "s3-rename-elsewhere",
        "s4-reorder",
        "s6-edit-earlier-fn",
    ] {
        assert_eq!(digest(edited), base, "{edited}");
    }
}

#[test]
fn a_panic_that_moves_or_rewords_keeps_the_digest() {
    // Lab pairs whose stable binaries differ, by design of the digest's semantics.
    for case in [
        // A blank line above `subject` moves the overflow panic from line 1 to line 2.
        "h4_span_overflow",
        // `cfg_attr(all(), track_caller)` on `helper` reports the panic at its caller.
        "h4_track_caller",
        // The panic message reads `x < 200` on one side and `(x < 200)` on the other.
        "h4_assert_parens",
    ] {
        let digest = |side| {
            let name = format!("{case}/{side}");
            lab_subject(&name)
                .unwrap_or_else(|refusal| panic!("{name}: {refusal}"))
                .digest()
        };
        assert_eq!(digest("a"), digest("b"), "{case}");
    }
}

#[test]
fn deduplicated_and_inline_captures_digest_alike() {
    // One crate captured with and without `--no-dedup-serialized-ast`.
    let bundle: Value = serde_json::from_str(POSITIONS).expect("positions bundle decodes");
    let [dedup, inline] = ["dedup", "nodedup"]
        .map(|name| parse(&bundle["documents"][name].to_string()).expect("capture"));
    let roots = (0..dedup.tables[ItemKind::Fun as usize].len())
        .filter_map(|slot| super::walk::render_whole(&dedup, ItemKind::Fun, slot))
        .collect::<Vec<_>>();
    let mut closed = 0;
    for root in &roots {
        let digest = Cone::canonicalize(&dedup, root).map(|cone| cone.digest());
        let twin = Cone::canonicalize(&inline, root).map(|cone| cone.digest());
        assert_eq!(digest, twin, "{root}");
        closed += usize::from(digest.is_ok());
    }
    assert_eq!((roots.len(), closed), (25, 24));
}

#[test]
fn integer_match_arms_keep_their_source_order() {
    // Documented sensitivity: swapping two arms keeps the behaviour, not the digest.
    let digest = |name| lab_subject(name).expect("closed").digest();
    assert_ne!(digest("h7_match_int_arms/a"), digest("h7_match_int_arms/b"));
    assert!(lab_subject("h7_match_int_two_arms/a").is_ok());
}

#[test]
fn meaning_changing_edits_inside_the_cone_change_the_digest() {
    for (before, after) in [
        ("d1-a", "d1-b"),
        ("d3-a", "d3-b"),
        ("d3e-a", "d3e-b"),
        ("d4-a", "d4-b"),
        ("d7-a", "d7-b"),
    ] {
        assert_ne!(digest(before), digest(after), "{before}");
    }
}

#[test]
fn foreign_bodies_refuse_with_their_path() {
    // D2 and D8 change only the dependency's body, which the document lacks.
    assert_eq!(subject("d2"), Err(Refusal::Foreign(path("d::bit"))));
    // D5: an impl added in another crate takes over method selection.
    assert!(subject("d5-a").is_ok());
    assert_eq!(
        subject("d5-b"),
        Err(Refusal::Foreign(path("d::{impl d::T for _0}::v")))
    );
    // Lab H8: `impl d::T for S {}` reached through a generic. Charon fills the
    // impl's method slot with the trait's default declaration, which has no body.
    assert_eq!(
        lab_subject("h8_foreign_default_generic/a"),
        Err(Refusal::Foreign(path("d::T::v")))
    );
}

#[test]
fn a_generic_root_digests_without_its_downstream_instance() {
    // D6 changes only the instance chosen in `main.rs`; both sides extract to one document.
    let cone = subject("d6").expect("generic root is closed");
    assert_eq!(cone.nodes()[0].kind(), NodeKind::Function);
}

#[test]
fn the_cone_holds_only_what_the_root_reaches() {
    let cone = subject("s-base").expect("closed");
    assert_eq!(cone.root(), &path("app::subject"));
    // `subject` and `helper`; the unrelated `other` stays out.
    assert_eq!(
        cone.nodes()
            .iter()
            .map(|node| node.kind())
            .collect::<Vec<_>>(),
        [NodeKind::Function, NodeKind::Function]
    );
    assert!(cone.nodes().iter().all(|node| node.is_local()));
    let globals = subject("d7-a").expect("closed");
    assert!(
        globals
            .nodes()
            .iter()
            .any(|node| node.kind() == NodeKind::Global)
    );
}

#[test]
fn two_captures_of_one_crate_agree_outside_the_edit() {
    // Two retained captures that differ inside `SharedBounds::invoke`, which refuses
    // in both on its first foreign callee. Every outcome, closed or refused, agrees.
    let original = parse(include_str!(
        "../shared_bounds_owner_flow/fixtures/original.llbc"
    ))
    .expect("original capture");
    let edited = parse(include_str!(
        "../shared_bounds_owner_flow/fixtures/fresh_allowance.llbc"
    ))
    .expect("edited capture");
    let roots = (0..original.tables[ItemKind::Fun as usize].len())
        .filter(|&slot| original.declaration(ItemKind::Fun, slot).is_some())
        .map(|slot| super::walk::render(&original, ItemKind::Fun, slot))
        .collect::<Vec<_>>();
    let mut closed = 0;
    for root in &roots {
        let before = Cone::canonicalize(&original, root);
        assert_eq!(
            before.as_ref().map(Cone::digest),
            Cone::canonicalize(&edited, root).as_ref().map(Cone::digest),
            "{root}"
        );
        closed += usize::from(before.is_ok());
    }
    assert_eq!(closed, 23);
    assert_eq!(
        Cone::canonicalize(
            &original,
            &path(
                "issy_lifecycle::shared_bounds::{impl issy_lifecycle::shared_bounds::SharedBounds}::invoke"
            )
        ),
        Err(Refusal::Foreign(path(
            "core::option::{impl core::option::Option<_0>}::is_none"
        )))
    );
}

// Generated documents in the pinned dialect: `subject` is function 0, each
// function assigns a literal after its calls, and padding functions are unreachable.

const BOOL: &str = "$bool";

#[derive(Clone, Debug)]
struct Function {
    calls: Vec<usize>,
    value: bool,
}

#[derive(Clone, Debug)]
struct Layout {
    slots: Vec<usize>,
    locals: Vec<String>,
    line: u64,
    first_statement: u64,
    shared: u64,
}

fn plain(functions: usize) -> Layout {
    Layout {
        slots: (0..functions).collect(),
        locals: vec!["x".to_owned(); functions],
        line: 1,
        first_statement: 0,
        shared: 7,
    }
}

fn document(functions: &[Function], layout: &Layout) -> Value {
    let mut declarations = vec![Value::Null; layout.slots.len()];
    let mut statement = layout.first_statement;
    for (index, &slot) in layout.slots.iter().enumerate() {
        let (name, calls, value) = match functions.get(index) {
            Some(function) if index == 0 => {
                ("subject".to_owned(), &function.calls[..], function.value)
            }
            Some(function) => (format!("f{index}"), &function.calls[..], function.value),
            None => (format!("pad{index}"), &[][..], index % 2 == 0),
        };
        let callees = calls
            .iter()
            .map(|&callee| layout.slots[callee])
            .collect::<Vec<_>>();
        let line = layout.line + index as u64;
        declarations[slot] = function(
            slot,
            &name,
            &callees,
            value,
            &layout.locals[index],
            line,
            &mut statement,
        );
    }
    let mut document = json!({
        "charon_version": "0.1.232",
        "translated": {
            "crate_name": "app",
            "type_decls": [],
            "fun_decls": declarations,
            "global_decls": [],
            "trait_decls": [],
            "trait_impls": [],
        },
        "has_errors": false,
    });
    share(&mut document, layout.shared, &mut false);
    document
}

fn function(
    slot: usize,
    name: &str,
    callees: &[usize],
    value: bool,
    local: &str,
    line: u64,
    statement: &mut u64,
) -> Value {
    let span = json!({
        "data": {"file_id": 0, "beg": {"line": line, "col": 0}, "end": {"line": line, "col": 9}},
        "generated_from_span": null,
    });
    let mut next = || {
        *statement += 1;
        *statement
    };
    let place = |index: usize| json!({"kind": {"Local": index}, "ty": BOOL});
    let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
    let mut statements = Vec::new();
    for &callee in callees {
        let call = json!({
            "func": {"Regular": {"kind": {"Fun": {"Regular": callee}}, "generics": arguments}},
            "args": [],
            "dest": place(1),
        });
        let unwind = json!({"span": span, "id": next(), "statements": []});
        statements.push(json!({
            "span": span,
            "id": next(),
            "kind": {"Call": {"call": call, "on_unwind": unwind}},
            "comments_before": [format!("line {line}")],
        }));
    }
    let literal = json!({"Const": {"kind": {"Literal": {"Bool": value}}, "ty": BOOL}});
    statements.push(json!({
        "span": span,
        "id": next(),
        "kind": {"Assign": [place(0), {"Use": [literal, "Yes"]}]},
        "comments_before": [],
    }));
    statements.push(json!({"span": span, "id": next(), "kind": "Return", "comments_before": []}));
    let block = json!({"span": span, "id": next(), "statements": statements});
    let locals = json!([
        {"index": 0, "name": null, "span": span, "ty": BOOL},
        {"index": 1, "name": local, "span": span, "ty": BOOL},
    ]);
    json!({
        "def_id": slot,
        "item_meta": {
            "name": [{"Ident": ["app", 0]}, {"Ident": [name, 0]}],
            "span": span,
            "source_text": format!("fn {name}() -> bool"),
            "attr_info": {"attributes": [], "inline": null, "rename": null, "public": true},
            "is_local": true,
            "opacity": "Transparent",
            "lang_item": null,
            "diagnostic_item": null,
        },
        "generics": {
            "regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": [],
        },
        "signature": {"is_unsafe": false, "abi": "Rust", "is_variadic": false, "inputs": [], "output": BOOL},
        "src": "TopLevel",
        "is_global_initializer": null,
        "body": {"Structured": {
            "span": span,
            "bound_body_regions": 0,
            "locals": {"arg_count": 0, "locals": locals},
            "body": block,
            "comments": [[line, [format!("{local} at line {line}")]]],
        }},
    })
}

/// Hash-conses the boolean type as Charon does: defined at its first occurrence
/// in document order, referenced afterwards.
fn share(value: &mut Value, id: u64, defined: &mut bool) {
    match value {
        Value::String(text) if text == BOOL => {
            *value = if std::mem::replace(defined, true) {
                json!({"Deduplicated": id})
            } else {
                json!({"HashConsedValue": [id, {"Literal": "Bool"}]})
            };
        }
        Value::Array(items) => items.iter_mut().for_each(|item| share(item, id, defined)),
        Value::Object(map) => map
            .values_mut()
            .for_each(|member| share(member, id, defined)),
        _ => {}
    }
}

fn cone(document: &Value) -> Result<Cone, Refusal> {
    cone_of(&document.to_string(), "app::subject")
}

fn generated(functions: &[Function], layout: &Layout) -> ConeDigest {
    cone(&document(functions, layout))
        .expect("generated cone is closed")
        .digest()
}

fn calls(rows: &[&[usize]]) -> Vec<Function> {
    rows.iter()
        .map(|calls| Function {
            calls: calls.to_vec(),
            value: true,
        })
        .collect()
}

fn statements(document: &mut Value) -> &mut Vec<Value> {
    document
        .pointer_mut("/translated/fun_decls/0/body/Structured/body/statements")
        .and_then(Value::as_array_mut)
        .expect("root statements")
}

#[test]
fn renumbering_is_stable_under_reordering_unrelated_items() {
    let functions = calls(&[&[1], &[]]);
    let mut moved = plain(5);
    moved.slots = vec![3, 0, 4, 1, 2];
    assert_eq!(
        generated(&functions, &plain(2)),
        generated(&functions, &moved)
    );
}

#[test]
fn recursion_is_canonical_and_its_shape_counts() {
    let mutual = generated(&calls(&[&[1], &[0]]), &plain(2));
    let reordered = Layout {
        slots: vec![1, 0],
        ..plain(2)
    };
    assert_eq!(mutual, generated(&calls(&[&[1], &[0]]), &reordered));
    assert_ne!(mutual, generated(&calls(&[&[1], &[1]]), &plain(2)));
    assert_ne!(
        generated(&calls(&[&[1, 2], &[], &[1]]), &plain(3)),
        generated(&calls(&[&[2, 1], &[], &[1]]), &plain(3))
    );
}

#[test]
fn root_must_name_exactly_one_function() {
    let mut text = document(&calls(&[&[]]), &plain(2));
    assert_eq!(
        cone_of(&text.to_string(), "app::other"),
        Err(Refusal::RootNotFound(path("app::other")))
    );
    text["translated"]["fun_decls"][1]["item_meta"]["name"][1]["Ident"][0] = json!("subject");
    assert_eq!(
        cone(&text),
        Err(Refusal::AmbiguousRoot(path("app::subject")))
    );
    assert!(RustPath::try_from("app::").is_err());
}

#[test]
fn missing_bodies_and_dynamic_calls_refuse() {
    let mut opaque = document(&calls(&[&[1], &[]]), &plain(2));
    opaque["translated"]["fun_decls"][1]["body"] = json!("Opaque");
    assert_eq!(cone(&opaque), Err(Refusal::Opaque(path("app::f1"))));
    opaque["translated"]["fun_decls"][1]["item_meta"]["is_local"] = json!(false);
    assert_eq!(cone(&opaque), Err(Refusal::Foreign(path("app::f1"))));

    let mut dynamic = document(&calls(&[&[]]), &plain(1));
    let call = json!({"func": {"Dynamic": {"Copy": {"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}}},
        "args": [], "dest": {"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}});
    statements(&mut dynamic).insert(0, json!({"span": null, "comments_before": [], "id": 99, "kind": {"Call": {"call": call, "on_unwind": {"span": null, "id": 98, "statements": []}}}}));
    assert_eq!(
        cone(&dynamic),
        Err(Refusal::DynamicCall(path("app::subject")))
    );

    let mut dangling = document(&calls(&[&[]]), &plain(1));
    dangling["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"][1]["ty"] = json!({"HashConsedValue": [8, {"Adt": {"id": {"Adt": 5}, "generics": {"regions": [], "types": [], "const_generics": [], "trait_refs": []}}}]});
    assert_eq!(
        cone(&dangling),
        Err(Refusal::Dangling(path("app::subject")))
    );

    let mut errors = document(&calls(&[&[]]), &plain(1));
    errors["has_errors"] = json!(true);
    assert_eq!(
        cone(&errors),
        Err(Refusal::Untranslated(path("app::subject")))
    );
}

#[test]
fn identifiers_outside_known_positions_refuse() {
    let stray = |kind: Value| {
        let mut stray = document(&calls(&[&[]]), &plain(1));
        let constant = json!({"Const": {"kind": kind, "ty": {"Deduplicated": 7}}});
        statements(&mut stray).insert(0, json!({"span": null, "comments_before": [], "id": 99, "kind": {"Assign": [{"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}, {"Use": [constant, "Yes"]}]}}));
        cone(&stray)
    };
    let refused = |construct| {
        Err(Refusal::Unsupported {
            item: path("app::subject"),
            construct,
        })
    };
    assert_eq!(
        stray(json!({"TypeId": {"id": 0, "generics": {
            "regions": [], "types": [], "const_generics": [], "trait_refs": []}}})),
        refused("item reference in an unrecognized position")
    );
    assert_eq!(stray(json!({"Mystery": 0})), refused("unknown variant"));
    let mut bare = document(&calls(&[&[]]), &plain(1));
    statements(&mut bare).insert(0, json!({"span": null, "comments_before": [], "id": 99, "kind": {"PlaceMention": {"Fun": 0}}}));
    assert!(matches!(cone(&bare), Err(Refusal::Unsupported { .. })));
}

/// Places shared definitions where the walk never looks, so only references reach it.
fn hostile(definitions: Vec<Value>, top: u64) -> Value {
    let mut document = document(&calls(&[&[]]), &plain(1));
    document["translated"]["fun_decls"][0]["item_meta"]["attr_info"]["attributes"] =
        Value::Array(definitions);
    document["translated"]["fun_decls"][0]["signature"]["inputs"] = json!([{"Deduplicated": top}]);
    document
}

#[test]
fn hostile_sharing_is_bounded() {
    let chain = (1..=400_u64)
        .map(|level| json!({"HashConsedValue": [1000 + level, {"RawPtr": [{"Deduplicated": 999 + level}, "Shared"]}]}))
        .chain([json!({"HashConsedValue": [1000, {"Literal": "Bool"}]})])
        .collect();
    assert_eq!(
        cone(&hostile(chain, 1400)),
        Err(Refusal::Bounds(path("app::subject")))
    );

    let tuple = |inner: u64| {
        json!({"Adt": {"id": "Tuple", "generics": {
        "regions": [], "types": [{"Deduplicated": inner}, {"Deduplicated": inner}], "const_generics": [], "trait_refs": []}}})
    };
    let doubling = (1..=48_u64)
        .map(|level| json!({"HashConsedValue": [1000 + level, tuple(999 + level)]}))
        .chain([json!({"HashConsedValue": [1000, {"Literal": "Bool"}]})])
        .collect();
    assert_eq!(
        cone(&hostile(doubling, 1048)),
        Err(Refusal::Bounds(path("app::subject")))
    );

    let cycle =
        vec![json!({"HashConsedValue": [1000, {"RawPtr": [{"Deduplicated": 1000}, "Shared"]}]})];
    // Parsing refuses cyclic sharing before any walk.
    assert_eq!(
        parse(&hostile(cycle, 1000).to_string()).err(),
        Some(ParseError::Sharing("cyclic definition"))
    );
}

#[test]
fn hostile_names_render_in_bounded_work() {
    // Each segment renders a type whose own name repeats the segments.
    let mut document = document(&calls(&[&[]]), &plain(2));
    let segment = json!({"Impl": {"Ty": {"params": {}, "skip_binder": {"Deduplicated": 9}, "kind": "InherentImplBlock"}}});
    let name = Value::Array(std::iter::repeat_n(segment, 2000).collect());
    let translated = &mut document["translated"];
    translated["type_decls"] =
        json!([{"def_id": 0, "item_meta": {"name": name, "is_local": true}}]);
    translated["fun_decls"][1]["item_meta"]["name"] = name;
    translated["fun_decls"][1]["item_meta"]["attr_info"]["attributes"] =
        json!([{"HashConsedValue": [9, {"Adt": {"id": {"Adt": 0}, "generics": {}}}]}]);
    assert!(cone(&document).is_ok());

    // A long scalar shared by many names is cut before it is lowercased.
    let mut scalar = self::document(&calls(&[&[]]), &plain(1));
    let segment = json!({"Impl": {"Ty": {"params": {}, "skip_binder": {"Deduplicated": 9}, "kind": "InherentImplBlock"}}});
    let functions = scalar["translated"]["fun_decls"]
        .as_array_mut()
        .expect("functions");
    for slot in 1..3000 {
        functions.push(json!({"def_id": slot, "item_meta": {"name": [segment], "is_local": true}}));
    }
    functions[1]["item_meta"]["attr_info"] = json!({"attributes": [{"HashConsedValue": [9, {"Literal": {"UInt": "U".repeat(4 << 20)}}]}]});
    assert!(cone(&scalar).is_ok());
}

#[test]
fn a_truncated_rendering_selects_no_root() {
    let mut document = document(&calls(&[&[]]), &plain(2));
    let segments = std::iter::once(json!({"Ident": ["app", 0]}))
        .chain(std::iter::repeat_n(json!({"Ident": ["abcdefgh", 0]}), 200))
        .collect::<Vec<_>>();
    document["translated"]["fun_decls"][1]["item_meta"]["name"] = Value::Array(segments);
    let text = document.to_string();
    let llbc = parse(&text).expect("parses");
    let truncated = super::walk::render(&llbc, ItemKind::Fun, 1);
    assert_eq!(
        Cone::canonicalize(&llbc, &truncated),
        Err(Refusal::RootNotFound(truncated.clone()))
    );
}

#[test]
fn a_clipped_multibyte_rendering_selects_no_root() {
    // The cut falls inside `é`, leaving 1,023 bytes that end in a whole identifier.
    let mut document = document(&calls(&[&[]]), &plain(2));
    let segments = std::iter::once(json!({"Ident": ["app", 0]}))
        .chain(std::iter::repeat_n(json!({"Ident": ["abcdefgh", 0]}), 101))
        .chain([
            json!({"Ident": ["abcde", 0]}),
            json!({"Ident": ["x\u{e9}", 0]}),
        ])
        .collect::<Vec<_>>();
    document["translated"]["fun_decls"][1]["item_meta"]["name"] = Value::Array(segments);
    let text = document.to_string();
    let llbc = parse(&text).expect("parses");
    let clipped = super::walk::render(&llbc, ItemKind::Fun, 1);
    assert_eq!(clipped.as_str().len(), 1023);
    assert!(clipped.as_str().ends_with("::x"));
    assert_eq!(
        Cone::canonicalize(&llbc, &clipped),
        Err(Refusal::RootNotFound(clipped.clone()))
    );
}

#[test]
fn a_malformed_call_target_refuses() {
    let mut document = document(&calls(&[&[1], &[]]), &plain(2));
    let call = &mut statements(&mut document)[0]["kind"]["Call"]["call"]["func"]["Regular"];
    call["kind"]["Fun"]["Regular"] = json!("1");
    assert_eq!(
        cone(&document),
        Err(Refusal::Unsupported {
            item: path("app::subject"),
            construct: "malformed variant",
        })
    );
}

#[test]
fn a_foreign_trait_method_is_named_not_numbered() {
    // A generic `subject` calls method 0 of a foreign trait; swapping two
    // methods of one signature changes which one that is.
    let generic = |first: &str, second: &str| {
        let mut document = document(&calls(&[&[]]), &plain(1));
        let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
        let generics = json!({"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []});
        let method = |name: &str, index: usize| {
            json!({
                "params": generics,
                "skip_binder": {"name": name, "item_meta": {}, "default": null, "signature": {
                    "is_unsafe": false, "abi": "Rust", "is_variadic": false, "inputs": [], "output": {"Deduplicated": 7}}},
                "kind": {"TraitMethod": [0, index]},
            })
        };
        document["translated"]["trait_decls"] = json!([{
            "def_id": 0,
            "item_meta": {"name": [{"Ident": ["dep", 0]}, {"Ident": ["Pick", 0]}], "is_local": false},
            "generics": generics, "implied_clauses": [], "consts": [], "types": [],
            "methods": [method(first, 0), method(second, 1)], "vtable": null,
        }]);
        let trait_ref = json!({"HashConsedValue": [30, {"kind": {"Clause": {"Free": 0}},
            "trait_decl_ref": {"regions": [], "skip_binder": {"id": 0, "generics": arguments}}}]});
        let call = json!({"func": {"Regular": {"kind": {"Trait": [trait_ref, 0]}, "generics": arguments}},
            "args": [], "dest": {"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}});
        statements(&mut document).insert(
            0,
            json!({"span": null, "comments_before": [], "id": 99, "kind": {"Call": {"call": call,
            "on_unwind": {"span": null, "id": 98, "statements": []}}}}),
        );
        cone(&document).expect("closed").digest()
    };
    assert_eq!(generic("left", "right"), generic("left", "right"));
    assert_ne!(generic("left", "right"), generic("right", "left"));
}

#[test]
fn cached_shared_nodes_keep_their_depth() {
    // Chain A is expanded first, then reached again from the bottom of chain B.
    let link = |id: u64, below: u64| json!({"HashConsedValue": [id, {"RawPtr": [{"Deduplicated": below}, "Shared"]}]});
    let mut definitions = vec![json!({"HashConsedValue": [1000, {"Literal": "Bool"}]})];
    definitions.extend((1..=120).map(|level| link(1000 + level, 999 + level)));
    definitions.push(link(2001, 1120));
    definitions.extend((2..=100).map(|level| link(2000 + level, 1999 + level)));
    let mut document = hostile(definitions, 1120);
    assert!(cone(&document).is_ok(), "chain A alone fits");
    document["translated"]["fun_decls"][0]["signature"]["inputs"] =
        json!([{"Deduplicated": 1120}, {"Deduplicated": 2100}]);
    assert_eq!(cone(&document), Err(Refusal::Bounds(path("app::subject"))));
}

#[test]
fn absent_definitions_refuse_even_when_tagged() {
    let mut empty = document(&calls(&[&[]]), &plain(1));
    empty["translated"]["fun_decls"][0]["body"] = json!({"Structured": null});
    assert_eq!(
        cone(&empty),
        Err(Refusal::Unsupported {
            item: path("app::subject"),
            construct: "malformed function body",
        })
    );

    let mut global = document(&calls(&[&[]]), &plain(1));
    let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
    let read = json!({"Const": {"kind": {"Global": {"id": 0, "generics": arguments}}, "ty": {"Deduplicated": 7}}});
    statements(&mut global).insert(
        0,
        json!({"span": null, "comments_before": [], "id": 99, "kind": {"Assign": [{"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}, {"Use": [read, "Yes"]}]}}),
    );
    global["translated"]["global_decls"] = json!([{
        "def_id": 0,
        "item_meta": {"name": [{"Ident": ["app", 0]}, {"Ident": ["G", 0]}], "is_local": true},
        "generics": {"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []},
        "ty": {"Deduplicated": 7}, "src": "TopLevel", "global_kind": "NamedConst",
        "value": null,
    }]);
    assert_eq!(
        cone(&global),
        Err(Refusal::Unsupported {
            item: path("app::G"),
            construct: "missing or malformed declaration member",
        })
    );
    global["translated"]["global_decls"][0]["value"] =
        json!({"kind": {"Literal": {"Bool": true}}, "ty": {"Deduplicated": 7}});
    assert!(cone(&global).is_ok());
}

#[test]
fn a_returned_closure_carries_its_body() {
    // `subject` takes a closure type; only the closure's call method differs.
    let closure = |value: bool| {
        let functions = [
            Function {
                calls: vec![],
                value: true,
            },
            Function {
                calls: vec![],
                value,
            },
        ];
        let mut document = document(&functions, &plain(2));
        let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
        let generics = json!({"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []});
        let translated = &mut document["translated"];
        translated["type_decls"] = json!([{
            "def_id": 0,
            "item_meta": {"name": [{"Ident": ["app", 0]}, {"Ident": ["closure", 0]}], "is_local": true},
            "generics": generics,
            "src": {"Closure": {"info": {
                "kind": "FnOnce",
                "fn_once_impl": {"regions": [], "skip_binder": {"id": 0, "generics": arguments}},
                "fn_mut_impl": null,
                "fn_impl": null,
                "signature": {"regions": [], "skip_binder": {"is_unsafe": false, "abi": "Rust",
                    "is_variadic": false, "inputs": [], "output": {"Deduplicated": 7}}},
            }}},
            "kind": {"Struct": []},
            "layout": [],
            "ptr_metadata": "None",
        }]);
        translated["trait_decls"] = json!([{
            "def_id": 0,
            "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["FnOnce", 0]}], "is_local": false},
            "generics": generics, "implied_clauses": [], "consts": [], "types": [], "methods": [],
            "vtable": null,
        }]);
        translated["trait_impls"] = json!([{
            "def_id": 0,
            "item_meta": {"name": [{"Ident": ["app", 0]}, {"Impl": {"Trait": 0}}], "is_local": true},
            "impl_trait": {"id": 0, "generics": arguments},
            "generics": generics,
            "implied_trait_refs": [],
            "consts": [],
            "types": [],
            "methods": [{"params": generics, "skip_binder": {"id": 1, "generics": arguments},
                "kind": {"TraitMethod": [0, 0]}}],
            "vtable": null,
        }]);
        translated["fun_decls"][0]["signature"]["inputs"] =
            json!([{"HashConsedValue": [20, {"Adt": {"id": {"Adt": 0}, "generics": arguments}}]}]);
        cone(&document).expect("closed").digest()
    };
    assert_ne!(closure(true), closure(false));
}

#[test]
fn parsing_checks_structure_only() {
    let base = document(&calls(&[&[]]), &plain(1));
    let mut dialect = base.clone();
    dialect["charon_version"] = json!("0.1.231");
    assert!(matches!(
        parse(&dialect.to_string()),
        Err(ParseError::Dialect(version)) if version.as_str() == "0.1.231"
    ));

    let mut duplicate = base.clone();
    statements(&mut duplicate).push(json!({"HashConsedValue": [7, {"Literal": "Bool"}]}));
    assert_eq!(
        parse(&duplicate.to_string()).err(),
        Some(ParseError::Sharing("duplicate definition"))
    );

    let mut undefined = base.clone();
    undefined["translated"]["fun_decls"][0]["signature"]["inputs"] =
        json!([{"Deduplicated": 424_242}]);
    assert_eq!(
        parse(&undefined.to_string()).err(),
        Some(ParseError::Sharing("reference to an undefined node"))
    );

    let mut slot = base;
    slot["translated"]["fun_decls"][0]["def_id"] = json!(3);
    assert_eq!(
        parse(&slot.to_string()).err(),
        Some(ParseError::Slot {
            table: ItemKind::Fun,
            slot: 0
        })
    );
    assert!(matches!(parse("{"), Err(ParseError::Json { .. })));

    for definitions in [
        json!([{"HashConsedValue": [70, {"Deduplicated": 70}]}]),
        json!([
            {"HashConsedValue": [70, {"Slice": {"Deduplicated": 71}}]},
            {"HashConsedValue": [71, {"Slice": {"Deduplicated": 72}}]},
            {"HashConsedValue": [72, {"Slice": {"Deduplicated": 70}}]},
        ]),
    ] {
        let mut cyclic = document(&calls(&[&[]]), &plain(1));
        cyclic["translated"]["fun_decls"][0]["item_meta"]["attr_info"]["attributes"] = definitions;
        assert_eq!(
            parse(&cyclic.to_string()).err(),
            Some(ParseError::Sharing("cyclic definition"))
        );
    }
}

#[test]
fn diagnostics_quote_the_document_bounded_and_escaped() {
    let hostile = format!("\n\u{1b}[31m{}", "9".repeat(1 << 20));
    let quoted = |error: ParseError| {
        let text = error.to_string();
        assert!(text.len() < 200, "{} bytes", text.len());
        assert!(!text.chars().any(char::is_control), "{text:?}");
        text
    };

    let mut dialect = document(&calls(&[&[]]), &plain(1));
    dialect["charon_version"] = json!(hostile);
    let text = quoted(parse(&dialect.to_string()).expect_err("refused"));
    assert!(text.contains("\\u{a}\\u{1b}[31m999"), "{text}");

    let key = serde_json::to_string(&hostile).expect("key encodes");
    let duplicate = format!("{{{key}:0,{key}:1}}");
    let text = quoted(parse(&duplicate).expect_err("refused"));
    assert!(text.contains("\\u{a}"), "{text}");

    // The excerpt bound includes the ellipsis.
    let limit = super::Excerpt::LIMIT;
    for text in ["a".repeat(65), "é".repeat(40), "\u{1}".repeat(13)] {
        let excerpt = super::Excerpt::of(&text);
        assert!(excerpt.as_str().len() <= limit, "{excerpt:?}");
        assert!(excerpt.as_str().ends_with("..."), "{excerpt:?}");
    }
    let whole = "a".repeat(limit);
    assert_eq!(super::Excerpt::of(&whole).as_str(), whole);

    let mut named = document(&calls(&[&[1], &[]]), &plain(2));
    named["translated"]["fun_decls"][1]["item_meta"]["name"][1]["Ident"][0] = json!(hostile);
    named["translated"]["fun_decls"][1]["body"] = json!("Opaque");
    let Err(Refusal::Opaque(path)) = cone(&named) else {
        panic!("opaque callee");
    };
    assert!(path.as_str().len() <= 1024);
    assert!(path.as_str().starts_with("app::\\u{a}\\u{1b}[31m9"));
    assert!(!path.as_str().chars().any(char::is_control));
}

#[test]
fn impl_paths_keep_their_type_arguments() {
    // Inherent `method` on `Wrapper<u8>`, `Wrapper<u16>` and a generic `Wrapper<T>`.
    let mut document = document(
        &[
            Function {
                calls: vec![],
                value: true,
            },
            Function {
                calls: vec![],
                value: false,
            },
            Function {
                calls: vec![],
                value: true,
            },
        ],
        &plain(3),
    );
    let arguments = |types: Value| json!({"regions": [], "types": types, "const_generics": [], "trait_refs": []});
    let wrapper = |id: u64, argument: Value| json!({"HashConsedValue": [id, {"Adt": {"id": {"Adt": 0}, "generics": arguments(json!([argument]))}}]});
    let block = |ty: Value, parameter: &str| {
        json!({"Impl": {"Ty": {"kind": "InherentImplBlock", "skip_binder": ty,
            "params": {"types": [{"index": 0, "name": parameter, "variance": "Unknown"}]}}}})
    };
    let translated = &mut document["translated"];
    translated["type_decls"] = json!([{"def_id": 0,
        "item_meta": {"name": [{"Ident": ["app", 0]}, {"Ident": ["Wrapper", 0]}], "is_local": true}}]);
    for (slot, segment) in [
        (
            0,
            block(
                wrapper(
                    40,
                    json!({"HashConsedValue": [41, {"Literal": {"UInt": "U8"}}]}),
                ),
                "T",
            ),
        ),
        (
            1,
            block(
                wrapper(
                    42,
                    json!({"HashConsedValue": [43, {"Literal": {"UInt": "U16"}}]}),
                ),
                "T",
            ),
        ),
        (
            2,
            block(
                wrapper(
                    44,
                    json!({"HashConsedValue": [45, {"TypeVar": {"Bound": [0, 0]}}]}),
                ),
                "Renamed",
            ),
        ),
    ] {
        translated["fun_decls"][slot]["item_meta"]["name"] =
            json!([{"Ident": ["app", 0]}, segment, {"Ident": ["method", 0]}]);
    }
    let text = document.to_string();
    let digest = |root: &str| cone_of(&text, root).expect(root).digest();
    let narrow = digest("app::{impl app::Wrapper<u8>}::method");
    assert_ne!(narrow, digest("app::{impl app::Wrapper<u16>}::method"));
    assert_eq!(narrow, digest("app::{impl app::Wrapper<_0>}::method"));
}

#[test]
fn impl_paths_keep_const_arguments_and_refuse_abbreviation() {
    // `method` on `Wrapper<1>`, `Wrapper<2>` and a function-pointer type.
    let mut document = document(&calls(&[&[], &[], &[]]), &plain(3));
    let length = |value: &str| json!({"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", value]}}}, "ty": {"Deduplicated": 7}});
    let wrapper = |id: u64, value: &str| {
        json!({"HashConsedValue": [id, {"Adt": {"id": {"Adt": 0},
        "generics": {"regions": [], "types": [], "const_generics": [length(value)], "trait_refs": []}}}]})
    };
    let pointer = json!({"HashConsedValue": [52, {"FnPtr": {"regions": [], "skip_binder": {}}}]});
    let translated = &mut document["translated"];
    translated["type_decls"] = json!([{"def_id": 0,
        "item_meta": {"name": [{"Ident": ["app", 0]}, {"Ident": ["Wrapper", 0]}], "is_local": true}}]);
    for (slot, ty) in [(0, wrapper(50, "1")), (1, wrapper(51, "2")), (2, pointer)] {
        let segment =
            json!({"Impl": {"Ty": {"kind": "InherentImplBlock", "skip_binder": ty, "params": {}}}});
        translated["fun_decls"][slot]["item_meta"]["name"] =
            json!([{"Ident": ["app", 0]}, segment, {"Ident": ["method", 0]}]);
    }
    let text = document.to_string();
    assert!(cone_of(&text, "app::{impl app::Wrapper<1>}::method").is_ok());
    assert!(cone_of(&text, "app::{impl app::Wrapper<2>}::method").is_ok());
    assert_eq!(
        cone_of(&text, "app::{impl _}::method"),
        Err(Refusal::RootNotFound(path("app::{impl _}::method")))
    );
}

#[test]
fn incomplete_calls_and_unselected_methods_refuse() {
    let mut missing = document(&calls(&[&[1], &[]]), &plain(2));
    let call = &mut statements(&mut missing)[0]["kind"]["Call"]["call"];
    call.as_object_mut().expect("call").remove("func");
    assert_eq!(
        cone(&missing),
        Err(Refusal::Unsupported {
            item: path("app::subject"),
            construct: "unknown shape",
        })
    );

    // A local impl of a foreign trait whose selected method slot is empty.
    let mut empty = document(&calls(&[&[]]), &plain(1));
    let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
    let generics = json!({"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
        "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []});
    let translated = &mut empty["translated"];
    translated["trait_decls"] = json!([{"def_id": 0,
        "item_meta": {"name": [{"Ident": ["dep", 0]}, {"Ident": ["Pick", 0]}], "is_local": false},
        "generics": generics, "implied_clauses": [], "consts": [], "types": [], "methods": [],
        "vtable": null}]);
    translated["trait_impls"] = json!([{"def_id": 0,
        "item_meta": {"name": [{"Ident": ["app", 0]}, {"Impl": {"Trait": 0}}], "is_local": true},
        "impl_trait": {"id": 0, "generics": arguments}, "generics": generics,
        "implied_trait_refs": [], "consts": [], "types": [], "methods": [null], "vtable": null}]);
    let trait_ref = json!({"HashConsedValue": [31, {"kind": {"TraitImpl": {"id": 0, "generics": arguments}},
        "trait_decl_ref": {"regions": [], "skip_binder": {"id": 0, "generics": arguments}}}]});
    let call = json!({"func": {"Regular": {"kind": {"Trait": [trait_ref, 0]}, "generics": arguments}},
        "args": [], "dest": {"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}});
    statements(&mut empty).insert(
        0,
        json!({"span": null, "comments_before": [], "id": 99, "kind": {"Call": {"call": call,
        "on_unwind": {"span": null, "id": 98, "statements": []}}}}),
    );
    assert_eq!(cone(&empty), Err(Refusal::Foreign(path("dep::Pick"))));
}

#[test]
fn statics_refuse_whatever_their_crate_and_initializer() {
    let mut document = document(&calls(&[&[]]), &plain(1));
    let arguments = json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []});
    let read = json!({"Const": {"kind": {"Global": {"id": 0, "generics": arguments}}, "ty": {"Deduplicated": 7}}});
    statements(&mut document).insert(
        0,
        json!({"span": null, "comments_before": [], "id": 99, "kind": {"Assign": [
        {"kind": {"Local": 1}, "ty": {"Deduplicated": 7}}, {"Use": [read, "Yes"]}]}}),
    );
    document["translated"]["global_decls"] = json!([{"def_id": 0,
        "item_meta": {"name": [{"Ident": ["dep", 0]}, {"Ident": ["FLAG", 0]}], "is_local": false},
        "generics": {"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []},
        "ty": {"Deduplicated": 7}, "src": "TopLevel", "global_kind": "Static",
        "value": {"kind": {"Literal": {"Bool": true}}, "ty": {"Deduplicated": 7}}}]);
    assert_eq!(cone(&document), Err(Refusal::Storage(path("dep::FLAG"))));
    let global = &mut document["translated"]["global_decls"][0];
    global["item_meta"] =
        json!({"name": [{"Ident": ["app", 0]}, {"Ident": ["FLAG", 0]}], "is_local": true});
    assert_eq!(cone(&document), Err(Refusal::Storage(path("app::FLAG"))));
    // A constant is walked.
    document["translated"]["global_decls"][0]["global_kind"] = json!("NamedConst");
    let constant = cone(&document).expect("a constant is closed");
    assert_eq!(constant.nodes()[1].kind(), NodeKind::Global);
    // D4b reads an immutable `include_bytes!` static, refused for want of a record.
    assert_eq!(subject("d4b-a"), Err(Refusal::Storage(path("app::B"))));
    assert_eq!(subject("d4b-b"), Err(Refusal::Storage(path("app::B"))));
    // Lab pair H10: a `static mut` read here and written by `bump`, outside the
    // cone, printed 7 or 9 for one shared digest before statics refused.
    for side in ["a", "b"] {
        assert_eq!(
            lab_subject(&format!("h4_static_writer_outside/{side}")),
            Err(Refusal::Storage(path("app::C")))
        );
    }
}

#[test]
fn rust_paths_are_bounded_at_the_boundary() {
    let long = format!("app::{}", "a".repeat(2000));
    assert_eq!(
        RustPath::try_from(long.as_str()),
        Err(super::InvalidPath::TooLong)
    );
    assert_eq!(
        RustPath::try_from("app::\n\u{1b}[31m::f"),
        Err(super::InvalidPath::ControlCharacter)
    );
}

#[test]
fn retained_captures_have_known_shapes_and_strangers_do_not() {
    assert_known_shapes(
        include_str!("../shared_bounds_owner_flow/fixtures/original.llbc"),
        "original",
    );
    assert_known_shapes(
        include_str!("../../tests/fixtures/vav-native-contact/frozen.llbc"),
        "frozen",
    );
    let base = document(&calls(&[&[]]), &plain(1));
    let verdict = |edit: &dyn Fn(&mut Value)| {
        let mut document = base.clone();
        edit(&mut document);
        parse(&document.to_string())
            .expect("parses")
            .check_shapes(ItemKind::Fun, 0)
    };
    let construct = |name| Err(super::ShapeError::Construct(name));
    assert_eq!(verdict(&|_| {}), Ok(()));
    assert_eq!(
        verdict(&|document| statements(document)[0]["__unknown"] = json!({"id": 0})),
        construct("unknown shape")
    );
    assert_eq!(
        verdict(&|document| {
            let kind = statements(document)[0]["kind"]
                .as_object_mut()
                .expect("kind");
            let payload = kind.remove("Assign").expect("assignment");
            kind.insert("__Unknown".to_owned(), payload);
        }),
        construct("unknown variant")
    );
    for extra in ["extra", "vtable", "span"] {
        // `vtable` is erased on trait declarations and implementations only.
        assert_eq!(
            verdict(&|document| document["translated"]["fun_decls"][0][extra] = json!(null)),
            construct("unknown declaration member"),
            "{extra}"
        );
    }
    for gone in ["src", "is_global_initializer"] {
        // Erased root members are part of the exact member set too.
        let without = |document: &mut Value| {
            let function = &mut document["translated"]["fun_decls"][0];
            function.as_object_mut().expect("declaration").remove(gone);
        };
        assert_eq!(
            verdict(&without),
            construct("missing or malformed declaration member"),
            "{gone}"
        );
    }
    assert_eq!(
        parse(&base.to_string())
            .expect("parses")
            .check_shapes(ItemKind::Fun, 3),
        construct("empty declaration slot")
    );
    // A shared payload reached from the declaration is checked too.
    assert_eq!(
        verdict(&|document| {
            let output = &mut document["translated"]["fun_decls"][0]["signature"]["output"];
            *output = json!({"HashConsedValue": [7, {"UnknownType": null}]});
        }),
        construct("unknown variant")
    );
    let body = |body: &Value| {
        verdict(&|document| document["translated"]["fun_decls"][0]["body"] = body.clone())
    };
    for kept in [
        json!("Missing"),
        json!({"Extern": "f"}),
        json!({"Intrinsic": {"name": "transmute", "arg_names": ["src", null]}}),
        json!({"Error": {"span": null, "msg": "failed"}}),
    ] {
        assert_eq!(body(&kept), Ok(()), "{kept}");
    }
    for malformed in [
        json!({"MadeUp": 0}),
        json!({"Structured": null}),
        json!("Unknown"),
        json!({"Intrinsic": {"UnknownField": true}}),
        json!({"Intrinsic": {"name": "transmute", "arg_names": [0]}}),
        json!({"Error": {"span": null, "msg": "failed", "extra": 0}}),
    ] {
        assert_eq!(
            body(&malformed),
            construct("malformed function body"),
            "{malformed}"
        );
    }
}

#[test]
fn shared_nodes_pass_only_at_hash_cons_positions() {
    // A real `--no-dedup-serialized-ast` capture: every declaration passes.
    let bundle: Value = serde_json::from_str(POSITIONS).expect("positions bundle decodes");
    let text = bundle["documents"]["nodedup"].to_string();
    assert!(text.contains(r#"{"Untagged":"#));
    assert_known_shapes(&text, "nodedup");
    // A local's type is a hash-cons position; a statement kind is not, in
    // either encoding.
    let local = shapes_after(|document| {
        let body = &mut document["translated"]["fun_decls"][0]["body"]["Structured"];
        body["locals"]["locals"][0]["ty"] = json!({"Untagged": {"Literal": "Bool"}});
    });
    assert_eq!(local, Ok(()));
    let misplaced = Err(super::ShapeError::Construct(
        "shared node outside a hash-cons position",
    ));
    for wrap in [
        |kind: Value| json!({"Untagged": kind}),
        |kind: Value| json!({"HashConsedValue": [500, kind]}),
    ] {
        let statement = shapes_after(|document| {
            let kind = &mut statements(document)[0]["kind"];
            *kind = wrap(kind.take());
        });
        assert_eq!(statement, misplaced);
    }
    // In `regions_outlive` the binder holds two regions, never a type.
    let mut outlives: Value = serde_json::from_str(&text).expect("capture");
    let region = &mut outlives["translated"]["fun_decls"][22]["generics"]["regions_outlive"][0]["skip_binder"]
        [0];
    *region = json!({"Untagged": region.take()});
    let llbc = parse(&outlives.to_string()).expect("parses");
    assert_eq!(llbc.check_shapes(ItemKind::Fun, 22), misplaced);
}

/// A shared node `id` whose payload is a raw pointer to node `below`.
fn link(id: u64, below: u64) -> Value {
    json!({"HashConsedValue": [id, {"RawPtr": [{"Deduplicated": below}, "Shared"]}]})
}

#[test]
fn a_body_counts_one_level_below_its_member() {
    // A local's type sits at depth 6; each link adds three levels above `base`.
    let verdict = |base: Value| {
        let mut definitions = vec![json!({"HashConsedValue": [1000, base]})];
        definitions.extend((1001..=1168).map(|id| link(id, id - 1)));
        shapes_after(|document| {
            let function = &mut document["translated"]["fun_decls"][0];
            function["item_meta"]["attr_info"]["attributes"] = json!(definitions);
            function["body"] = json!({"Structured": {"span": null, "bound_body_regions": 0,
                "locals": {"arg_count": 0, "locals": [{"index": 0, "name": null, "span": null,
                    "ty": {"Deduplicated": 1168}}]},
                "body": {"span": null, "id": 0, "statements": []}, "comments": []}});
        })
    };
    assert_eq!(verdict(json!({"Literal": "Bool"})), Ok(()), "depth 512");
    assert_eq!(
        verdict(json!({"Literal": {"Bool": true}})),
        Err(super::ShapeError::Depth),
        "depth 513"
    );
}

#[test]
fn a_shared_payload_costs_its_depth_at_every_reference() {
    // Chain 1100 is 300 levels deep; chain 2100 adds 300 more above it.
    let mut definitions = vec![
        json!({"HashConsedValue": [7, {"Literal": "Bool"}]}),
        json!({"HashConsedValue": [1000, {"Literal": "Bool"}]}),
    ];
    definitions.extend((1001..=1100).map(|id| link(id, id - 1)));
    definitions.push(link(2001, 1100));
    definitions.extend((2002..=2100).map(|id| link(id, id - 1)));
    let verdict = |inputs: &Value, output: &Value| {
        shapes_after(|document| {
            let function = &mut document["translated"]["fun_decls"][0];
            function["item_meta"]["attr_info"]["attributes"] = json!(definitions);
            function["signature"]["inputs"] = json!([inputs]);
            function["signature"]["output"] = output.clone();
        })
    };
    let (direct, through) = (json!({"Deduplicated": 1100}), json!({"Deduplicated": 2100}));
    assert_eq!(verdict(&direct, &direct), Ok(()));
    // Whichever reference is checked first, the long path exceeds the bound.
    assert_eq!(verdict(&through, &direct), Err(super::ShapeError::Depth));
    assert_eq!(verdict(&direct, &through), Err(super::ShapeError::Depth));
}

#[test]
fn lab_captures_have_known_shapes() {
    let bundle: Value = serde_json::from_str(LAB).expect("lab bundle decodes");
    for (name, document) in bundle["documents"].as_object().expect("documents") {
        assert_known_shapes(&document.to_string(), name);
    }
    // Integer `match` lowers to `SwitchInt`; renamed, the tag is unknown.
    for name in [
        "h7_match_int_arms/a",
        "h7_match_int_arms/b",
        "h7_match_int_two_arms/a",
    ] {
        let text = lab(name);
        assert!(text.contains(r#"{"SwitchInt":["#), "{name}");
        let renamed = parse(&text.replace(r#""SwitchInt""#, r#""SwitchInteger""#));
        assert_eq!(
            renamed.expect("parses").check_shapes(ItemKind::Fun, 0),
            Err(super::ShapeError::Construct("unknown variant")),
            "{name}"
        );
    }
}

/// A shape check whose only edit is `edit`, on a one-function document.
fn shapes_after(edit: impl Fn(&mut Value)) -> Result<(), super::ShapeError> {
    let mut document = document(&calls(&[&[]]), &plain(1));
    edit(&mut document);
    parse(&document.to_string())
        .expect("parses")
        .check_shapes(ItemKind::Fun, 0)
}

#[test]
fn a_misplaced_known_variant_passes_the_shape_check() {
    // Documented non-claim: a tag is checked by name, not by the type its position expects.
    let signature = |document: &mut Value| {
        // The signature held the boolean type's definition; keep it elsewhere.
        let function = &mut document["translated"]["fun_decls"][0];
        function["item_meta"]["attr_info"]["attributes"] =
            json!([{"HashConsedValue": [7, {"Literal": "Bool"}]}]);
        function["signature"] = json!({"Local": 0});
    };
    assert_eq!(shapes_after(signature), Ok(()));
}

#[test]
fn an_unknown_unit_variant_passes_the_shape_check() {
    // Documented non-claim: unit-variant strings are not validated.
    assert_eq!(
        shapes_after(|document| statements(document)[0]["kind"] = json!("MadeUp")),
        Ok(())
    );
}

#[test]
fn the_tables_are_sorted_one_row_per_key() {
    let tags = super::schema::VARIANTS
        .iter()
        .map(|row| row.0)
        .collect::<Vec<_>>();
    assert!(
        tags.windows(2).all(|pair| pair[0] < pair[1]),
        "variant tags"
    );
    let types = super::schema::STRUCTS
        .iter()
        .map(|row| row.0)
        .collect::<Vec<_>>();
    assert!(
        types.windows(2).all(|pair| pair[0] < pair[1]),
        "struct rows"
    );
    let nodes = super::schema::NODES;
    assert!(
        nodes.windows(2).all(|pair| pair[0] < pair[1]),
        "hash-cons positions"
    );
    let erased = super::schema::ERASED
        .iter()
        .map(|row| row.0)
        .collect::<Vec<_>>();
    assert!(
        erased.windows(2).all(|pair| pair[0] <= pair[1]),
        "erased rows"
    );
    // Deleting one member turns no shape into another, except an erased member
    // (both encode alike) or one that element shapes tell apart.
    for &(types, members) in super::schema::STRUCTS {
        for &(gone, _) in members {
            let rest = members
                .iter()
                .filter(|row| row.0 != gone)
                .map(|row| (row.0.to_owned(), json!(0)))
                .collect::<Map<_, _>>();
            let exempt = [("Local", "span"), ("RegionParam", "mutability")];
            assert!(
                super::schema::shape(&rest).is_none() || exempt.contains(&(types, gone)),
                "{types} without {gone}"
            );
        }
    }
}

/// Where a mutation applies: a declaration of the cone or a shared payload it read.
#[derive(Clone, Copy, Debug)]
enum Home {
    Declaration(ItemKind, usize),
    Shared(u64),
}

#[derive(Clone, Debug)]
enum Step {
    Key(String),
    Index(usize),
}

#[derive(Clone, Debug)]
enum Edit {
    /// Remove, null or retype a member, which may be erased and admits these forms.
    Member {
        key: String,
        erased: bool,
        forms: u8,
        change: Change,
    },
    /// Add an unknown member to an object.
    Insert,
    /// Rename a variant's tag to an unknown one.
    Rename { tag: String },
}

#[derive(Clone, Copy, Debug)]
enum Change {
    Delete,
    Null,
    Retype,
}

#[derive(Debug)]
struct Mutation {
    home: Home,
    path: Vec<Step>,
    edit: Edit,
}

fn member(out: &mut Vec<Mutation>, home: Home, path: &[Step], key: &str, erased: bool, forms: u8) {
    for change in [Change::Delete, Change::Null, Change::Retype] {
        let edit = Edit::Member {
            key: key.to_owned(),
            erased,
            forms,
            change,
        };
        out.push(Mutation {
            home,
            path: path.to_vec(),
            edit,
        });
    }
}

/// Every member, object and variant of the walked part of `value`.
fn collect(
    value: &Value,
    home: Home,
    path: &mut Vec<Step>,
    foreign_trait: bool,
    out: &mut Vec<Mutation>,
) {
    match value {
        Value::Array(items) => {
            for (index, item) in items.iter().enumerate() {
                path.push(Step::Index(index));
                collect(item, home, path, foreign_trait, out);
                path.pop();
            }
        }
        Value::Object(map) => {
            let shape = super::schema::shape(map);
            let mut members = Vec::new();
            match (&shape, map.iter().next()) {
                (Some(shape), _) => {
                    for (key, inner) in map {
                        let erased = shape.erases(key)
                            || foreign_trait && super::schema::erased_in_foreign_trait(key);
                        member(out, home, path, key, erased, shape.forms(key).unwrap_or(0));
                        if !erased {
                            members.push((key, inner));
                        }
                    }
                }
                (None, Some((tag, inner))) if map.len() == 1 => {
                    let forms = super::schema::variant(tag).unwrap_or(0);
                    member(out, home, path, tag, false, forms);
                    out.push(Mutation {
                        home,
                        path: path.clone(),
                        edit: Edit::Rename { tag: tag.clone() },
                    });
                    if tag != "Deduplicated" {
                        members.push((tag, inner));
                    }
                }
                _ => {}
            }
            out.push(Mutation {
                home,
                path: path.clone(),
                edit: Edit::Insert,
            });
            for (key, inner) in members {
                path.push(Step::Key(key.clone()));
                collect(inner, home, path, foreign_trait, out);
                path.pop();
            }
        }
        _ => {}
    }
}

/// The walked part of a declaration: known members, and the metadata read
/// (locality, and the path of an item from another crate).
fn collect_declaration(
    declaration: &Map<String, Value>,
    home: Home,
    kind: ItemKind,
    out: &mut Vec<Mutation>,
) {
    let local = declaration["item_meta"]["is_local"] == true;
    let known = super::schema::declaration_members(kind);
    out.push(Mutation {
        home,
        path: vec![],
        edit: Edit::Insert,
    });
    for (key, value) in declaration {
        let meta = key == "item_meta";
        let forms = known.iter().find(|row| row.0 == key).map_or(0, |row| row.1);
        let erased = forms == 0 && super::schema::erased_in_declaration(kind, key);
        member(out, home, &[], key, erased && !meta, forms);
        let path = &mut vec![Step::Key(key.clone())];
        if meta {
            for (inner, value) in value.as_object().into_iter().flatten() {
                let read = inner == "is_local" || inner == "name" && !local;
                let forms = if inner == "is_local" {
                    super::schema::BOOL
                } else {
                    super::schema::ARR
                };
                member(out, home, path, inner, !read, forms);
                if read && inner == "name" {
                    path.push(Step::Key(inner.clone()));
                    collect(value, home, path, false, out);
                    path.pop();
                }
            }
        } else if !erased {
            let foreign_trait = kind == ItemKind::TraitDecl && !local;
            collect(value, home, path, foreign_trait, out);
        }
    }
}

fn parent<'a>(llbc: &'a mut Llbc, home: Home, path: &[Step]) -> &'a mut Map<String, Value> {
    let mut steps = path.iter();
    let mut value = match home {
        Home::Declaration(kind, slot) => {
            let declaration = llbc.tables[kind as usize][slot]
                .as_mut()
                .expect("declaration");
            match steps.next() {
                None => return declaration,
                Some(Step::Key(key)) => declaration.get_mut(key).expect("member"),
                Some(Step::Index(_)) => panic!("declaration index"),
            }
        }
        Home::Shared(id) => llbc.pool.get_mut(&id).expect("shared node"),
    };
    for step in steps {
        value = match step {
            Step::Key(key) => value.get_mut(key.as_str()),
            Step::Index(index) => value.get_mut(*index),
        }
        .expect("path");
    }
    value.as_object_mut().expect("object")
}

#[derive(Debug, Default)]
struct Tally {
    members: usize,
    refused: usize,
    erased_unchanged: usize,
    admitted_changed: usize,
    inserts_refused: usize,
    renames_refused: usize,
    failures: Vec<String>,
}

type Undo = Box<dyn FnOnce(&mut Map<String, Value>)>;

/// Applies one mutation, walks, undoes it, and judges the outcome.
fn judge(
    llbc: &mut Llbc,
    root: usize,
    original: ConeDigest,
    mutation: &Mutation,
    tally: &mut Tally,
) {
    let object = parent(llbc, mutation.home, &mutation.path);
    if let Edit::Member {
        key,
        change: Change::Null,
        ..
    } = &mutation.edit
        && object[key.as_str()].is_null()
    {
        return;
    }
    let undo: Undo = match &mutation.edit {
        Edit::Member { key, change, .. } => {
            let old = object.get(key).cloned().expect("member");
            match change {
                Change::Delete => object.remove(key),
                Change::Null => object.insert(key.clone(), Value::Null),
                Change::Retype => object.insert(key.clone(), retyped(&old)),
            };
            let key = key.clone();
            Box::new(move |object| {
                object.insert(key, old);
            })
        }
        Edit::Insert => {
            object.insert("__unknown".to_owned(), json!({"id": 0}));
            Box::new(|object| {
                object.remove("__unknown");
            })
        }
        Edit::Rename { tag } => {
            let payload = object.remove(tag).expect("tag");
            object.insert("__Unknown".to_owned(), payload);
            let tag = tag.clone();
            Box::new(move |object| {
                let payload = object.remove("__Unknown").expect("renamed");
                object.insert(tag, payload);
            })
        }
    };
    let outcome = super::walk::Walker::run(llbc, root).map(|walked| digest_of(walked.nodes));
    undo(parent(llbc, mutation.home, &mutation.path));
    let accepted = match (&mutation.edit, outcome) {
        (Edit::Insert, refused) => {
            tally.inserts_refused += usize::from(refused.is_err());
            refused.is_err()
        }
        (Edit::Rename { .. }, refused) => {
            tally.renames_refused += usize::from(refused.is_err());
            refused.is_err()
        }
        (Edit::Member { .. }, Err(_)) => {
            tally.refused += 1;
            true
        }
        (Edit::Member { erased, .. }, Ok(digest)) if digest == original => {
            tally.erased_unchanged += usize::from(*erased);
            *erased
        }
        (
            Edit::Member {
                forms, change, key, ..
            },
            Ok(_),
        ) => {
            let old = &parent(llbc, mutation.home, &mutation.path)[key.as_str()];
            let admitted = match change {
                Change::Delete => false,
                Change::Null => super::schema::admits(*forms, &Value::Null),
                Change::Retype => super::schema::admits(*forms, &retyped(old)),
            };
            tally.admitted_changed += usize::from(admitted);
            admitted
        }
    };
    tally.members += usize::from(matches!(mutation.edit, Edit::Member { .. }));
    let failure = !accepted;
    if failure && tally.failures.len() < 12 {
        tally.failures.push(format!("{mutation:?}"));
    }
}

/// A value of another JSON type.
fn retyped(value: &Value) -> Value {
    match value {
        Value::String(_) => json!(0),
        _ => json!("__wrong"),
    }
}

fn digest_of(nodes: Vec<super::Node>) -> ConeDigest {
    Cone {
        root: path("app::root"),
        nodes,
    }
    .digest()
}

/// Mutates every walked member of each fixture cone (a fixed-seed sample of
/// large ones): only refusals, erased members left unchanged, and changes the
/// tables admit are acceptable.
#[test]
fn every_walked_member_refuses_or_is_accounted_for() {
    let mut cones = Vec::new();
    let corpus_names = [
        "s-base", "d1-a", "d3-b", "d3e-a", "d4-b", "d5-a", "d6", "d7-b",
    ];
    let lab_names = ["h4_track_caller/b", "h7_match_int_arms/a"];
    for text in corpus_names
        .map(corpus)
        .into_iter()
        .chain(lab_names.map(lab))
    {
        cones.push((
            parse(&text).expect("captured document"),
            "app::subject".to_owned(),
            600,
        ));
    }
    for (file, roots) in [
        (
            include_str!("../shared_bounds_owner_flow/fixtures/original.llbc"),
            2,
        ),
        (
            include_str!("../../tests/fixtures/vav-native-contact/frozen.llbc"),
            1,
        ),
    ] {
        let llbc = parse(file).expect("fixture");
        let mut closed = (0..llbc.tables[ItemKind::Fun as usize].len())
            .filter_map(|slot| super::walk::render_whole(&llbc, ItemKind::Fun, slot))
            .filter_map(|root| Some((Cone::canonicalize(&llbc, &root).ok()?.nodes.len(), root)))
            .collect::<Vec<_>>();
        closed.sort();
        for (_, root) in closed.iter().rev().take(roots) {
            cones.push((parse(file).expect("fixture"), root.as_str().to_owned(), 900));
        }
    }
    let mut tally = Tally::default();
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    for (mut llbc, root, budget) in cones {
        let slot = (0..llbc.tables[ItemKind::Fun as usize].len())
            .find(|&slot| {
                super::walk::render_whole(&llbc, ItemKind::Fun, slot)
                    .is_some_and(|path| path.as_str() == root)
            })
            .expect("root");
        let walked = super::walk::Walker::run(&llbc, slot).expect("closed");
        let original = digest_of(walked.nodes);
        let mut mutations = Vec::new();
        for &(kind, item) in &walked.items {
            let declaration = llbc.declaration(kind, item).expect("declaration");
            collect_declaration(
                declaration,
                Home::Declaration(kind, item),
                kind,
                &mut mutations,
            );
        }
        for &id in &walked.shared {
            collect(
                &llbc.pool[&id],
                Home::Shared(id),
                &mut Vec::new(),
                false,
                &mut mutations,
            );
        }
        // Fisher-Yates prefix with xorshift, so large cones are sampled reproducibly.
        let take = mutations.len().min(budget);
        for index in 0..take {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let pick =
                index + usize::try_from(seed % (mutations.len() - index) as u64).expect("index");
            mutations.swap(index, pick);
        }
        for mutation in &mutations[..take] {
            judge(&mut llbc, slot, original, mutation, &mut tally);
        }
        let again = super::walk::Walker::run(&llbc, slot).map(|walked| digest_of(walked.nodes));
        assert_eq!(again, Ok(original), "{root}: undo restored the document");
    }
    println!("{tally:?}");
    assert!(tally.failures.is_empty(), "{:#?}", tally.failures);
    assert!(tally.members > 3000 && tally.inserts_refused > 300 && tally.renames_refused > 100);
}

/// Records the table rows the walked part of `value` uses.
fn exercise(value: &Value, rows: &mut std::collections::BTreeSet<&'static str>) {
    match value {
        Value::Array(items) => items.iter().for_each(|item| exercise(item, rows)),
        Value::Object(map) => match (super::schema::shape(map), map.iter().next()) {
            (Some(shape), _) => {
                rows.insert(shape.types());
                for (key, member) in map {
                    if !shape.erases(key) {
                        exercise(member, rows);
                    }
                }
            }
            (None, Some((tag, inner))) => {
                let variants = super::schema::VARIANTS;
                if let Ok(index) = variants.binary_search_by(|row| row.0.cmp(tag)) {
                    rows.insert(variants[index].0);
                }
                exercise(inner, rows);
            }
            _ => {}
        },
        _ => {}
    }
}

/// Rows of the tables that no retained fixture matches anywhere, structs then
/// variants. The lists may only shrink on purpose: a fixture that brings a
/// row's shape removes it here.
#[test]
fn the_unexercised_rows_are_pinned() {
    let mut documents = Vec::new();
    for bundle in [CORPUS, LAB, POSITIONS] {
        let bundle: Value = serde_json::from_str(bundle).expect("bundle");
        let members = bundle["documents"].as_object().expect("documents");
        documents.extend(members.values().map(Value::to_string));
    }
    for file in [
        include_str!("../shared_bounds_owner_flow/fixtures/original.llbc"),
        include_str!("../shared_bounds_owner_flow/fixtures/fresh_allowance.llbc"),
        include_str!("../shared_bounds_owner_flow/fixtures/joined_observer.llbc"),
        include_str!("../../tests/fixtures/vav-native-contact/frozen.llbc"),
        include_str!("../../tests/fixtures/vav-native-contact/replay.llbc"),
        include_str!("../../tests/fixtures/retiring-writer-route.llbc"),
    ] {
        documents.push(file.to_owned());
    }
    let mut rows = std::collections::BTreeSet::new();
    for text in &documents {
        let llbc = parse(text).expect("fixture");
        for kind in super::ItemKind::ALL {
            for declaration in llbc.tables[kind as usize].iter().flatten() {
                for (key, value) in declaration {
                    match (key.as_str(), value.get("Structured")) {
                        ("body", Some(payload)) => exercise(payload, &mut rows),
                        ("item_meta", _) => exercise(&value["name"], &mut rows),
                        _ if super::schema::erased_in_declaration(kind, key) => {}
                        _ => exercise(value, &mut rows),
                    }
                }
            }
        }
        llbc.pool
            .values()
            .for_each(|payload| exercise(payload, &mut rows));
    }
    let missing = |table: &mut dyn Iterator<Item = &'static str>| {
        table
            .filter(|row| !row.starts_with("foreign trait") && !rows.contains(row))
            .collect::<Vec<_>>()
    };
    let structs = missing(&mut super::schema::STRUCTS.iter().map(|row| row.0));
    let variants = missing(&mut super::schema::VARIANTS.iter().map(|row| row.0));
    println!(
        "{} structs {structs:?}\n{} variants {variants:?}",
        structs.len(),
        variants.len()
    );
    assert_eq!((structs.as_slice(), variants.as_slice()), UNEXERCISED);
}

/// Pinned by `the_unexercised_rows_are_pinned`: 6 struct rows, then 56 variant tags.
#[rustfmt::skip]
const UNEXERCISED: (&[&str], &[&str]) = (
    &[
        "BuiltinAssertKind::BoundsCheck", "BuiltinAssertKind::MisalignedPointerDereference",
        "FloatValue", "ProjectionElem::Index", "ProjectionElem::Subslice",
        "StatementKind::InlineAsm",
    ],
    &[
        "Alias", "Align", "BoundsCheck", "ByteStr", "Char", "Concretize", "Discriminant",
        "DivisionByZero", "Error", "Float", "Function", "InheritFrom", "InlineAsm", "Int",
        "InvalidEnumConstruction", "ItemClause", "Len", "Length", "MisalignedPointerDereference",
        "Neg", "NullaryOp", "OffsetOf", "Opaque", "OrPattern", "Overflow", "OverflowNeg", "Pack",
        "Pattern", "PredicateHolds", "Provenance", "Ptr", "PtrFromParts", "PtrMetadata",
        "PtrNoProvenance", "Range", "RawMemory", "Rem", "RemainderByZero", "Repeat",
        "SetDiscriminant", "SetOutlives", "Shl", "Shr", "Str", "Subslice", "SuperTrait", "Target",
        "Transmute", "TypeId", "Union", "Unknown", "Unsize", "VTable", "VTableRef",
        "VTableUpcast", "Value",
    ],
);

/// Reads one canonical value under the tag-and-length grammar, requiring object
/// keys in strictly increasing byte order, and returns the bytes after it.
fn canonical_value(bytes: &[u8]) -> Option<&[u8]> {
    fn count(bytes: &[u8]) -> Option<(usize, &[u8])> {
        let (head, rest) = bytes.split_first_chunk::<8>()?;
        Some((usize::try_from(u64::from_le_bytes(*head)).ok()?, rest))
    }
    let (&tag, rest) = bytes.split_first()?;
    match tag {
        0..=2 => Some(rest),
        3 | 4 => count(rest).and_then(|(length, rest)| rest.get(length..)),
        5 => {
            let (items, rest) = count(rest)?;
            (0..items).try_fold(rest, |rest, _| canonical_value(rest))
        }
        6 => {
            let (members, mut rest) = count(rest)?;
            let mut last: Option<&[u8]> = None;
            for _ in 0..members {
                let (length, after) = rest.strip_prefix(&[4]).and_then(count)?;
                let key = after.get(..length)?;
                if last.is_some_and(|last| last >= key) {
                    return None;
                }
                last = Some(key);
                rest = canonical_value(after.get(length..)?)?;
            }
            Some(rest)
        }
        7 => match rest.split_first()? {
            (kind, rest) if ItemKind::ALL.iter().any(|item| item.tag() == *kind) => rest.get(4..),
            _ => None,
        },
        _ => None,
    }
}

/// Collects every shared definition's payload.
fn definitions(value: &Value, pool: &mut std::collections::BTreeMap<u64, Value>) {
    match value {
        Value::Array(items) => items.iter().for_each(|item| definitions(item, pool)),
        Value::Object(map) => {
            let definition = map.get("HashConsedValue").and_then(Value::as_array);
            if let Some([id, payload]) = definition.map(Vec::as_slice) {
                pool.insert(id.as_u64().expect("shared id"), payload.clone());
            }
            map.values().for_each(|member| definitions(member, pool));
        }
        _ => {}
    }
}

/// Replaces every shared definition and reference with a copy of its payload.
fn inline(value: &mut Value, pool: &std::collections::BTreeMap<u64, Value>) {
    let payload = match value.as_object().filter(|map| map.len() == 1) {
        Some(map) if map.contains_key("HashConsedValue") => Some(map["HashConsedValue"][1].clone()),
        Some(map) => map
            .get("Deduplicated")
            .and_then(Value::as_u64)
            .map(|id| pool[&id].clone()),
        None => None,
    };
    match (payload, value) {
        (Some(payload), value) => {
            *value = payload;
            inline(value, pool);
        }
        (None, Value::Array(items)) => items.iter_mut().for_each(|item| inline(item, pool)),
        (None, Value::Object(map)) => map.values_mut().for_each(|member| inline(member, pool)),
        (None, _) => {}
    }
}

#[test]
fn real_encodings_parse_back_and_shared_nodes_encode_as_copies() {
    let mut closed = 0;
    for bundle in [CORPUS, LAB] {
        let bundle: Value = serde_json::from_str(bundle).expect("bundle");
        for (name, document) in bundle["documents"].as_object().expect("documents") {
            let Ok(cone) = cone_of(&document.to_string(), "app::subject") else {
                continue;
            };
            for node in cone.nodes() {
                assert_eq!(canonical_value(node.canonical()), Some(&[][..]), "{name}");
            }
            let mut pool = std::collections::BTreeMap::new();
            definitions(document, &mut pool);
            let mut copied = document.clone();
            inline(&mut copied, &pool);
            assert!(!copied.to_string().contains("Deduplicated"), "{name}");
            let digest = cone_of(&copied.to_string(), "app::subject").map(|cone| cone.digest());
            assert_eq!(digest, Ok(cone.digest()), "{name}");
            closed += 1;
        }
    }
    assert_eq!(closed, 28);
}

fn graph() -> impl Strategy<Value = Vec<Function>> {
    (1_usize..6).prop_flat_map(|count| {
        proptest::collection::vec(
            (proptest::collection::vec(0..count, 0..4), any::<bool>())
                .prop_map(|(calls, value)| Function { calls, value }),
            count,
        )
    })
}

fn layout(functions: usize) -> impl Strategy<Value = Layout> {
    (0_usize..3).prop_flat_map(move |padding| {
        let total = functions + padding;
        let name = proptest::collection::vec(b'a'..=b'z', 1..6)
            .prop_map(|letters| letters.into_iter().map(char::from).collect::<String>());
        (
            Just((0..total).collect::<Vec<_>>()).prop_shuffle(),
            proptest::collection::vec(name, total),
            1_u64..10_000,
            0_u64..100_000,
            0_u64..1_000_000,
        )
            .prop_map(|(slots, locals, line, first_statement, shared)| Layout {
                slots,
                locals,
                line,
                first_statement,
                shared,
            })
    })
}

fn reachable(functions: &[Function]) -> Vec<usize> {
    let mut seen = vec![0];
    let mut next = 0;
    while let Some(&function) = seen.get(next) {
        for &callee in &functions[function].calls {
            if !seen.contains(&callee) {
                seen.push(callee);
            }
        }
        next += 1;
    }
    seen
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn declaration_order_names_spans_and_sharing_do_not_change_the_digest(
        (functions, one, two) in graph().prop_flat_map(|functions| {
            let count = functions.len();
            (Just(functions), layout(count), layout(count))
        })
    ) {
        prop_assert_eq!(generated(&functions, &one), generated(&functions, &two));
    }

    #[test]
    fn a_reachable_body_change_changes_the_digest(
        (functions, layout, pick) in graph().prop_flat_map(|functions| {
            let count = functions.len();
            (Just(functions), layout(count), any::<prop::sample::Index>())
        })
    ) {
        let reachable = reachable(&functions);
        let mut changed = functions.clone();
        let target = reachable[pick.index(reachable.len())];
        changed[target].value = !changed[target].value;
        prop_assert_ne!(generated(&functions, &layout), generated(&changed, &layout));
    }

    #[test]
    fn generated_encodings_parse_back_with_sorted_members(
        (functions, layout) in graph().prop_flat_map(|functions| {
            let count = functions.len();
            (Just(functions), layout(count))
        })
    ) {
        let cone = cone(&document(&functions, &layout)).expect("generated cone is closed");
        for node in cone.nodes() {
            prop_assert_eq!(canonical_value(node.canonical()), Some(&[][..]));
        }
    }
}
