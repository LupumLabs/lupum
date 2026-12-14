use serde_json::{Value, json};

use super::*;

const ORIGINAL: &str = include_str!("fixtures/original.llbc");
const FRESH_ALLOWANCE: &str = include_str!("fixtures/fresh_allowance.llbc");
const JOINED_OBSERVER: &str = include_str!("fixtures/joined_observer.llbc");

fn sources(document: &Value) -> [SourceBinding<'_>; 2] {
    SOURCE_PATHS.map(|path| {
        let local = path.strip_prefix("proofs/Issy/").unwrap();
        let file = document["translated"]["files"]
            .as_array()
            .unwrap()
            .iter()
            .find(|file| file["name"] == json!({"Local":local}))
            .unwrap();
        SourceBinding {
            path,
            contents: file["contents"].as_str().unwrap(),
        }
    })
}

fn check(document: &Value) -> std::result::Result<Report, Error> {
    let text = serde_json::to_string(document).unwrap();
    let context = inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &sources(document),
    )?;
    assert_eq!(context.document().as_str(), text);
    Ok(context.report().clone())
}

fn original() -> Value {
    serde_json::from_str(ORIGINAL).unwrap()
}

fn statement(document: &mut Value, function: usize, number: usize) -> &mut Value {
    &mut document["translated"]["fun_decls"][function]["body"]["Structured"]["body"]["statements"]
        [number]
}

fn followup_statement(document: &mut Value, id: usize) -> &mut Value {
    fn find(value: &mut Value, id: usize) -> Option<&mut Value> {
        if value.get("id") == Some(&json!(id)) && value.get("kind").is_some() {
            return Some(value);
        }
        match value {
            Value::Object(map) => map.values_mut().find_map(|value| find(value, id)),
            Value::Array(values) => values.iter_mut().find_map(|value| find(value, id)),
            _ => None,
        }
    }
    find(&mut document["translated"]["fun_decls"][20]["body"], id).unwrap()
}

fn insert_followup_after(document: &mut Value, id: usize, instruction: Value) {
    let statements =
        document["translated"]["fun_decls"][20]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
    let position = statements.iter().position(|s| s["id"] == id).unwrap();
    statements.insert(position + 1, instruction);
}

fn refusal(document: &Value, reason: Reason, function: Option<usize>, statement: Option<usize>) {
    assert_eq!(
        check(document).unwrap_err(),
        Error {
            reason,
            function,
            statement
        }
    );
}

fn local(id: usize, ty: Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}

fn field(base: Value, adt: usize, index: usize, ty: Value) -> Value {
    json!({"kind":{"Projection":[base,{"Field":[{"Adt":[adt,null]},index]}]},"ty":ty})
}

fn variant_field(base: Value, adt: usize, variant: usize, ty: Value) -> Value {
    let mut place = field(base, adt, 0, ty);
    place["kind"]["Projection"][1]["Field"][0]["Adt"][1] = json!(variant);
    place
}

fn followup_local(document: &mut Value, type_node: usize) -> Value {
    let locals = document["translated"]["fun_decls"][20]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    let index = locals.len();
    let ty = json!({"Deduplicated":type_node});
    locals.push(json!({"index":index,"name":null,"ty":ty}));
    local(index, ty)
}

fn insert_followup_assignment(
    document: &mut Value,
    after: usize,
    id: usize,
    place: Value,
    rvalue: Value,
) {
    let mut assign = followup_statement(document, 648).clone();
    assign["id"] = json!(id);
    assign["kind"] = json!({"Assign":[place,rvalue]});
    insert_followup_after(document, after, assign);
}

fn zero() -> Value {
    json!({"Const":{"kind":{"Literal":{"Scalar":{"Unsigned":["U32","0"]}}},"ty":{"Deduplicated":445}}})
}

fn ok_zero(error_type_node: usize) -> Value {
    json!({"Aggregate":[
        {"Adt":[{"id":{"Adt":12},"generics":{"regions":[],"types":[{"Deduplicated":445},{"Deduplicated":error_type_node}],"const_generics":[],"trait_refs":[]}},0,null]},
        [zero()]
    ]})
}

fn add_usize_max_contact(document: &mut Value) -> usize {
    const USIZE_TYPE_NODE: usize = 100_000;
    document["usize_max_type"] = json!({
        "HashConsedValue":[USIZE_TYPE_NODE,{"Literal":{"UInt":"Usize"}}]
    });
    let usize_type = json!({"Deduplicated":USIZE_TYPE_NODE});
    let initializer_id = document["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .len();
    let global_id = document["translated"]["global_decls"]
        .as_array()
        .unwrap()
        .len();

    {
        let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
        let mut initializer = functions[33].clone();
        references_only(&mut initializer);
        initializer["def_id"] = json!(initializer_id);
        initializer["is_global_initializer"] = json!(global_id);
        initializer["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] = usize_type.clone();
        initializer["signature"]["output"] = usize_type.clone();
        functions.push(initializer);
    }

    {
        let globals = document["translated"]["global_decls"]
            .as_array_mut()
            .unwrap();
        let mut global = globals[2].clone();
        references_only(&mut global);
        global["def_id"] = json!(global_id);
        global["ty"] = usize_type.clone();
        global["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] = usize_type.clone();
        global["value"]["ty"] = usize_type;
        global["value"]["kind"]["Call"][0]["kind"]["Fun"]["Regular"] = json!(initializer_id);
        globals.push(global);
    }
    global_id
}

// Cloning declarations must reuse type nodes rather than define their shared IDs twice.
fn references_only(value: &mut Value) {
    if let Some(parts) = value.get("HashConsedValue") {
        *value = json!({"Deduplicated":parts[0]});
        return;
    }
    match value {
        Value::Object(map) => {
            for value in map.values_mut() {
                references_only(value);
            }
        }
        Value::Array(values) => {
            for value in values {
                references_only(value);
            }
        }
        _ => {}
    }
}

#[test]
fn actual_retained_owner_flow_is_admitted_and_coupled() {
    let document = original();
    let report = check(&document).unwrap();
    assert_eq!(report.functions.len(), 8);
    assert_eq!(report.sources.len(), 2);
    assert_eq!(report.summaries[0].name, "core::option::Option::is_none");
    assert_eq!(report.summaries[1].name, "core::num::u32::MAX");
    let followup = report
        .functions
        .iter()
        .find(|f| f.name == "shared_bounds::SharedBounds::invoke_with_followup")
        .unwrap();
    assert_eq!(followup.declaration, 20);
    assert_eq!(followup.branch_arms, 4);
    assert_eq!(followup.normal_returns, 3);
    assert!(report.functions.iter().all(|f| f.normal_returns > 0));
    let contact = inspect(
        LlbcDocument::try_from(ORIGINAL).unwrap(),
        &sources(&document),
    )
    .unwrap();
    assert_eq!(contact.document().as_str(), ORIGINAL);
    assert_eq!(contact.report().document_sha256, hash(ORIGINAL.as_bytes()));

    let certificate = contact.followup();
    assert_eq!(
        certificate.document_sha256(),
        contact.report().document_sha256
    );
    assert_eq!(
        (
            certificate.caller(),
            certificate.callee(),
            certificate.entry_block()
        ),
        (20, 18, 221)
    );
    let canonical = |variant, arm_block| FollowupArm {
        switch_block: 221,
        switch_statement: 681,
        variant,
        arm_block,
    };
    let side = |variant, arm_block| FollowupArm {
        switch_block: 209,
        switch_statement: 671,
        variant,
        arm_block,
    };
    for (route, (tag, canonical, side)) in certificate.routes().iter().zip([
        (FollowupRouteTag::CanonicalOk, canonical(0, 201), None),
        (
            FollowupRouteTag::CanonicalErrLeft,
            canonical(1, 209),
            Some(side(0, 203)),
        ),
        (
            FollowupRouteTag::CanonicalErrRight,
            canonical(1, 209),
            Some(side(1, 205)),
        ),
    ]) {
        assert_eq!(
            *route,
            FollowupRoute {
                tag,
                first: FollowupCall {
                    block: 221,
                    statement: 631,
                    reply_local: 5
                },
                canonical,
                side,
                second: FollowupCall {
                    block: 221,
                    statement: 694,
                    reply_local: 20
                },
                return_block: 221,
                return_statement: 721,
            }
        );
    }
}

#[test]
fn actual_joined_observer_envelope_preserves_all_owned_flow_contacts() {
    const DIGEST: &str = "b6ad573809c11a7d7d9b2117c2206db0b00211b508dcf047d9343480ef4a639c";
    let document: Value = serde_json::from_str(JOINED_OBSERVER).unwrap();
    let bindings = sources(&document);
    // Inspect the exact retained bytes, including their final newline. The
    // additional Intuit bodies remain outside the eight inspected roles.
    let contact = inspect(LlbcDocument::try_from(JOINED_OBSERVER).unwrap(), &bindings).unwrap();
    assert_eq!(contact.document().as_str(), JOINED_OBSERVER);
    assert_eq!(hash(JOINED_OBSERVER.as_bytes()), DIGEST);
    let report = contact.report();
    assert_eq!(report.document_sha256, DIGEST);
    assert_eq!(JOINED_OBSERVER.len(), 1_845_799);
    for (table, count) in [
        ("type_decls", 35),
        ("fun_decls", 73),
        ("global_decls", 6),
        ("files", 28),
    ] {
        assert_eq!(
            document["translated"][table].as_array().unwrap().len(),
            count
        );
    }

    let mut functions: Vec<_> = report
        .functions
        .iter()
        .map(|function| (function.name, function.declaration))
        .collect();
    functions.sort_unstable();
    let mut expected = [
        ("shared_bounds::SharedBounds::invoke", 22),
        ("shared_bounds::Reply::into_owner", 18),
        ("shared_bounds::SharedBounds::invoke_twice", 23),
        ("shared_bounds::SharedBounds::invoke_with_followup", 24),
        ("bounds::Bounds::lower", 40),
        ("bounds::Bounds::upper", 43),
        ("bounds::Bounds::try_update", 42),
        ("bounds_contract::try_bounds", 44),
    ];
    expected.sort_unstable();
    assert_eq!(functions, expected);
    assert!(report.functions.iter().all(|function| {
        function.normal_returns > 0 && function.instructions > 0 && function.body_sha256.len() == 64
    }));
    assert_eq!(report.sources.len(), bindings.len());
    for (source, binding) in report.sources.iter().zip(bindings) {
        assert_eq!(source.path, binding.path);
        assert_eq!(source.sha256, hash(binding.contents.as_bytes()));
        let embedded = &document["translated"]["files"][source.file];
        assert_eq!(embedded["contents"].as_str(), Some(binding.contents));
    }
    assert_eq!(report.summaries.len(), 2);
    assert_eq!(report.summaries[0].name, "core::option::Option::is_none");
    assert_eq!(report.summaries[0].declaration, 41);
    assert_eq!(report.summaries[1].name, "core::num::u32::MAX");
    assert_eq!(report.summaries[1].declaration, 57);
    let certificate = contact.followup();
    assert_eq!(
        (
            certificate.caller(),
            certificate.callee(),
            certificate.entry_block()
        ),
        (24, 22, 316)
    );
    assert_eq!(certificate.document_sha256(), DIGEST);
    for route in certificate.routes() {
        assert_eq!(
            (
                route.first.statement,
                route.second.statement,
                route.return_statement
            ),
            (1083, 1146, 1173)
        );
    }
}

#[test]
fn followup_routes_follow_reindexed_coordinates_and_reordered_arms() {
    fn reindex(value: &mut Value) {
        if value.get("span").is_some()
            && let Some(id) = value["id"].as_u64()
        {
            value["id"] = json!(id + 1000);
        }
        // Exchange the two Reply temporary slots, including their cleanup uses.
        for key in ["Local", "StorageLive", "StorageDead"] {
            if let Some(local) = value.get_mut(key) {
                match local.as_u64() {
                    Some(5) => *local = json!(20),
                    Some(20) => *local = json!(5),
                    _ => {}
                }
            }
        }
        match value {
            Value::Object(map) => map.values_mut().for_each(reindex),
            Value::Array(items) => items.iter_mut().for_each(reindex),
            _ => {}
        }
    }

    let mut document = original();
    // A checked copy of the first invocation's side is the same scrutinee.
    let side = followup_statement(&mut document, 671)["kind"]["Switch"]["Match"][0].clone();
    let side_local = local(16, json!({"Deduplicated":589}));
    followup_statement(&mut document, 663)["kind"] =
        json!({"Assign":[side_local,{"Use":[{"Copy":side},"Yes"]}]});
    followup_statement(&mut document, 671)["kind"]["Switch"]["Match"][0] = side_local;
    for statement in [681, 671] {
        followup_statement(&mut document, statement)["kind"]["Switch"]["Match"][1]
            .as_array_mut()
            .unwrap()
            .reverse();
    }
    let body = &mut document["translated"]["fun_decls"][20]["body"]["Structured"];
    let locals = body["locals"]["locals"].as_array_mut().unwrap();
    locals.swap(5, 20);
    for index in [5, 20] {
        locals[index]["index"] = json!(index);
    }
    reindex(&mut body["body"]);

    let text = serde_json::to_string(&document).unwrap();
    let contact = inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &sources(&document),
    )
    .unwrap();
    let certificate = contact.followup();
    assert_eq!(certificate.entry_block(), 1221);
    for (route, (tag, canonical_block, side_block)) in certificate.routes().iter().zip([
        (FollowupRouteTag::CanonicalOk, 1201, None),
        (FollowupRouteTag::CanonicalErrLeft, 1209, Some(1203)),
        (FollowupRouteTag::CanonicalErrRight, 1209, Some(1205)),
    ]) {
        assert_eq!(route.tag, tag);
        assert_eq!(route.canonical.arm_block, canonical_block);
        assert_eq!(route.side.map(|arm| arm.arm_block), side_block);
        assert_eq!(
            route.first,
            FollowupCall {
                block: 1221,
                statement: 1631,
                reply_local: 20
            }
        );
        assert_eq!(
            route.second,
            FollowupCall {
                block: 1221,
                statement: 1694,
                reply_local: 5
            }
        );
        assert_eq!((route.return_block, route.return_statement), (1221, 1721));
    }
}

#[test]
fn followup_records_enclosing_side_switch_after_an_early_ok_return() {
    let mut document = original();
    let body = document["translated"]["fun_decls"][20]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let canonical = body
        .iter()
        .position(|statement| statement["id"] == 681)
        .unwrap();
    let mut ok_tail = body[canonical + 1..].to_vec();
    let renumber =
        |location: &mut Value| location["id"] = json!(location["id"].as_u64().unwrap() + 1000);
    for statement in &mut ok_tail {
        references_only(statement);
        renumber(statement);
        if let Some(cleanup) = statement.pointer_mut("/kind/Call/on_unwind") {
            renumber(cleanup);
            for instruction in cleanup["statements"].as_array_mut().unwrap() {
                renumber(instruction);
            }
        }
    }
    let arms = &mut body[canonical]["kind"]["Switch"]["Match"][1];
    let ok = arms[0][1]["statements"].as_array_mut().unwrap();
    let ok_len = ok.len();
    ok.extend(ok_tail);
    let err = arms[1][1]["statements"].as_array_mut().unwrap();
    let side = err
        .iter()
        .position(|statement| statement["id"] == 671)
        .unwrap();
    let err_tail = err.split_off(side);
    body.splice(canonical + 1..canonical + 1, err_tail);

    let text = serde_json::to_string(&document).unwrap();
    let contact = inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &sources(&document),
    )
    .unwrap();
    let [ok, left, right] = contact.followup().routes();
    assert_eq!((ok.return_block, ok.return_statement), (201, 1721));
    assert_eq!(
        ok.second,
        FollowupCall {
            block: 201,
            statement: 1694,
            reply_local: 20
        }
    );
    assert!(ok.side.is_none());
    for (route, (tag, variant, arm_block)) in [left, right].into_iter().zip([
        (FollowupRouteTag::CanonicalErrLeft, 0, 203),
        (FollowupRouteTag::CanonicalErrRight, 1, 205),
    ]) {
        assert_eq!(route.tag, tag);
        assert_eq!(route.canonical.arm_block, 209);
        assert_eq!(
            route.side,
            Some(FollowupArm {
                switch_block: 221,
                switch_statement: 671,
                variant,
                arm_block
            })
        );
        assert_eq!(
            route.second,
            FollowupCall {
                block: 221,
                statement: 694,
                reply_local: 20
            }
        );
        assert_eq!((route.return_block, route.return_statement), (221, 721));
    }

    followup_statement(&mut document, 681)["kind"]["Switch"]["Match"][1][0][1]["statements"]
        .as_array_mut()
        .unwrap()
        .truncate(ok_len);
    refusal(&document, Reason::ControlFlow, Some(20), Some(671));
}

#[test]
fn followup_role_is_required_and_unambiguous_in_the_current_profile() {
    let mut document = original();
    document["translated"]["fun_decls"][20]["item_meta"]["name"][3] =
        json!({"Ident":["missing_followup",0]});
    refusal(&document, Reason::Declaration, None, None);

    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let mut duplicate = functions[20].clone();
    references_only(&mut duplicate);
    duplicate["def_id"] = json!(functions.len());
    functions.push(duplicate);
    refusal(&document, Reason::Declaration, None, None);
}

#[test]
fn followup_switches_refuse_well_typed_foreign_scrutinees() {
    let mut document = original();
    // The entry request is not the request in the first returned invocation.
    followup_statement(&mut document, 671)["kind"]["Switch"]["Match"][0] = field(
        local(2, json!({"Deduplicated":601})),
        5,
        0,
        json!({"Deduplicated":589}),
    );
    refusal(&document, Reason::ControlFlow, Some(20), Some(671));

    let mut document = original();
    let fake = followup_local(&mut document, 658);
    insert_followup_assignment(&mut document, 641, 2000, fake.clone(), ok_zero(657));
    followup_statement(&mut document, 681)["kind"]["Switch"]["Match"][0] = fake;
    refusal(&document, Reason::ControlFlow, Some(20), Some(681));
}

#[test]
fn followup_first_call_requires_the_actual_entry_request() {
    let mut document = original();
    let mut reconstructed = followup_statement(&mut document, 653)["kind"]["Assign"][1].clone();
    let request = local(2, json!({"Deduplicated":601}));
    for (index, ty) in [589, 445, 445, 445].into_iter().enumerate() {
        reconstructed["Aggregate"][1][index] =
            json!({"Copy":field(request.clone(), 5, index, json!({"Deduplicated":ty}))});
    }
    followup_statement(&mut document, 625)["kind"]["Assign"][1] = reconstructed;
    refusal(&document, Reason::Call, Some(20), Some(631));
}

#[test]
fn followup_instantiates_both_calls_without_extra_arguments() {
    for (statement, argument, value) in [
        (631, "types", json!({"Deduplicated":445})),
        (694, "regions", json!({"Body":0})),
    ] {
        let mut document = original();
        followup_statement(&mut document, statement)["kind"]["Call"]["call"]["func"]["Regular"]
            ["generics"][argument].as_array_mut().unwrap().push(value);
        refusal(&document, Reason::Type, Some(20), Some(statement));
    }
}

#[test]
fn followup_return_requires_the_actual_invocations_in_order() {
    let mut document = original();
    followup_statement(&mut document, 708)["kind"]["Assign"][1]["Aggregate"][1]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    refusal(&document, Reason::OwnerOrigin, Some(20), Some(708));

    let mut document = original();
    let first = local(3, json!({"Deduplicated":660}));
    followup_statement(&mut document, 703)["kind"]["Assign"][1] = json!({"Aggregate":[
        {"Adt":[{"id":{"Adt":8},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}},null,null]},
        [
            {"Copy":field(first.clone(), 8, 0, json!({"Deduplicated":601}))},
            {"Copy":field(first.clone(), 8, 1, json!({"Deduplicated":624}))},
            {"Move":field(first, 8, 2, json!({"Deduplicated":658}))}
        ]
    ]});
    refusal(&document, Reason::OwnerOrigin, Some(20), Some(708));
}

#[test]
fn followup_wrong_first_or_second_receiver_and_foreign_reply_owner_are_refused() {
    for (statement, local) in [(623, 4), (686, 1), (707, 4)] {
        let mut document = original();
        followup_statement(&mut document, statement)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]
            ["Local"] = json!(local);
        refusal(&document, Reason::OwnerOrigin, Some(20), Some(statement));
    }
    let mut document = original();
    followup_statement(&mut document, 637)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"]
        [0]["kind"]["Local"] = json!(20);
    refusal(&document, Reason::OwnerOrigin, Some(20), Some(637));
}

#[test]
fn followup_owned_operands_require_moves_at_both_calls_and_final_return() {
    for statement in [623, 686, 707] {
        let mut document = original();
        let operand =
            &mut followup_statement(&mut document, statement)["kind"]["Assign"][1]["Use"][0];
        let place = operand["Move"].take();
        *operand = json!({"Copy":place});
        refusal(&document, Reason::Move, Some(20), Some(statement));
    }
}

#[test]
fn followup_constructed_equal_invocation_cannot_spoof_the_first_borrow_origin() {
    let mut document = original();
    let invocation = field(
        local(5, json!({"Deduplicated":665})),
        9,
        0,
        json!({"Deduplicated":660}),
    );
    let from = |index, ty, kind: &str| {
        let place = field(invocation.clone(), 8, index, ty);
        json!({kind:place})
    };
    followup_statement(&mut document, 635)["kind"]["Assign"][1] = json!({"Aggregate":[
        {"Adt":[{"id":{"Adt":8},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}},null,null]},
        [from(0,json!({"Deduplicated":601}),"Copy"),from(1,json!({"Deduplicated":624}),"Copy"),from(2,json!({"Deduplicated":658}),"Move")]
    ]});
    refusal(&document, Reason::Alias, Some(20), Some(641));
}

#[test]
fn followup_second_invocation_canonical_borrow_is_outside_the_first_read_fragment() {
    let mut document = original();
    let mut borrow = followup_statement(&mut document, 641).clone();
    borrow["id"] = json!(2000);
    borrow["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]["kind"]["Local"] =
        json!(18);
    insert_followup_after(&mut document, 700, borrow);
    refusal(&document, Reason::Alias, Some(20), Some(2000));
}

#[test]
fn followup_borrow_of_first_request_scalar_is_refused() {
    let mut document = original();
    followup_statement(&mut document, 644)["kind"]["Assign"][1]["Ref"]["place"] = field(
        field(
            local(3, json!({"Deduplicated":660})),
            8,
            0,
            json!({"Deduplicated":601}),
        ),
        5,
        1,
        json!({"Deduplicated":445}),
    );
    refusal(&document, Reason::Alias, Some(20), Some(644));
}

#[test]
fn followup_canonical_result_and_payload_borrows_are_immutable() {
    for (statement, local) in [(641, 9), (644, 10), (661, 15)] {
        let mut document = original();
        document["translated"]["fun_decls"][20]["body"]["Structured"]["locals"]["locals"][local]
            ["ty"]["HashConsedValue"][1]["Ref"][2] = json!("Mut");
        followup_statement(&mut document, statement)["kind"]["Assign"][1]["Ref"]["kind"] =
            json!("Mut");
        refusal(&document, Reason::Alias, Some(20), Some(statement));
    }
}

#[test]
fn followup_canonical_payload_projection_requires_the_selected_variant() {
    for statement in [648, 2000] {
        let mut document = original();
        let mut err =
            followup_statement(&mut document, 661)["kind"]["Assign"][1]["Ref"]["place"].clone();
        let alias = followup_local(&mut document, 1099);
        let borrow = &mut err["kind"]["Projection"][0]["kind"]["Projection"][0];
        insert_followup_assignment(
            &mut document,
            641,
            2001,
            alias.clone(),
            json!({"Use":[{"Copy":borrow},"Yes"]}),
        );
        *borrow = alias;
        let previous_lower = field(err, 13, 0, json!({"Deduplicated":445}));
        let mut read = followup_statement(&mut document, 648).clone();
        read["id"] = json!(statement);
        read["kind"]["Assign"][1] = json!({"Use":[{"Copy":previous_lower},"Yes"]});
        if statement == 648 {
            *followup_statement(&mut document, 648) = read;
        } else {
            insert_followup_after(&mut document, 2001, read);
        }
        refusal(&document, Reason::ControlFlow, Some(20), Some(statement));
    }
}

#[test]
fn followup_constructed_ok_cannot_supply_an_err_payload() {
    let mut document = original();
    let result = followup_local(&mut document, 658);
    insert_followup_assignment(&mut document, 641, 2000, result.clone(), ok_zero(657));
    let err = variant_field(result, 12, 1, json!({"Deduplicated":657}));
    let lower = field(err, 13, 0, json!({"Deduplicated":445}));
    followup_statement(&mut document, 648)["kind"]["Assign"][1] =
        json!({"Use":[{"Copy":lower},"Yes"]});
    refusal(&document, Reason::ControlFlow, Some(20), Some(648));
}

#[test]
fn followup_enum_copy_retains_the_constructor_variant() {
    let mut document = original();
    let constructed = followup_local(&mut document, 1306);
    let copied = followup_local(&mut document, 1306);
    insert_followup_assignment(&mut document, 641, 2000, constructed.clone(), ok_zero(445));
    insert_followup_assignment(
        &mut document,
        2000,
        2001,
        copied.clone(),
        json!({"Use":[{"Copy":constructed},"Yes"]}),
    );
    for variant in [0, 1] {
        let lower = variant_field(copied.clone(), 12, variant, json!({"Deduplicated":445}));
        followup_statement(&mut document, 648)["kind"]["Assign"][1] =
            json!({"Use":[{"Copy":lower},"Yes"]});
        if variant == 0 {
            assert!(check(&document).is_ok());
        } else {
            refusal(&document, Reason::ControlFlow, Some(20), Some(648));
        }
    }
}

#[test]
fn followup_refuses_variant_fields_from_unknown_call_results() {
    let document = original();
    let second = local(18, json!({"Deduplicated":660}));
    let canonical = field(second.clone(), 8, 2, json!({"Deduplicated":658}));
    let decision = field(second, 8, 1, json!({"Deduplicated":624}));
    for (payload_type, place) in [
        (
            445,
            variant_field(canonical, 12, 0, json!({"Deduplicated":445})),
        ),
        (
            613,
            variant_field(decision, 7, 1, json!({"Deduplicated":613})),
        ),
    ] {
        let mut document = document.clone();
        let destination = followup_local(&mut document, payload_type);
        insert_followup_assignment(
            &mut document,
            700,
            2000,
            destination,
            json!({"Use":[{"Copy":place},"Yes"]}),
        );
        refusal(&document, Reason::ControlFlow, Some(20), Some(2000));
    }
}

#[test]
fn enum_declarations_require_one_layout_tag() {
    let mut document = original();
    let layout = &mut document["translated"]["type_decls"][12]["kind"];
    layout["Struct"] = layout["Enum"][0]["fields"].clone();
    references_only(&mut layout["Struct"]);
    refusal(&document, Reason::Encoding, None, None);
}

#[test]
fn followup_projected_canonical_write_is_refused() {
    let mut document = original();
    let place = json!({"kind":{"Projection":[local(10,json!({"Deduplicated":1102})),"Deref"]},"ty":{"Deduplicated":445}});
    followup_statement(&mut document, 648)["kind"]["Assign"] =
        json!([place,{"Use":[zero(),"Yes"]}]);
    refusal(&document, Reason::Footprint, Some(20), Some(648));
}

#[test]
fn followup_canonical_and_side_matches_retain_every_arm() {
    for statement in [681, 671] {
        let mut document = original();
        followup_statement(&mut document, statement)["kind"]["Switch"]["Match"][1]
            .as_array_mut()
            .unwrap()
            .pop();
        refusal(&document, Reason::ControlFlow, Some(20), Some(statement));
    }
}

#[test]
fn followup_nonreturning_branch_and_missing_final_return_are_refused() {
    let mut document = original();
    followup_statement(&mut document, 644)["kind"] = json!("UnwindResume");
    refusal(&document, Reason::ControlFlow, Some(20), Some(644));
    let mut document = original();
    document["translated"]["fun_decls"][20]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .pop();
    refusal(&document, Reason::ControlFlow, Some(20), None);
}

#[test]
fn followup_unreviewed_owned_call_is_refused_at_the_actual_call() {
    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let id = functions.len();
    let mut foreign = functions[18].clone();
    references_only(&mut foreign);
    foreign["def_id"] = json!(id);
    foreign["item_meta"]["name"][3] = json!({"Ident":["unreviewed_invoke",0]});
    functions.push(foreign);
    followup_statement(&mut document, 631)["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
        ["Regular"] = json!(id);
    refusal(&document, Reason::OwnerOrigin, Some(20), Some(631));
}

#[test]
fn followup_third_owner_call_is_refused() {
    let mut document = original();
    let mut call = followup_statement(&mut document, 694).clone();
    call["id"] = json!(2004);
    call["kind"]["Call"]["call"]["args"] = json!([
        {"Move":local(19,json!({"Deduplicated":566}))},
        {"Copy":local(2,json!({"Deduplicated":601}))}
    ]);
    let cleanup = &mut call["kind"]["Call"]["on_unwind"];
    cleanup["id"] = json!(2000);
    for (i, instruction) in cleanup["statements"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .enumerate()
    {
        instruction["id"] = json!(2001 + i);
    }
    insert_followup_after(&mut document, 700, call);
    refusal(&document, Reason::Call, Some(20), Some(2004));
}

#[test]
fn followup_request_selection_remains_a_generated_theorem_obligation() {
    let mut document = original();
    followup_statement(&mut document, 648)["kind"]["Assign"][1] = json!({"Use":[
        {"Copy":field(local(2,json!({"Deduplicated":601})),5,1,json!({"Deduplicated":445}))},"Yes"
    ]});
    assert!(check(&document).is_ok());
}

#[test]
fn u32_max_named_identity_type_and_initializer_contacts_are_strict() {
    let mut document = original();
    document["translated"]["global_decls"][2]["item_meta"]["name"][3] =
        json!({"Ident":["OTHER",0]});
    refusal(&document, Reason::Declaration, None, None);
    let mut document = original();
    document["translated"]["global_decls"][2]["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] =
        json!({"Deduplicated":941});
    refusal(&document, Reason::Type, None, None);
    let mut document = original();
    document["translated"]["global_decls"][2]["ty"] = json!({"Deduplicated":941});
    refusal(&document, Reason::Type, None, None);
    let mut document = original();
    document["translated"]["global_decls"][2]["value"]["kind"]["Call"][0]["kind"]["Fun"]["Regular"] =
        json!(27);
    refusal(&document, Reason::Declaration, None, None);
    let mut document = original();
    document["translated"]["fun_decls"][33]["is_global_initializer"] = json!(1);
    refusal(&document, Reason::Declaration, None, None);
    let mut document = original();
    document["translated"]["fun_decls"][33]["signature"]["inputs"] = json!([{"Deduplicated":445}]);
    refusal(&document, Reason::Type, None, None);
    let mut document = original();
    document["translated"]["fun_decls"][33]["signature"]["output"] = json!({"Deduplicated":941});
    refusal(&document, Reason::Type, None, None);
}

#[test]
fn unrelated_usize_max_is_ignored_but_cannot_supply_an_owned_flow_scalar() {
    let mut document = original();
    let usize_global = add_usize_max_contact(&mut document);
    assert_eq!(
        usize_global,
        document["translated"]["global_decls"]
            .as_array()
            .unwrap()
            .len()
            - 1
    );
    assert!(check(&document).is_ok());

    let mut document = original();
    let usize_global = add_usize_max_contact(&mut document);
    followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2]["Copy"]["kind"]
        ["Global"]["id"] = json!(usize_global);
    refusal(&document, Reason::Declaration, Some(20), Some(674));
}

#[test]
fn u32_max_global_and_initializer_declarations_must_be_unambiguous() {
    let mut document = original();
    let globals = document["translated"]["global_decls"]
        .as_array_mut()
        .unwrap();
    let mut duplicate = globals[2].clone();
    references_only(&mut duplicate);
    duplicate["def_id"] = json!(globals.len());
    globals.push(duplicate);
    refusal(&document, Reason::Declaration, None, None);
    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let mut duplicate = functions[33].clone();
    references_only(&mut duplicate);
    duplicate["def_id"] = json!(functions.len());
    functions.push(duplicate);
    refusal(&document, Reason::Declaration, None, None);
}

#[test]
fn followup_scalar_constant_operand_requires_named_typed_copy() {
    let mut document = original();
    followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2]["Copy"]["kind"]
        ["Global"]["id"] = json!(0);
    refusal(&document, Reason::Declaration, Some(20), Some(674));
    let mut document = original();
    let operand =
        &mut followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2];
    let place = operand["Copy"].take();
    *operand = json!({"Move":place});
    refusal(&document, Reason::Move, Some(20), Some(674));
    let mut document = original();
    followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2]["Copy"]["ty"] =
        json!({"Deduplicated":941});
    refusal(&document, Reason::Type, Some(20), Some(674));
}

#[test]
fn global_references_writes_and_projections_are_outside_the_scalar_read_contact() {
    let original = original();
    let mut document = original.clone();
    let global =
        followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2]["Copy"]
            .clone();
    followup_statement(&mut document, 644)["kind"]["Assign"][1]["Ref"]["place"] = global.clone();
    refusal(&document, Reason::Alias, Some(20), Some(644));
    let mut document = original.clone();
    followup_statement(&mut document, 648)["kind"]["Assign"][0] = global.clone();
    refusal(&document, Reason::Alias, Some(20), Some(648));
    let mut document = original;
    followup_statement(&mut document, 674)["kind"]["Assign"][1]["Aggregate"][1][2]["Copy"] =
        field(global, 13, 0, json!({"Deduplicated":445}));
    refusal(&document, Reason::Alias, Some(20), Some(674));
}

#[test]
fn copied_final_owner_is_refused_at_its_original_statement() {
    let mut document = original();
    let s = statement(&mut document, 18, 40);
    let place = s["kind"]["Assign"][1]["Use"][0]["Move"].take();
    s["kind"]["Assign"][1]["Use"][0] = json!({"Copy":place});
    let expected = s["id"].as_u64().unwrap() as usize;
    let error = check(&document).unwrap_err();
    assert_eq!(
        error,
        Error {
            reason: Reason::Move,
            function: Some(18),
            statement: Some(expected)
        }
    );
}

#[test]
fn fresh_allowance_call_is_origin_refusal_before_unrelated_call_shape() {
    let mut document = original();
    let s = statement(&mut document, 18, 29);
    s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] = json!(4);
    let expected = s["id"].as_u64().unwrap() as usize;
    let error = check(&document).unwrap_err();
    assert_eq!(
        error,
        Error {
            reason: Reason::OwnerOrigin,
            function: Some(18),
            statement: Some(expected)
        }
    );
}

#[test]
fn actual_same_value_fresh_grant_is_refused_and_location_is_coupled() {
    let document: Value = serde_json::from_str(FRESH_ALLOWANCE).unwrap();
    let input = LlbcDocument::try_from(FRESH_ALLOWANCE).unwrap();
    let supplied = sources(&document);
    let error = inspect(input, &supplied).unwrap_err();
    assert_eq!(
        error,
        Error {
            reason: Reason::OwnerOrigin,
            function: Some(18),
            statement: Some(565)
        }
    );
    let contact = locate_rejection(input, &supplied, &error).unwrap();
    let actual =
        &document["translated"]["fun_decls"][18]["body"]["Structured"]["body"]["statements"][47];
    assert_eq!(contact.document().as_str(), FRESH_ALLOWANCE);
    assert_eq!(
        contact.report().document_sha256,
        hash(FRESH_ALLOWANCE.as_bytes())
    );
    assert_eq!(contact.report().function, 18);
    assert_eq!(contact.report().name, "shared_bounds::SharedBounds::invoke");
    assert_eq!(contact.report().statement, 565);
    assert_eq!(contact.report().span, actual["span"]);
    assert_eq!(
        contact.report().instruction_sha256,
        hash(&serde_json::to_vec(actual).unwrap())
    );
}

#[test]
fn rejection_location_refuses_nonexistent_and_cleanup_only_statements() {
    let document = original();
    let input = LlbcDocument::try_from(ORIGINAL).unwrap();
    let supplied = sources(&document);
    let cleanup = document["translated"]["fun_decls"][18]["body"]["Structured"]["body"]["statements"][29]["kind"]["Call"]["on_unwind"]["statements"].as_array().unwrap().last().unwrap()["id"].as_u64().unwrap() as usize;
    for statement in [usize::MAX, cleanup] {
        let error = Error {
            reason: Reason::OwnerOrigin,
            function: Some(18),
            statement: Some(statement),
        };
        assert_eq!(
            locate_rejection(input, &supplied, &error)
                .unwrap_err()
                .reason,
            Reason::Declaration
        );
    }
}

#[test]
fn rejection_location_refuses_other_reason_or_function_or_missing_statement() {
    let document = original();
    let input = LlbcDocument::try_from(ORIGINAL).unwrap();
    let normal = Error {
        reason: Reason::OwnerOrigin,
        function: Some(18),
        statement: Some(551),
    };
    assert!(locate_rejection(input, &sources(&document), &normal).is_ok());
    for error in [
        Error {
            reason: Reason::Move,
            function: Some(18),
            statement: Some(551),
        },
        Error {
            reason: Reason::OwnerOrigin,
            function: Some(19),
            statement: Some(551),
        },
        Error {
            reason: Reason::OwnerOrigin,
            function: Some(18),
            statement: None,
        },
    ] {
        assert_eq!(
            locate_rejection(input, &sources(&document), &error)
                .unwrap_err()
                .reason,
            Reason::Declaration
        );
    }
}

#[test]
fn earlier_receiver_replacement_is_refused() {
    let mut document = original();
    let s = statement(&mut document, 18, 1);
    s["kind"] = json!({"Assign":[local(1,json!({"Deduplicated":566})),{"Use":[{"Move":local(43,json!({"Deduplicated":566}))},"Yes"]}]});
    refusal(&document, Reason::OwnerOrigin, Some(18), Some(354));
}

#[test]
fn allowance_and_bounds_projected_replacement_are_refused() {
    for (index, adt) in [(0, 11), (2, 0)] {
        let mut document = original();
        let place = field(
            local(1, json!({"Deduplicated":566})),
            1,
            index,
            json!({"Adt":{"id":{"Adt":adt},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}}),
        );
        statement(&mut document, 18, 1)["kind"] =
            json!({"Assign":[place.clone(),{"Use":[{"Move":place},"Yes"]}]});
        refusal(&document, Reason::OwnerOrigin, Some(18), Some(354));
    }
}

#[test]
fn copied_bounds_operand_is_refused() {
    let mut document = original();
    let place = field(
        local(1, json!({"Deduplicated":566})),
        1,
        0,
        json!({"Deduplicated":470}),
    );
    statement(&mut document, 18, 1)["kind"] =
        json!({"Assign":[place.clone(),{"Use":[{"Copy":place},"Yes"]}]});
    refusal(&document, Reason::Move, Some(18), Some(354));
}

#[test]
fn foreign_reply_owner_and_wrong_second_receiver_are_refused() {
    let mut document = original();
    statement(&mut document, 19, 12)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"]
        [0]["kind"]["Local"] = json!(11);
    refusal(&document, Reason::OwnerOrigin, Some(19), Some(581));
    let mut document = original();
    statement(&mut document, 19, 16)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] =
        json!(1);
    refusal(&document, Reason::OwnerOrigin, Some(19), Some(585));
}

#[test]
fn copied_mutable_call_reference_is_refused() {
    let mut document = original();
    let operand = &mut statement(&mut document, 18, 29)["kind"]["Call"]["call"]["args"][0];
    let place = operand["Move"].take();
    *operand = json!({"Copy":place});
    refusal(&document, Reason::Move, Some(18), Some(487));
}

#[test]
fn aliased_canonical_endpoints_are_refused_by_the_callee_footprint() {
    let mut document = original();
    statement(&mut document, 28, 8)["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]
        ["Field"][1] = json!(0);
    refusal(&document, Reason::Footprint, Some(28), Some(869));
}

#[test]
fn projected_endpoint_write_in_invoke_is_refused() {
    let mut document = original();
    let place = field(
        field(
            field(
                local(1, json!({"Deduplicated":566})),
                1,
                0,
                json!({"Deduplicated":470}),
            ),
            11,
            0,
            json!({"Deduplicated":932}),
        ),
        17,
        0,
        json!({"Deduplicated":445}),
    );
    let s =
        &mut statement(&mut document, 18, 34)["kind"]["Switch"]["Match"][1][0][1]["statements"][3];
    let expected = s["id"].as_u64().unwrap() as usize;
    s["kind"]["Assign"][0] = place;
    refusal(&document, Reason::Footprint, Some(18), Some(expected));
}

#[test]
fn unreviewed_same_signature_normal_call_is_refused() {
    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let id = functions.len();
    let mut foreign = functions[27].clone();
    references_only(&mut foreign);
    foreign["def_id"] = json!(id);
    foreign["item_meta"]["name"][3] = json!({"Ident":["unreviewed",0]});
    functions.push(foreign);
    statement(&mut document, 18, 27)["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] =
        json!(id);
    refusal(&document, Reason::Call, Some(18), Some(478));
}

#[test]
fn truncated_match_arm_is_refused_at_its_actual_switch() {
    let mut document = original();
    statement(&mut document, 18, 4)["kind"]["Switch"]["Match"][1]
        .as_array_mut()
        .unwrap()
        .pop();
    refusal(&document, Reason::ControlFlow, Some(18), Some(368));
}

#[test]
fn nonreturning_normal_arm_is_refused() {
    let mut document = original();
    let s =
        &mut statement(&mut document, 18, 4)["kind"]["Switch"]["Match"][1][0][1]["statements"][0];
    let expected = s["id"].as_u64().unwrap() as usize;
    s["kind"] = json!("UnwindResume");
    refusal(&document, Reason::ControlFlow, Some(18), Some(expected));
}

#[test]
fn missing_final_return_is_refused_without_disappearing_a_path() {
    let mut document = original();
    document["translated"]["fun_decls"][19]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .pop();
    refusal(&document, Reason::ControlFlow, Some(19), None);
}

#[test]
fn unsupported_instruction_after_return_is_refused() {
    let mut document = original();
    let statements =
        document["translated"]["fun_decls"][14]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
    let mut dead = statements[1].clone();
    dead["id"] = json!(2000);
    statements.push(dead);
    refusal(&document, Reason::ControlFlow, Some(14), Some(2000));
}

#[test]
fn scalar_debit_value_remains_a_generated_theorem_obligation() {
    let mut document = original();
    statement(&mut document, 18, 34)["kind"]["Switch"]["Match"][1][0][1]["statements"][2]["kind"]
        ["Assign"][1]["BinaryOp"][2] = zero();
    assert!(check(&document).is_ok());
}

#[test]
fn request_scalar_payload_remains_a_generated_theorem_obligation() {
    let mut document = original();
    let arm =
        &mut statement(&mut document, 18, 34)["kind"]["Switch"]["Match"][1][0][1]["statements"];
    let statements = arm.as_array_mut().unwrap();
    let request = statements
        .iter_mut()
        .find(|s| s.pointer("/kind/Assign/0/kind/Local") == Some(&json!(31)))
        .unwrap();
    let request_ty = json!({"Deduplicated":601});
    let from = |index, ty| json!({"Copy":field(local(2,request_ty.clone()),5,index,ty)});
    request["kind"]["Assign"][1] = json!({"Aggregate":[{"Adt":[{"id":{"Adt":5},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}},null,null]},[from(0,json!({"Deduplicated":589})),from(1,json!({"Deduplicated":445})),from(2,json!({"Deduplicated":445})),zero()]]});
    assert!(check(&document).is_ok());
}

#[test]
fn unselected_scalar_class_getter_is_retained_without_policy_admission() {
    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let getter = functions
        .iter_mut()
        .find(|f| {
            f.pointer("/item_meta/name")
                .and_then(Value::as_array)
                .is_some_and(|name| name.last() == Some(&json!({"Ident":["historical_class",0]})))
        })
        .unwrap();
    let instructions = getter["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    // Keep original interner definitions; override the computed scalar credit.
    let mut overwrite = instructions[14].clone();
    references_only(&mut overwrite);
    overwrite["id"] = json!(2000);
    overwrite["kind"]["Assign"][1] = json!({"Use":[zero(),"Yes"]});
    instructions.insert(15, overwrite);
    assert!(check(&document).is_ok());
}

#[test]
fn supplied_source_path_and_bytes_are_bound_exactly() {
    let document = original();
    let mut supplied = sources(&document);
    supplied[0].path = "lifecycle/shared_bounds.rs";
    assert_eq!(
        inspect(LlbcDocument::try_from(ORIGINAL).unwrap(), &supplied)
            .unwrap_err()
            .reason,
        Reason::SourceBinding
    );
    supplied = sources(&document);
    supplied[0].contents = "foreign source";
    assert_eq!(
        inspect(LlbcDocument::try_from(ORIGINAL).unwrap(), &supplied)
            .unwrap_err()
            .reason,
        Reason::SourceBinding
    );
}

#[test]
fn selected_function_must_contact_the_bound_source_file() {
    let mut document = original();
    document["translated"]["fun_decls"][18]["item_meta"]["span"]["data"]["file_id"] = json!(3);
    refusal(&document, Reason::SourceBinding, Some(18), None);
}

#[test]
fn duplicate_json_keys_and_shared_node_ids_are_refused() {
    let document = original();
    let bad = ORIGINAL.replacen("{", "{\"has_errors\":false,", 1);
    assert_eq!(
        inspect(
            LlbcDocument::try_from(bad.as_str()).unwrap(),
            &sources(&document)
        )
        .unwrap_err()
        .reason,
        Reason::Encoding
    );
    let mut document = original();
    document["duplicate_type_node"] =
        document["translated"]["fun_decls"][27]["signature"]["inputs"][0].clone();
    refusal(&document, Reason::Encoding, None, None);
}

#[test]
fn ambiguous_method_is_refused_before_flow() {
    let mut document = original();
    let functions = document["translated"]["fun_decls"].as_array_mut().unwrap();
    let id = functions.len();
    let mut duplicate = functions[14].clone();
    references_only(&mut duplicate);
    duplicate["def_id"] = json!(id);
    functions.push(duplicate);
    refusal(&document, Reason::Declaration, None, None);
}

#[test]
fn input_bytes_and_node_allowances_are_bounded() {
    let document = original();
    let large = " ".repeat(MAX_BYTES + 1);
    assert_eq!(
        inspect(
            LlbcDocument::try_from(large.as_str()).unwrap(),
            &sources(&document)
        )
        .unwrap_err()
        .reason,
        Reason::Limit
    );
    let mut document = original();
    document["excess_nodes"] = json!(vec![false; MAX_NODES]);
    refusal(&document, Reason::Limit, None, None);
}

#[test]
fn encoded_document_depth_has_its_own_inclusive_128_level_cap() {
    fn with_depth(levels: usize) -> Value {
        let mut document = original();
        let mut nested = json!(null);
        for _ in 0..levels {
            nested = json!([nested]);
        }
        document["encoded_depth"] = nested;
        document
    }

    // The document root is depth zero; the added field value is depth one.
    let exact = with_depth(MAX_ENCODED_DOCUMENT_DEPTH - 1);
    assert!(model::Nodes::new(&exact).is_ok());

    let excessive = with_depth(MAX_ENCODED_DOCUMENT_DEPTH);
    assert_eq!(
        model::Nodes::new(&excessive).err().unwrap().reason,
        Reason::Limit
    );
}

#[test]
fn local_allowance_is_bounded_before_execution() {
    let mut document = original();
    let locals = document["translated"]["fun_decls"][14]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    while locals.len() <= MAX_LOCALS {
        let mut next = locals[0].clone();
        next["index"] = json!(locals.len());
        locals.push(next);
    }
    refusal(&document, Reason::Limit, Some(14), None);
}

#[test]
fn instruction_allowance_is_bounded_during_complete_census() {
    let mut document = original();
    let statements =
        document["translated"]["fun_decls"][14]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
    let span = statements[0]["span"].clone();
    for id in 2000..2000 + MAX_STATEMENTS {
        statements.push(json!({"span":span,"id":id,"kind":{"StorageDead":1},"comments_before":[]}));
    }
    refusal(&document, Reason::Limit, Some(14), None);
}

#[test]
fn path_allowance_is_bounded_without_dropping_branch_arms() {
    let mut document = original();
    let statements =
        document["translated"]["fun_decls"][14]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap();
    let span = statements[0]["span"].clone();
    let switches = (0..9).map(|n| {
        json!({"span":span,"id":2000+n,"comments_before":[],"kind":{"Switch":{"If":[{"Const":{"kind":{"Literal":{"Bool":true}},"ty":{"Deduplicated":941}}},{"span":span,"id":2000+2*n,"statements":[]},{"span":span,"id":2001+2*n,"statements":[]}]}}})
    }).collect::<Vec<_>>();
    statements.splice(1..1, switches);
    refusal(&document, Reason::Limit, Some(14), None);
}

fn repeated_result_local(levels: usize) -> Value {
    let mut document = original();
    let mut definitions = Vec::new();
    let mut previous = 445; // The retained U32 type node.
    for n in 0..levels {
        let id = 10_000 + n;
        definitions.push(json!({"HashConsedValue":[id,{"Adt":{"id":{"Adt":12},"generics":{"regions":[],"types":[{"Deduplicated":previous},{"Deduplicated":previous}],"const_generics":[],"trait_refs":[]}}}]}));
        previous = id;
    }
    document["type_budget_definitions"] = json!(definitions);
    let locals = document["translated"]["fun_decls"][18]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    let mut unused = locals.last().unwrap().clone();
    references_only(&mut unused);
    unused["index"] = json!(locals.len());
    unused["ty"] = json!({"Deduplicated":previous});
    locals.push(unused);
    document
}

fn unused_local_type(document: &Value) -> &Value {
    &document["translated"]["fun_decls"][18]["body"]["Structured"]["locals"]["locals"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()["ty"]
}

#[test]
fn repeated_shared_result_expansion_is_bounded_after_encoded_admission() {
    // Thirty compact shared definitions encode 2^31 - 1 expanded type nodes.
    // Keep every encoded byte/node/depth/source/nominal prerequisite admissible.
    let document = repeated_result_local(30);
    let text = serde_json::to_string(&document).unwrap();
    assert!(text.len() < MAX_BYTES);
    let exact = crate::parse_exact(&text).unwrap();
    let nodes = model::Nodes::new(&exact).unwrap();
    bind_sources(&exact, &sources(&exact)).unwrap();
    let model = model::Model::new(&exact, nodes).unwrap();
    assert_eq!(
        model.ty(unused_local_type(&exact)).unwrap_err().reason,
        Reason::Limit
    );
    refusal(&document, Reason::Limit, Some(18), None);
    let rejected = Error {
        reason: Reason::OwnerOrigin,
        function: Some(18),
        statement: Some(551),
    };
    assert_eq!(
        locate_rejection(
            LlbcDocument::try_from(text.as_str()).unwrap(),
            &sources(&document),
            &rejected
        )
        .unwrap_err()
        .reason,
        Reason::Limit
    );
}

#[test]
fn shallow_shared_result_local_reaches_the_same_decode_path_and_admits() {
    let document = repeated_result_local(4);
    let model = model::Model::new(&document, model::Nodes::new(&document).unwrap()).unwrap();
    let ty = model.ty(unused_local_type(&document)).unwrap();
    assert!(model.copyable(&ty).unwrap());
    let report = check(&document).unwrap();
    assert_eq!(report.functions.len(), 8);
    let text = serde_json::to_string(&document).unwrap();
    let rejected = Error {
        reason: Reason::OwnerOrigin,
        function: Some(18),
        statement: Some(551),
    };
    assert!(
        locate_rejection(
            LlbcDocument::try_from(text.as_str()).unwrap(),
            &sources(&document),
            &rejected
        )
        .is_ok()
    );
}

#[test]
fn substitution_caps_combined_repeated_argument_nodes() {
    let document = repeated_result_local(9); // 1023 nodes, individually admissible.
    let model = model::Model::new(&document, model::Nodes::new(&document).unwrap()).unwrap();
    let argument = model.ty(unused_local_type(&document)).unwrap();
    let template = model::Ty::Adt(12, vec![model::Ty::Param(0), model::Ty::Param(0)]);
    let error = template
        .substitute(&[argument], &model::TypeBudget::new())
        .unwrap_err();
    assert_eq!(error.reason, Reason::Limit);
}

#[test]
fn substitution_checks_depth_at_the_argument_insertion_site() {
    let mut argument = model::Ty::U32;
    for _ in 0..MAX_DEPTH {
        argument = model::Ty::Ref(false, Box::new(argument));
    }
    let budget = model::TypeBudget::new();
    assert!(argument.copy(&budget).is_ok()); // Its own depth is admissible.
    let template = model::Ty::Ref(false, Box::new(model::Ty::Param(0)));
    assert_eq!(
        template
            .substitute(&[argument], &budget)
            .unwrap_err()
            .reason,
        Reason::Limit
    );
}

#[test]
fn owned_type_depth_remains_capped_at_64() {
    let mut at_limit = model::Ty::U32;
    for _ in 0..MAX_DEPTH {
        at_limit = model::Ty::Ref(false, Box::new(at_limit));
    }
    assert!(at_limit.copy(&model::TypeBudget::new()).is_ok());

    let above_limit = model::Ty::Ref(false, Box::new(at_limit));
    assert_eq!(
        above_limit
            .copy(&model::TypeBudget::new())
            .err()
            .unwrap()
            .reason,
        Reason::Limit
    );
}

#[test]
fn owned_type_copy_checks_the_complete_result_node_cap() {
    let document = repeated_result_local(9);
    let model = model::Model::new(&document, model::Nodes::new(&document).unwrap()).unwrap();
    let argument = model.ty(unused_local_type(&document)).unwrap();
    let exact_cap = model::Ty::Ref(false, Box::new(argument));
    let budget = model::TypeBudget::new();
    assert!(exact_cap.copy(&budget).is_ok());
    let above_cap = model::Ty::Ref(false, Box::new(exact_cap));
    assert_eq!(above_cap.copy(&budget).unwrap_err().reason, Reason::Limit);
}

#[test]
fn type_copy_and_equality_share_a_cumulative_work_allowance() {
    let budget = model::TypeBudget::new();
    for _ in 0..MAX_TYPE_WORK / 2 {
        let copy = model::Ty::U32.copy(&budget).unwrap();
        assert!(model::Ty::U32.same(&copy, &budget).unwrap());
    }
    assert_eq!(
        model::Ty::U32.copy(&budget).unwrap_err().reason,
        Reason::Limit
    );
    assert_eq!(
        model::Ty::U32
            .same(&model::Ty::U32, &budget)
            .unwrap_err()
            .reason,
        Reason::Limit
    );
}
