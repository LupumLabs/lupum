//! Fail-closed recognition of the reviewed `Released` LLBC shape.

use serde_json::Value;
use std::num::NonZeroUsize;

use super::graph::{
    consed_id, count_key, definitions, guard_document, has_name, references, resolve,
};
use super::{
    RecognizedDocument, Refusal, RewritePlan, TypeDeclarationId, TypeNodeId, TypeParameterIndex,
    TypeVariable, WRAPPER_PATH, parse_exact,
};

const MARKER_PATH: [&str; 3] = ["core", "marker", "PhantomData"];

pub(super) fn recognize(input: &str) -> Result<RecognizedDocument, Refusal> {
    let document = parse_exact(input)?;

    let declarations = document
        .pointer("/translated/type_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::Document("no type_decls array".into()))?;

    let wrappers: Vec<usize> = declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| has_name(declaration, &WRAPPER_PATH))
        .map(|(index, _)| index)
        .collect();
    let [wrapper_index] = wrappers[..] else {
        return Err(Refusal::WrapperCount(wrappers.len()));
    };

    let (marker_declaration_id, arrow, brand) = {
        let wrapper = &declarations[wrapper_index];
        check_wrapper_identity(wrapper)?;
        let brand_index = check_brand(wrapper)?;
        let (marker_declaration_id, argument) = marker_argument(wrapper)?;
        let (arrow, brand) = check_arrow(argument, brand_index)?;
        (marker_declaration_id, arrow, brand)
    };

    let marker = declarations
        .iter()
        .find(|declaration| {
            declaration.pointer("/def_id").and_then(Value::as_u64)
                == Some(marker_declaration_id.get())
        })
        .ok_or(Refusal::MarkerShape("phantom declaration is absent"))?;
    if !has_name(marker, &MARKER_PATH) {
        return Err(Refusal::MarkerShape(
            "field type is not core::marker::PhantomData",
        ));
    }

    check_roster(&declarations[wrapper_index])?;
    check_event_field(&document, &EVENT_PATH)?;

    if count_key(&document, "FnPtr") != 1 {
        return Err(Refusal::StrayArrow(count_key(&document, "FnPtr")));
    }
    if arrow == brand.node {
        return Err(Refusal::HashCons("arrow and brand share an id"));
    }
    if definitions(&document, arrow) != 1 {
        return Err(Refusal::HashCons("arrow id is not defined exactly once"));
    }
    if definitions(&document, brand.node) != 1 {
        return Err(Refusal::HashCons("brand id is not defined exactly once"));
    }
    guard_document(&document, arrow, marker_declaration_id)?;
    let sanctioned_references = NonZeroUsize::new(references(&document, arrow))
        .ok_or(Refusal::HashCons("arrow node has no sanctioned references"))?;

    Ok(RecognizedDocument {
        document,
        plan: RewritePlan {
            wrapper_index,
            marker_declaration_id,
            arrow,
            brand,
            sanctioned_references,
        },
    })
}

/// The wrapper must be the local, transparent declaration the review
/// covered, with no lang-item identity.
fn check_wrapper_identity(wrapper: &Value) -> Result<(), Refusal> {
    if wrapper
        .pointer("/item_meta/is_local")
        .and_then(Value::as_bool)
        != Some(true)
    {
        return Err(Refusal::WrapperIdentity("not local"));
    }
    if wrapper
        .pointer("/item_meta/opacity")
        .and_then(Value::as_str)
        != Some("Transparent")
    {
        return Err(Refusal::WrapperIdentity("not transparent"));
    }
    if wrapper.pointer("/item_meta/lang_item") != Some(&Value::Null) {
        return Err(Refusal::WrapperIdentity("carries a lang item"));
    }
    Ok(())
}

/// The brand must be a generic named `G` with recorded invariance;
/// returns its parameter index.
fn check_brand(wrapper: &Value) -> Result<TypeParameterIndex, Refusal> {
    let parameters = wrapper
        .pointer("/generics/types")
        .and_then(Value::as_array)
        .ok_or(Refusal::BrandShape("no type parameters"))?;
    let brand = parameters
        .iter()
        .find(|parameter| parameter.pointer("/name").and_then(Value::as_str) == Some("G"))
        .ok_or(Refusal::BrandShape("no parameter named G"))?;
    if brand.pointer("/variance").and_then(Value::as_str) != Some("Invariant") {
        return Err(Refusal::BrandShape("recorded variance is not invariant"));
    }
    brand
        .pointer("/index")
        .and_then(Value::as_u64)
        .map(TypeParameterIndex)
        .ok_or(Refusal::BrandShape("brand parameter has no index"))
}

/// The field list must be exactly `[event, _gate]`, both private; returns
/// the phantom's declaration id and the phantom's one type argument.
fn marker_argument(wrapper: &Value) -> Result<(TypeDeclarationId, &Value), Refusal> {
    let fields = wrapper
        .pointer("/kind/Struct")
        .and_then(Value::as_array)
        .ok_or(Refusal::FieldList("not a struct"))?;
    let [event, gate] = &fields[..] else {
        return Err(Refusal::FieldList("not exactly two fields"));
    };
    if event.pointer("/name").and_then(Value::as_str) != Some("event") {
        return Err(Refusal::FieldList("first field is not event"));
    }
    if gate.pointer("/name").and_then(Value::as_str) != Some("_gate") {
        return Err(Refusal::FieldList("second field is not _gate"));
    }
    for field in [event, gate] {
        if field.pointer("/attr_info/public").and_then(Value::as_bool) != Some(false) {
            return Err(Refusal::FieldList("a field is public"));
        }
    }

    let marker_declaration_id = gate
        .pointer("/ty/HashConsedValue/1/Adt/id/Adt")
        .and_then(Value::as_u64)
        .ok_or(Refusal::MarkerShape(
            "field type is not a defining type application",
        ))?;
    let generics = gate
        .pointer("/ty/HashConsedValue/1/Adt/generics")
        .ok_or(Refusal::MarkerShape("field type has no generics"))?;
    for empty in ["regions", "const_generics", "trait_refs"] {
        if generics
            .get(empty)
            .and_then(Value::as_array)
            .is_none_or(|list| !list.is_empty())
        {
            return Err(Refusal::MarkerShape("phantom carries non-type generics"));
        }
    }
    let arguments = generics
        .get("types")
        .and_then(Value::as_array)
        .ok_or(Refusal::MarkerShape("phantom has no type arguments"))?;
    let [argument] = &arguments[..] else {
        return Err(Refusal::MarkerShape(
            "phantom does not have exactly one argument",
        ));
    };
    Ok((TypeDeclarationId(marker_declaration_id), argument))
}

/// The argument must be the safe Rust arrow `fn(G) -> G`, both positions
/// the same defining occurrence of the wrapper's brand binder.
fn check_arrow(
    argument: &Value,
    brand_index: TypeParameterIndex,
) -> Result<(TypeNodeId, TypeVariable), Refusal> {
    let arrow_id =
        TypeNodeId(consed_id(argument).ok_or(Refusal::ArrowShape("argument defines no id"))?);
    let arrow = argument
        .pointer("/HashConsedValue/1/FnPtr")
        .ok_or(Refusal::ArrowShape("argument is not a defining arrow node"))?;
    if arrow
        .pointer("/regions")
        .and_then(Value::as_array)
        .is_none_or(|list| !list.is_empty())
    {
        return Err(Refusal::ArrowShape("arrow binds regions"));
    }
    let signature = arrow
        .get("skip_binder")
        .ok_or(Refusal::ArrowShape("arrow has no signature"))?;
    if signature.get("is_unsafe") != Some(&Value::Bool(false)) {
        return Err(Refusal::ArrowShape("arrow is unsafe"));
    }
    if signature.get("abi").and_then(Value::as_str) != Some("Rust") {
        return Err(Refusal::ArrowShape("arrow is not the Rust ABI"));
    }
    if signature.get("is_variadic") != Some(&Value::Bool(false)) {
        return Err(Refusal::ArrowShape("arrow is variadic"));
    }
    let inputs = signature
        .get("inputs")
        .and_then(Value::as_array)
        .ok_or(Refusal::ArrowShape("arrow has no inputs"))?;
    let [input] = &inputs[..] else {
        return Err(Refusal::ArrowShape("arrow does not have exactly one input"));
    };
    let binder_id = TypeNodeId(
        consed_id(input).ok_or(Refusal::ArrowShape("input is not a defining occurrence"))?,
    );
    let free = input
        .pointer("/HashConsedValue/1/TypeVar/Free")
        .and_then(Value::as_u64)
        .ok_or(Refusal::ArrowShape("input is not a free type variable"))?;
    if free != brand_index.get() {
        return Err(Refusal::ArrowShape("input is not the brand binder"));
    }
    if signature
        .get("output")
        .and_then(|output| output.pointer("/Deduplicated"))
        .and_then(Value::as_u64)
        != Some(binder_id.get())
    {
        return Err(Refusal::ArrowShape(
            "output is not the same binder occurrence",
        ));
    }
    Ok((
        arrow_id,
        TypeVariable {
            node: binder_id,
            parameter: brand_index,
        },
    ))
}

/// The event structure's path.
const EVENT_PATH: [&str; 4] = ["minerva", "metis", "event", "Event"];

/// The wrapper's generic roster must be exactly the reviewed
/// `<T, G, Clause0_Dep, Clause0_Progress>` with the recorded variances.
fn check_roster(wrapper: &Value) -> Result<(), Refusal> {
    let parameters = wrapper
        .pointer("/generics/types")
        .and_then(Value::as_array)
        .ok_or(Refusal::Roster("no type parameters"))?;
    let reviewed = [
        ("T", "Covariant"),
        ("G", "Invariant"),
        ("Clause0_Dep", "Invariant"),
        ("Clause0_Progress", "Invariant"),
    ];
    if parameters.len() != reviewed.len() {
        return Err(Refusal::Roster("parameter count deviates"));
    }
    for (index, (parameter, (name, variance))) in parameters.iter().zip(reviewed).enumerate() {
        if parameter.pointer("/index").and_then(Value::as_u64) != Some(index as u64) {
            return Err(Refusal::Roster("parameter indices deviate"));
        }
        if parameter.pointer("/name").and_then(Value::as_str) != Some(name) {
            return Err(Refusal::Roster("parameter names deviate"));
        }
        if parameter.pointer("/variance").and_then(Value::as_str) != Some(variance) {
            return Err(Refusal::Roster("recorded variances deviate"));
        }
    }
    Ok(())
}

/// The event field's type must resolve, through the document-order
/// hash-consing table, to the complete reviewed event application
/// `Event<T, Clause0_Dep>` over the wrapper's own binders.
fn check_event_field(document: &Value, path: &[&str]) -> Result<(), Refusal> {
    let declarations = document
        .pointer("/translated/type_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::Document("no type_decls array".into()))?;
    let event_declaration = declarations
        .iter()
        .position(|declaration| has_name(declaration, path))
        .and_then(|index| {
            declarations[index]
                .pointer("/def_id")
                .and_then(Value::as_u64)
        })
        .ok_or(Refusal::EventShape("event declaration is absent"))?;

    let wrapper = declarations
        .iter()
        .find(|declaration| has_name(declaration, &WRAPPER_PATH))
        .ok_or(Refusal::WrapperCount(0))?;
    let field = wrapper
        .pointer("/kind/Struct/0/ty")
        .ok_or(Refusal::FieldList("not a struct"))?;
    let resolved =
        resolve(document, field).ok_or(Refusal::EventShape("field type does not resolve"))?;
    if resolved.pointer("/Adt/id/Adt").and_then(Value::as_u64) != Some(event_declaration) {
        return Err(Refusal::EventShape("field type is not the event structure"));
    }
    let generics = resolved
        .pointer("/Adt/generics")
        .ok_or(Refusal::EventShape("event application has no generics"))?;
    for empty in ["regions", "const_generics", "trait_refs"] {
        if generics
            .get(empty)
            .and_then(Value::as_array)
            .is_none_or(|list| !list.is_empty())
        {
            return Err(Refusal::EventShape("event carries non-type generics"));
        }
    }
    let arguments = generics
        .get("types")
        .and_then(Value::as_array)
        .ok_or(Refusal::EventShape("event has no type arguments"))?;
    let reviewed = [0, 2];
    if arguments.len() != reviewed.len() {
        return Err(Refusal::EventShape("event argument count deviates"));
    }
    for (argument, binder) in arguments.iter().zip(reviewed) {
        let resolved = resolve(document, argument)
            .ok_or(Refusal::EventShape("event argument does not resolve"))?;
        if resolved.pointer("/TypeVar/Free").and_then(Value::as_u64) != Some(binder) {
            return Err(Refusal::EventShape("event arguments deviate"));
        }
    }
    Ok(())
}
