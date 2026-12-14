//! LLBC name and hash-cons graph traversal.

use serde_json::Value;

use super::{Refusal, TypeDeclarationId, TypeNodeId, WRAPPER_PATH};

/// Whether a declaration's `item_meta.name` is exactly the given ident
/// path with zero disambiguators.
pub(super) fn has_name(declaration: &Value, path: &[&str]) -> bool {
    let Some(name) = declaration
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    name.len() == path.len()
        && name.iter().zip(path).all(|(element, expected)| {
            element.pointer("/Ident/0").and_then(Value::as_str) == Some(expected)
                && element.pointer("/Ident/1").and_then(Value::as_u64) == Some(0)
        })
}

/// Resolves a consed type node to its value: a defining occurrence
/// yields its payload, a reference yields the first definition in
/// document order.
pub(super) fn resolve<'a>(document: &'a Value, node: &'a Value) -> Option<&'a Value> {
    if let Some(value) = node.pointer("/HashConsedValue/1") {
        return Some(value);
    }
    let reference = node.pointer("/Deduplicated").and_then(Value::as_u64)?;
    definition(document, reference)
}

/// The first defining occurrence of a hash-consing id, in document order.
fn definition(node: &Value, id: u64) -> Option<&Value> {
    match node {
        Value::Object(map) => {
            if let Some(list) = map.get("HashConsedValue").and_then(Value::as_array)
                && list.first().and_then(Value::as_u64) == Some(id)
            {
                return list.get(1);
            }
            map.values().find_map(|value| definition(value, id))
        }
        Value::Array(list) => list.iter().find_map(|value| definition(value, id)),
        _ => None,
    }
}

/// A name element that is exactly one `Ident` carrying a string and a
/// disambiguator.
fn ident_element(element: &Value) -> bool {
    element.as_object().is_some_and(|map| {
        map.len() == 1
            && map
                .get("Ident")
                .and_then(Value::as_array)
                .is_some_and(|parts| parts.len() == 2 && parts[0].is_string() && parts[1].is_u64())
    })
}

/// A name element that is exactly one `Impl`.
fn impl_element(element: &Value) -> bool {
    element
        .as_object()
        .is_some_and(|map| map.len() == 1 && map.contains_key("Impl"))
}

/// Whether a declaration lives in the wrapper's own module: a free
/// function directly in it, or a method of an impl block directly in it.
///
/// The pinned Charon (0.1.232 at the extraction pin) spells `Released::new`
/// as six elements: the four module idents, one `Impl` element whose `Ty`
/// carries the impl block's generics and the `Released` type under
/// `skip_binder` with kind `InherentImplBlock`, then the method ident. The
/// impl type is inside the `Impl` element; no separate type ident precedes
/// it. So a method is one element longer than a free function. The terminal
/// element must be an ident and the impl element exactly an `Impl`; a
/// nested submodule, an `Ident` at the impl position, stays refused.
fn in_wrapper_module(declaration: &Value) -> bool {
    let Some(name) = declaration
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    let module = WRAPPER_PATH.len() - 1;
    let shape = (name.len() == WRAPPER_PATH.len() && ident_element(&name[module]))
        || (name.len() == WRAPPER_PATH.len() + 1
            && impl_element(&name[module])
            && ident_element(&name[module + 1]));
    shape
        && name
            .iter()
            .zip(&WRAPPER_PATH[..module])
            .all(|(element, expected)| {
                element.pointer("/Ident/0").and_then(Value::as_str) == Some(*expected)
                    && element.pointer("/Ident/1").and_then(Value::as_u64) == Some(0)
            })
}

/// Every reference to `arrow` must stand inside a function of the
/// wrapper's own module, as the sole single-key argument of an
/// application of the phantom declaration. Everything else in the
/// document must be reference-free, so the redirect below touches
/// marker argument positions and nothing else.
pub(super) fn guard_document(
    document: &Value,
    arrow: TypeNodeId,
    phantom: TypeDeclarationId,
) -> Result<(), Refusal> {
    let top = document
        .as_object()
        .ok_or(Refusal::Document("document is not an object".into()))?;
    for (key, held) in top {
        if key != "translated" && references(held, arrow) != 0 {
            return Err(Refusal::AliasedArrow);
        }
    }
    let translated = document
        .pointer("/translated")
        .and_then(Value::as_object)
        .ok_or(Refusal::Document("no translated object".into()))?;
    for (section, held) in translated {
        if section == "fun_decls" {
            let functions = held
                .as_array()
                .ok_or(Refusal::Document("fun_decls is not an array".into()))?;
            for function in functions {
                if references(function, arrow) == 0 {
                    continue;
                }
                if !in_wrapper_module(function) {
                    return Err(Refusal::AliasedArrow);
                }
                guard_references(function, arrow, phantom)?;
            }
        } else if section != "type_decls" && references(held, arrow) != 0 {
            return Err(Refusal::AliasedArrow);
        }
    }
    // The wrapper's field holds the defining occurrence, never a
    // reference; any reference under a type declaration is stray.
    if let Some(declarations) = translated.get("type_decls")
        && references(declarations, arrow) != 0
    {
        return Err(Refusal::AliasedArrow);
    }
    Ok(())
}

/// The sanctioned-position rule within one permitted function.
fn guard_references(
    node: &Value,
    arrow: TypeNodeId,
    phantom: TypeDeclarationId,
) -> Result<(), Refusal> {
    match node {
        Value::Object(map) => {
            if map.get("Deduplicated").and_then(Value::as_u64) == Some(arrow.get()) {
                return Err(Refusal::AliasedArrow);
            }
            let sanctioned = map
                .get("id")
                .and_then(|id| id.pointer("/Adt"))
                .and_then(Value::as_u64)
                == Some(phantom.get())
                && map
                    .get("generics")
                    .and_then(|generics| generics.pointer("/types"))
                    .and_then(Value::as_array)
                    .is_some_and(|arguments| match &arguments[..] {
                        [argument] => argument.as_object().is_some_and(|slot| {
                            slot.len() == 1
                                && slot.get("Deduplicated").and_then(Value::as_u64)
                                    == Some(arrow.get())
                        }),
                        _ => false,
                    });
            map.iter().try_for_each(|(key, value)| {
                if sanctioned && key == "generics" {
                    let Some(generics) = value.as_object() else {
                        return Err(Refusal::AliasedArrow);
                    };
                    generics.iter().try_for_each(|(field, held)| {
                        if field == "types" {
                            // The single sanctioned argument, established
                            // above; nothing else lives in this array.
                            Ok(())
                        } else {
                            guard_references(held, arrow, phantom)
                        }
                    })
                } else {
                    guard_references(value, arrow, phantom)
                }
            })
        }
        Value::Array(list) => list
            .iter()
            .try_for_each(|value| guard_references(value, arrow, phantom)),
        _ => Ok(()),
    }
}

/// The hash-consing id a node defines, if it is a defining occurrence.
pub(super) fn consed_id(node: &Value) -> Option<u64> {
    node.pointer("/HashConsedValue/0").and_then(Value::as_u64)
}

/// Counts defining occurrences of a hash-consed type node.
pub(super) fn definitions(node: &Value, id: TypeNodeId) -> usize {
    match node {
        Value::Object(map) => {
            let defines = map
                .get("HashConsedValue")
                .and_then(Value::as_array)
                .is_some_and(|list| list.first().and_then(Value::as_u64) == Some(id.get()));
            usize::from(defines)
                + map
                    .values()
                    .map(|value| definitions(value, id))
                    .sum::<usize>()
        }
        Value::Array(list) => list.iter().map(|value| definitions(value, id)).sum(),
        _ => 0,
    }
}

/// Counts every object key equal to `key` in the document.
pub(super) fn count_key(node: &Value, key: &str) -> usize {
    match node {
        Value::Object(map) => map
            .iter()
            .map(|(name, value)| usize::from(name == key) + count_key(value, key))
            .sum(),
        Value::Array(list) => list.iter().map(|value| count_key(value, key)).sum(),
        _ => 0,
    }
}

/// Counts deduplicated references to `id`.
pub(super) fn references(node: &Value, id: TypeNodeId) -> usize {
    match node {
        Value::Object(map) => map
            .iter()
            .map(|(name, value)| {
                usize::from(name == "Deduplicated" && value.as_u64() == Some(id.get()))
                    + references(value, id)
            })
            .sum(),
        Value::Array(list) => list.iter().map(|value| references(value, id)).sum(),
        _ => 0,
    }
}

/// Redirects every deduplicated reference from `from` to `to`; returns
/// how many moved.
pub(super) fn redirect(node: &mut Value, from: TypeNodeId, to: TypeNodeId) -> usize {
    match node {
        Value::Object(map) => {
            let mut moved = 0;
            for (name, value) in map.iter_mut() {
                if name == "Deduplicated" && value.as_u64() == Some(from.get()) {
                    *value = Value::from(to.get());
                    moved += 1;
                } else {
                    moved += redirect(value, from, to);
                }
            }
            moved
        }
        Value::Array(list) => list.iter_mut().map(|value| redirect(value, from, to)).sum(),
        _ => 0,
    }
}
