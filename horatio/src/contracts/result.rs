//! Resolve the standard Rust Result carrier before relying on its backend model.

use serde_json::{Value, json};

use super::{Kind, Nodes, array, refused};
use crate::Refusal;

pub(super) fn kind(nodes: &Nodes<'_>, value: &Value) -> Result<Kind, Refusal> {
    let adt = &value["Adt"];
    let id = adt
        .pointer("/id/Adt")
        .and_then(Value::as_u64)
        .ok_or_else(|| refused("unsupported return type identity"))?;
    let args = &adt["generics"];
    let types = array(args, "/types")?;
    if value.as_object().is_none_or(|map| map.len() != 1)
        || adt.as_object().is_none_or(|map| map.len() != 2)
        || adt["id"] != json!({"Adt": id})
        || args.as_object().is_none_or(|map| map.len() != 4)
        || ["regions", "const_generics", "trait_refs"]
            .iter()
            .any(|key| args[*key] != json!([]))
        || types.len() != 2
    {
        return Err(refused("expected two scalar Result arguments"));
    }
    let scalar = Nodes::scalar(nodes.resolve(&types[0])?)?;
    if Nodes::scalar(nodes.resolve(&types[1])?)? != scalar {
        return Err(refused(
            "Result alternatives must have the same scalar type",
        ));
    }
    declaration(nodes, id)?;
    Ok(Kind::Result(id, scalar))
}

pub(super) fn declaration(nodes: &Nodes<'_>, id: u64) -> Result<(), Refusal> {
    let types = array(nodes.document, "/translated/type_decls")?;
    let index = usize::try_from(id).map_err(|_| refused("invalid Result type slot"))?;
    let ty = types
        .get(index)
        .ok_or_else(|| refused("missing Result declaration"))?;
    if ty["def_id"] != json!(id)
        || ty.pointer("/item_meta/name")
            != Some(&json!([
            {"Ident": ["core", 0]}, {"Ident": ["result", 0]}, {"Ident": ["Result", 0]}]))
        || ty.pointer("/item_meta/is_local") != Some(&json!(false))
        || ty.pointer("/item_meta/opacity") != Some(&json!("Foreign"))
        || ty.pointer("/item_meta/diagnostic_item") != Some(&json!("Result"))
        || ty["src"] != "TopLevel"
        || ty["generics"]
            != json!({
            "regions": [], "types": [
                {"index": 0, "name": "T", "variance": "Covariant"},
                {"index": 1, "name": "E", "variance": "Covariant"}],
            "const_generics": [], "trait_clauses": [], "regions_outlive": [],
            "types_outlive": [], "trait_type_constraints": []})
        || ty["kind"].as_object().is_none_or(|map| map.len() != 1)
    {
        return Err(refused(
            "return carrier is not the standard Result declaration",
        ));
    }
    let variants = array(ty, "/kind/Enum")?;
    if variants.len() != 2 {
        return Err(refused("unexpected Result variants"));
    }
    for (index, name) in ["Ok", "Err"].into_iter().enumerate() {
        let variant = &variants[index];
        let fields = array(variant, "/fields")?;
        if variant["id"] != json!(index)
            || variant["name"] != name
            || variant["discriminant"]
                != json!({"Scalar": {"Signed": ["Isize", index.to_string()]}})
            || fields.len() != 1
            || fields[0]["name"] != Value::Null
            || nodes.resolve(&fields[0]["ty"])? != &json!({"TypeVar": {"Free": index}})
        {
            return Err(refused("unexpected Result payload or discriminant"));
        }
    }
    Ok(())
}
