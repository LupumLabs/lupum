//! Closed admission and declaration sharing for the recorded causal-merge contact.
//!
//! These transformations authenticate one recorded artifact. They do not prove
//! native translation or collection adequacy and perform no filesystem I/O.

use std::collections::{BTreeMap, BTreeSet};

use crate::proof_tooling::{self, Error, ErrorCode, JsonFormat, JsonProfile};
use serde_json::Value;

pub mod delivery;
pub(crate) mod lean;

type Result<T> = std::result::Result<T, Error>;
const LIMIT: usize = 32 * 1024 * 1024;
const SAFE_INTEGER: u64 = 9_007_199_254_740_991;
/// Path of the Minerva library in the relocated workspace source closure.
pub const MEMBER_MINERVA_LIB: &str = "minerva/src/lib.rs";

fn error(path: &str, detail: impl Into<String>) -> Error {
    Error::new(ErrorCode::CausalMerge, path, detail)
}

fn need(condition: bool, path: &str, detail: impl Into<String>) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(error(path, detail))
    }
}

fn text<'a>(value: &'a Value, path: &str) -> Result<&'a str> {
    value.as_str().ok_or_else(|| error(path, "expected string"))
}

fn array<'a>(value: &'a Value, path: &str) -> Result<&'a Vec<Value>> {
    value
        .as_array()
        .ok_or_else(|| error(path, "expected array"))
}

/// Parse the closed safe-integer JSON domain used by this recorded contact.
pub fn parse_closed(bytes: &[u8]) -> Result<Value> {
    proof_tooling::decode_json(bytes, JsonProfile::CausalMerge)
}

/// Sort complete short-name rows by their typed serialized key, without erasure.
pub fn canonical_short_names(value: &Value) -> Result<Value> {
    let mut rows = array(value, "translated.short_names")?.clone();
    let mut seen = BTreeSet::new();
    for row in &rows {
        let object = row
            .as_object()
            .ok_or_else(|| error("short_names", "short-name map entry"))?;
        need(
            object.contains_key("key") && object.contains_key("value"),
            "short_names",
            "short-name map entry",
        )?;
        let key = row["key"]
            .as_object()
            .ok_or_else(|| error("short_names.key", "short-name item ID"))?;
        need(
            key.len() == 1,
            "short_names.key",
            "short-name item ID variant",
        )?;
        let (kind, index) = key
            .iter()
            .next()
            .ok_or_else(|| error("short_names.key", "short-name item ID"))?;
        need(
            ["Type", "Fun", "Global", "TraitDecl", "TraitImpl"].contains(&kind.as_str()),
            "short_names.key",
            "short-name item ID kind",
        )?;
        need(
            index.as_u64().is_some_and(|n| n <= SAFE_INTEGER),
            "short_names.key",
            "short-name item ID index",
        )?;
        let encoded = proof_tooling::encode_json(&row["key"], JsonFormat::InsertionCompact, LIMIT)?;
        need(
            seen.insert(encoded),
            "short_names.key",
            "duplicate short-name map key",
        )?;
    }
    // The key contains one ASCII variant and one safe integer; serde's compact
    // key spelling is identical to the compatibility writer in this domain.
    rows.sort_by_cached_key(|row| serde_json::to_string(&row["key"]).unwrap_or_default());
    Ok(Value::Array(rows))
}

/// Hash the complete artifact after only the two documented metadata normalizations.
pub fn input_identity(document: &Value) -> Result<String> {
    let mut copy = document.clone();
    need(
        copy["translated"]["options"]["dest_file"].is_string(),
        "translated.options.dest_file",
        "expected destination string",
    )?;
    let names = canonical_short_names(&copy["translated"]["short_names"])?;
    copy["translated"]["options"]["dest_file"] = Value::String("<CAPTURE_OUTPUT>".into());
    copy["translated"]["short_names"] = names;
    Ok(proof_tooling::sha256(&proof_tooling::encode_json(
        &copy,
        JsonFormat::InsertionCompact,
        LIMIT,
    )?))
}

fn metadata_path(path: &[String]) -> bool {
    let index = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    match path
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["translated", "item_names" | "short_names", i, "value", j] => index(i) && index(j),
        [
            "translated",
            "type_decls" | "fun_decls" | "trait_impls",
            i,
            "item_meta",
            "name",
            j,
        ] => index(i) && index(j),
        [
            "translated",
            "trait_decls",
            i,
            "item_meta",
            "name",
            j,
            "Ident",
            "0",
        ] => index(i) && index(j),
        ["translated", "fun_decls", i, "src"] => index(i),
        _ => false,
    }
}

fn at_mut<'a>(value: &'a mut Value, path: &[String]) -> Result<&'a mut Value> {
    let mut value = value;
    for key in path {
        value = if value.is_array() {
            let index = key
                .parse::<usize>()
                .map_err(|_| error("metadataEdits.path", "invalid array index"))?;
            need(
                index.to_string() == *key,
                "metadataEdits.path",
                "noncanonical array index",
            )?;
            value.get_mut(index)
        } else {
            value.get_mut(key.as_str())
        }
        .ok_or_else(|| error("metadataEdits.path", "missing admitted metadata path"))?;
    }
    Ok(value)
}

/// Apply only the pinned metadata repairs and prove function trees remain equal.
pub fn normalize_value(document: &Value, inventory: &Value) -> Result<Value> {
    need(
        input_identity(document)? == text(&inventory["rawInputSha256"], "rawInputSha256")?,
        "input",
        "unadmitted source capture identity",
    )?;
    let mut output = document.clone();
    output["translated"]["short_names"] =
        canonical_short_names(&output["translated"]["short_names"])?;
    let mut erased = Vec::new();
    for edit in array(&inventory["metadataEdits"], "metadataEdits")? {
        let path = array(&edit["path"], "metadataEdits.path")?
            .iter()
            .map(|v| text(v, "metadataEdits.path").map(str::to_owned))
            .collect::<Result<Vec<_>>>()?;
        need(
            metadata_path(&path),
            "metadataEdits.path",
            "nonmetadata repair path",
        )?;
        if path.last().is_some_and(|p| p == "src") {
            let before = edit["before"]
                .as_object()
                .ok_or_else(|| error("metadataEdits.before", "trait-linkage preimage"))?;
            need(
                before.len() == 1 && before.contains_key("TraitImpl"),
                "metadataEdits.before",
                "trait-linkage preimage",
            )?;
            need(
                edit["after"] == "TopLevel",
                "metadataEdits.after",
                "trait-linkage repair",
            )?;
            erased.push(
                path[2]
                    .parse::<usize>()
                    .map_err(|_| error("metadataEdits.path", "trait-linkage index"))?,
            );
        }
        let target = at_mut(&mut output, &path)?;
        need(
            *target == edit["before"],
            "metadataEdits.before",
            "admitted metadata preimage mismatch",
        )?;
        *target = edit["after"].clone();
    }
    erased.sort_unstable();
    need(
        erased == [2, 3, 9, 10, 34],
        "metadataEdits",
        "five explicit trait-linkage erasures",
    )?;
    let before = array(&document["translated"]["fun_decls"], "fun_decls")?;
    let after = array(&output["translated"]["fun_decls"], "fun_decls")?;
    need(
        before.len() == after.len(),
        "fun_decls",
        "function slots changed",
    )?;
    for (before, after) in before.iter().zip(after) {
        if before.is_null() {
            need(after.is_null(), "fun_decls", "missing function changed")?;
            continue;
        }
        for field in ["body", "signature", "generics"] {
            need(
                before.get(field) == after.get(field),
                "fun_decls",
                format!("function {field} changed"),
            )?;
        }
    }
    need(
        input_identity(&output)?
            == text(
                &inventory["normalizedOutputSha256"],
                "normalizedOutputSha256",
            )?,
        "output",
        "unexpected normalized capture identity",
    )?;
    Ok(output)
}

/// Decode, admit and encode a complete normalized artifact without a final newline.
pub fn normalize(input: &[u8], inventory: &[u8]) -> Result<Vec<u8>> {
    let output = normalize_value(&parse_closed(input)?, &parse_closed(inventory)?)?;
    proof_tooling::encode_json(&output, JsonFormat::InsertionCompact, LIMIT)
}

/// Admit the relocated capture using its measured identities and the same closed repair rules.
pub fn workspace_inventory(mut historical: Value, replay: &Value) -> Result<Value> {
    need(
        replay["schema"] == 1 && replay["sourceLibrary"] == MEMBER_MINERVA_LIB,
        "workspaceReplay",
        "unexpected workspace replay format or source library",
    )?;
    for key in ["rawInputSha256", "normalizedOutputSha256"] {
        historical[key] = Value::String(text(&replay[key], key)?.to_owned());
    }
    Ok(historical)
}

fn project_source_comments(source: &str, paths: &BTreeMap<&str, &str>) -> String {
    let mut output = String::with_capacity(source.len());
    let prefix = "    Source: '";
    let separator = "', lines ";
    for line in source.split_inclusive('\n') {
        if let Some((path, location)) = line
            .strip_prefix(prefix)
            .and_then(|rest| rest.split_once(separator))
            && let Some(replacement) = paths.get(path)
        {
            output.push_str(prefix);
            output.push_str(replacement);
            output.push_str(separator);
            output.push_str(location);
        } else {
            output.push_str(line);
        }
    }
    output
}

/// Share byte-checked workspace generation with the original declaration owners.
///
/// Only bound source comments are projected for the historical check. The
/// emitted declarations carry the workspace paths recorded in the live files.
pub fn share_workspace(
    generated: &BTreeMap<String, String>,
    canonical: &BTreeMap<String, String>,
    inventory: &Value,
    replay: &Value,
    local_files: &BTreeSet<&str>,
) -> Result<BTreeMap<String, String>> {
    let member_to_flat = local_files
        .iter()
        .filter_map(|&path| {
            let flat = path.strip_prefix("minerva/")?;
            flat.starts_with("src/").then_some((path, flat))
        })
        .collect::<BTreeMap<_, _>>();
    let flat_to_member = member_to_flat
        .iter()
        .map(|(&member, &flat)| (flat, member))
        .collect::<BTreeMap<_, _>>();
    let expected = replay["generatedSha256"]
        .as_object()
        .ok_or_else(|| error("generatedSha256", "expected workspace hash inventory"))?;
    need(
        generated.len() == expected.len(),
        "generatedSha256",
        "incomplete workspace generation",
    )?;
    let mut projected = BTreeMap::new();
    for (leaf, expected) in expected {
        let file = format!("{leaf}.lean");
        let source = generated
            .get(&file)
            .ok_or_else(|| error(&file, "missing workspace generated file"))?;
        need(
            proof_tooling::sha256(source.as_bytes()) == text(expected, "generatedSha256")?,
            &file,
            "generated interface/body drift",
        )?;
        projected.insert(file, project_source_comments(source, &member_to_flat));
    }
    let mut shared = share(&projected, canonical, inventory)?;
    for (file, source) in &mut shared {
        *source = project_source_comments(source, &flat_to_member);
        let leaf = file.trim_end_matches(".lean");
        need(
            proof_tooling::sha256(source.as_bytes())
                == text(&inventory["sharedSha256"][leaf], leaf)?,
            file,
            "workspace shared output drift",
        )?;
    }
    Ok(shared)
}

/// Render the two generator-owned modules after exact canonical-owner sharing checks.
///
/// `generated` keys are file names including `.lean`; `canonical` keys are
/// extraction-root relative paths from the inventory.
pub fn share(
    generated: &BTreeMap<String, String>,
    canonical: &BTreeMap<String, String>,
    inventory: &Value,
) -> Result<BTreeMap<String, String>> {
    for (kind, texts, suffix) in [
        ("canonicalSha256", canonical, false),
        ("generatedSha256", generated, true),
    ] {
        let hashes = inventory[kind]
            .as_object()
            .ok_or_else(|| error(kind, "expected hash inventory"))?;
        for (file, expected) in hashes {
            let file = if suffix {
                format!("{file}.lean")
            } else {
                file.clone()
            };
            let contents = texts
                .get(&file)
                .ok_or_else(|| error(&file, "missing inventoried file"))?;
            need(
                proof_tooling::sha256(contents.as_bytes()) == text(expected, kind)?,
                &file,
                if suffix {
                    "generated interface/body drift"
                } else {
                    "canonical owner drift"
                },
            )?;
        }
    }
    let mut emitted = BTreeMap::new();
    for leaf in ["Types", "Funs"] {
        let source = generated
            .get(&format!("{leaf}.lean"))
            .ok_or_else(|| error(leaf, "missing generated module"))?;
        let blocks = lean::declarations(source)?;
        need(
            lean::declaration_count(source, false) == blocks.len(),
            leaf,
            "unaccounted generated declaration",
        )?;
        let mut headers = BTreeMap::new();
        for block in &blocks {
            need(
                headers.insert(lean::header(block), *block).is_none(),
                leaf,
                "duplicate declaration",
            )?;
        }
        let shared = array(&inventory["shared"][leaf], "shared")?;
        let retained = array(&inventory["retained"][leaf], "retained")?;
        need(
            blocks.len() == shared.len() + retained.len(),
            leaf,
            "unaccounted declaration",
        )?;
        for shared in shared {
            let header = text(&shared["header"], "shared.header")?;
            let captured = headers
                .get(header)
                .ok_or_else(|| error(header, "missing shared declaration"))?;
            let owner = format!(
                "{}.lean",
                text(&shared["owner"], "shared.owner")?.replace('.', "/")
            );
            let owner_text = canonical
                .get(&owner)
                .ok_or_else(|| error(&owner, "missing canonical owner"))?;
            let canonical_blocks = lean::declarations(owner_text)?;
            let owned = lean::exact(&canonical_blocks, header)?;
            let captured_body = lean::body(captured)?;
            let owned_body = lean::body(owned)?;
            need(
                proof_tooling::sha256(captured_body.as_bytes())
                    == text(&shared["capturedBodySha256"], "shared.capturedBodySha256")?,
                header,
                "captured body hash",
            )?;
            need(
                proof_tooling::sha256(owned_body.as_bytes())
                    == text(&shared["canonicalBodySha256"], "shared.canonicalBodySha256")?,
                header,
                "canonical body hash",
            )?;
            if shared["repair"].is_null() {
                need(captured_body == owned_body, header, "shared body differs")?;
            } else {
                need(
                    shared["repair"] == "exact-final-Copy-field-identifier"
                        && header.contains("ZeroablePrimitive"),
                    header,
                    "unadmitted Copy repair",
                )?;
                need(
                    captured_body == owned_body.replacen("markerCopyInst'", "markerCopyInst", 1),
                    header,
                    "unadmitted Copy repair",
                )?;
            }
        }
        let mut kept = String::new();
        for row in retained {
            let header = text(&row["header"], "retained.header")?;
            let block = headers
                .get(header)
                .ok_or_else(|| error(header, "missing retained declaration"))?;
            need(
                proof_tooling::sha256(block.as_bytes()) == text(&row["sha256"], "retained.sha256")?,
                header,
                "retained declaration changed",
            )?;
            kept.push_str(block);
        }
        let imports: &[&str] = if leaf == "Types" {
            &[
                "Aeneas",
                "DotFun.CausalMerge.TypesExternal",
                "DotFun.Types",
                "Station.Types",
                "VersionVector.Types",
            ]
        } else {
            &[
                "Aeneas",
                "DotFun.CausalMerge.Types",
                "DotFun.CausalMerge.FunsExternal",
                "DotFun.Funs",
                "Station.Funs",
            ]
        };
        let mut output = String::from(
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- Closed metadata repair and checked canonical declaration sharing.\n",
        );
        for name in imports {
            output.push_str(&format!("import {name}\n"));
        }
        output.push_str("open Aeneas Aeneas.Std Result ControlFlow Error\nset_option linter.dupNamespace false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\nnoncomputable section\nnamespace minerva\n\n");
        output.push_str(&kept);
        output.push_str("\nend minerva\n");
        emitted.insert(format!("{leaf}.lean"), output);
    }
    Ok(emitted)
}

#[cfg(test)]
mod tests {
    use super::project_source_comments;
    use std::collections::BTreeMap;

    #[test]
    fn causal_merge_round_trips_only_bound_source_comments() {
        let source = concat!(
            "    Source: 'minerva/src/lib.rs', lines 2:0-3:0 -/\n",
            "def path := \"minerva/src/lib.rs\"\n",
            "    Source: 'minerva/src/other.rs', lines 2:0-3:0 -/\n",
        );
        let expected = source.replacen(
            "    Source: 'minerva/src/lib.rs'",
            "    Source: 'src/lib.rs'",
            1,
        );
        let projected = project_source_comments(
            source,
            &BTreeMap::from([("minerva/src/lib.rs", "src/lib.rs")]),
        );
        assert_eq!(projected, expected);
        assert_eq!(
            project_source_comments(
                &projected,
                &BTreeMap::from([("src/lib.rs", "minerva/src/lib.rs")]),
            ),
            source
        );
    }
}
