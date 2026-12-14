use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use super::ProducerView;
use crate::Refusal;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SourceFileIdentity<'a> {
    crate_name: &'a str,
    local_path: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SourceFileContents<'a> {
    Embedded(&'a str),
    Unavailable,
}

struct SourceFileTable<'a> {
    by_identity: BTreeMap<SourceFileIdentity<'a>, SourceFileContents<'a>>,
}

impl<'a> SourceFileTable<'a> {
    fn parse(document: &'a Value, view: ProducerView) -> Result<Self, Refusal> {
        let files = document
            .pointer("/translated/files")
            .and_then(Value::as_array)
            .ok_or_else(|| view.refusal("source file table is absent"))?;
        let mut ids = BTreeSet::new();
        let mut by_identity = BTreeMap::new();

        for file in files {
            let id = file
                .pointer("/id")
                .and_then(Value::as_u64)
                .ok_or_else(|| view.refusal("source file id is malformed"))?;
            if !ids.insert(id) {
                return Err(view.refusal("source file id is not unique"));
            }

            let name = file
                .pointer("/name")
                .and_then(Value::as_object)
                .filter(|name| name.len() == 1)
                .ok_or_else(|| view.refusal("source file name is malformed"))?;
            let identity = SourceFileIdentity {
                crate_name: file
                    .pointer("/crate_name")
                    .and_then(Value::as_str)
                    .ok_or_else(|| view.refusal("source file crate is malformed"))?,
                local_path: name
                    .get("Local")
                    .and_then(Value::as_str)
                    .ok_or_else(|| view.refusal("source file name is not local"))?,
            };
            let contents = match file.pointer("/contents") {
                Some(Value::String(contents)) => SourceFileContents::Embedded(contents),
                Some(Value::Null) => SourceFileContents::Unavailable,
                Some(_) | None => {
                    return Err(view.refusal("source file contents are malformed"));
                }
            };
            if by_identity.insert(identity, contents).is_some() {
                return Err(view.refusal("source file identity is not unique"));
            }
        }

        if by_identity.is_empty() {
            return Err(view.refusal("source file table is empty"));
        }

        Ok(Self { by_identity })
    }
}

pub(super) fn check_correspondence(source: &Value, opaque: &Value) -> Result<(), Refusal> {
    let source_files = SourceFileTable::parse(source, ProducerView::Source)?;
    let opaque_files = SourceFileTable::parse(opaque, ProducerView::Opaque)?;

    for (identity, opaque_contents) in &opaque_files.by_identity {
        let Some(source_contents) = source_files.by_identity.get(identity) else {
            return Err(Refusal::ProducerCorrespondence(
                "an opaque-view source file is absent",
            ));
        };
        if source_contents != opaque_contents {
            return Err(Refusal::ProducerCorrespondence(
                "shared source file contents differ",
            ));
        }
    }
    Ok(())
}
