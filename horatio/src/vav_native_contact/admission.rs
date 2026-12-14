use super::*;

fn normalize(raw: &Value, declared_destination: &str) -> Result<Value> {
    need(
        !declared_destination.is_empty(),
        Reason::Provenance,
        "empty declared destination",
    )?;
    need(
        declared_destination.len() <= MAX_LLBC_BYTES,
        Reason::Limit,
        "declared destination bound",
    )?;
    need(
        raw["translated"]["options"]["dest_file"].as_str() == Some(declared_destination),
        Reason::Provenance,
        "declared destination differs",
    )?;
    let mut names = BTreeMap::new();
    for entry in array(&raw["translated"]["short_names"])? {
        let fields = object(entry)?;
        need(
            fields.len() == 2 && fields.contains_key("key") && fields.contains_key("value"),
            Reason::Provenance,
            "short-name entry fields",
        )?;
        let (kind, id) = only(&entry["key"])?;
        need(
            ["Fun", "Type", "Global", "TraitDecl", "TraitImpl"].contains(&kind),
            Reason::Provenance,
            "short-name key kind",
        )?;
        let id = natural(id)?;
        need(
            names.insert((kind.to_owned(), id), entry.clone()).is_none(),
            Reason::Provenance,
            "duplicate typed short-name key",
        )?;
    }
    let mut normalized = raw.clone();
    normalized["translated"]["short_names"] = Value::Array(names.into_values().collect());
    normalized["translated"]["options"]["dest_file"] = "<declared-destination>".into();
    Ok(normalized)
}

fn sources(raw: &Value, pins: &Value, supplied: &[SourceBinding<'_>]) -> Result<()> {
    need(
        supplied.len() == SOURCE_PATHS.len(),
        Reason::Provenance,
        "source binding count",
    )?;
    let mut bindings = BTreeMap::new();
    let mut total = 0usize;
    for source in supplied {
        need(
            SOURCE_PATHS.contains(&source.path),
            Reason::Provenance,
            "unreviewed source path",
        )?;
        need(
            bindings.insert(source.path, source.contents).is_none(),
            Reason::Provenance,
            "duplicate source binding",
        )?;
        total = total
            .checked_add(source.contents.len())
            .ok_or_else(|| error(Reason::Limit, "source binding byte overflow"))?;
        need(
            total <= MAX_LLBC_BYTES,
            Reason::Limit,
            "source binding byte bound",
        )?;
        need(
            pins["sources"][source.path].as_str() == Some(sha(source.contents.as_bytes()).as_str()),
            Reason::Provenance,
            "source binding differs",
        )?;
    }
    let mut embedded = BTreeSet::new();
    for file in array(&raw["translated"]["files"])? {
        if let Some(contents) = file["contents"].as_str() {
            let name = file["name"]["Local"]
                .as_str()
                .ok_or_else(|| error(Reason::Provenance, "embedded source path"))?;
            need(
                embedded.insert(name),
                Reason::Provenance,
                "duplicate embedded source",
            )?;
            need(
                bindings.get(name).copied() == Some(contents),
                Reason::Provenance,
                "embedded source differs",
            )?;
        }
    }
    need(
        embedded.len() == SOURCE_PATHS.len(),
        Reason::Provenance,
        "embedded source count",
    )
}

pub(super) fn check(
    document: &projector::Document<'_>,
    pins: &Value,
    supplied: &[SourceBinding<'_>],
    declared_destination: &str,
) -> Result<()> {
    need(pins["format"] == FORMAT, Reason::Provenance, "pin format")?;
    sources(document.raw, pins, supplied)?;
    let normalized = normalize(document.raw, declared_destination)?;
    need(
        fingerprint(&normalized)? == bindings::NORMALIZED_SHA256,
        Reason::Provenance,
        "complete normalized document differs",
    )?;
    for id in FUNCTIONS {
        need(
            pins["functions"][id.to_string()].as_str()
                == Some(fingerprint(&document.function(*id)?)?.as_str()),
            Reason::Provenance,
            format!("function {id} binding"),
        )?;
    }
    let types = array(&document.raw["translated"]["type_decls"])?;
    for id in TYPES {
        let declared = types
            .get(*id as usize)
            .ok_or_else(|| error(Reason::Unsupported, format!("missing type {id}")))?;
        let actual = document.resolved(declared)?;
        need(
            actual["def_id"] == *id,
            Reason::Unsupported,
            "type ordinal/identity",
        )?;
        need(
            pins["types"][id.to_string()].as_str() == Some(fingerprint(&actual)?.as_str()),
            Reason::Provenance,
            format!("type {id} binding"),
        )?;
    }
    Ok(())
}
