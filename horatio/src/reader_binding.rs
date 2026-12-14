//! Reader-specific decoding and name proposals. Acceptance belongs to Marcellus.

use serde::Deserialize;
use std::fmt;

/// Maximum bytes in one operational Lean export, checked before parsing.
pub const MAX_EXPORT_BYTES: usize = 8 * 1024 * 1024;
/// Maximum declarations per export.
pub const MAX_DECLARATIONS: usize = 1024;
/// Maximum ordered atoms per export.
pub const MAX_ATOMS: usize = 1_000_000;

/// A decoded structural value or resolved declaration reference.
#[derive(Debug)]
pub enum RecordAtom {
    /// Exact value, outside the renaming map.
    Value(String),
    /// Losslessly encoded Lean name.
    Reference(String),
}

/// An untrusted declaration record submitted to the independent auditor.
#[derive(Debug)]
pub struct DeclarationRecord {
    /// Losslessly encoded Lean name.
    pub name: String,
    /// Ordered encoding supplied by the pinned Lean exporter.
    pub atoms: Vec<RecordAtom>,
}

/// A decoded pair of exports and the fixed Reader renaming proposal.
///
/// This type carries no correspondence or semantic acceptance. Its records
/// still require an independent audit and binding to the source artifacts.
#[derive(Debug)]
pub struct ReaderBindingProposal {
    source: Vec<DeclarationRecord>,
    target: Vec<DeclarationRecord>,
    renames: Vec<(String, String)>,
}

/// A bounded refusal at the Reader export boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingRefusal {
    /// Input, declaration, atom, or name budget exceeded.
    Limit,
    /// Invalid JSON, unknown fields, duplicate fields, or unsupported atom.
    Encoding,
    /// Schema or endpoint role differs from the selected protocol.
    Protocol,
    /// A selected Reader root is absent or a declaration name is unclassified.
    Scope,
}

impl fmt::Display for BindingRefusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Reader binding proposal refused: {self:?}")
    }
}

impl std::error::Error for BindingRefusal {}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Export {
    schema: u32,
    role: String,
    declarations: Vec<WireDeclaration>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireDeclaration {
    name: Vec<String>,
    atoms: Vec<(String, Payload)>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Payload {
    Value(String),
    Name(Vec<String>),
}

fn name(parts: &[String]) -> Result<String, BindingRefusal> {
    if parts.is_empty() || parts.len() > 128 {
        return Err(BindingRefusal::Encoding);
    }
    for part in parts {
        if part.len() > 1024 {
            return Err(BindingRefusal::Limit);
        }
        match part.as_bytes() {
            [b's', ..] => {}
            [b'n', b'0'] => {}
            [b'n', first, rest @ ..]
                if (b'1'..=b'9').contains(first) && rest.iter().all(u8::is_ascii_digit) => {}
            _ => return Err(BindingRefusal::Encoding),
        }
    }
    serde_json::to_string(parts).map_err(|_| BindingRefusal::Encoding)
}

fn decode(input: &str, role: &str) -> Result<Vec<WireDeclaration>, BindingRefusal> {
    if input.len() > MAX_EXPORT_BYTES {
        return Err(BindingRefusal::Limit);
    }
    let export: Export = serde_json::from_str(input).map_err(|_| BindingRefusal::Encoding)?;
    if export.schema != 1 || export.role != role {
        return Err(BindingRefusal::Protocol);
    }
    if export.declarations.is_empty() || export.declarations.len() > MAX_DECLARATIONS {
        return Err(BindingRefusal::Limit);
    }
    let mut remaining = MAX_ATOMS;
    for declaration in &export.declarations {
        remaining = remaining
            .checked_sub(declaration.atoms.len())
            .ok_or(BindingRefusal::Limit)?;
    }
    Ok(export.declarations)
}

fn records(wire: Vec<WireDeclaration>) -> Result<Vec<DeclarationRecord>, BindingRefusal> {
    wire.into_iter()
        .map(|declaration| {
            let atoms = declaration
                .atoms
                .into_iter()
                .map(|(tag, payload)| match (tag.as_str(), payload) {
                    ("value", Payload::Value(value)) => Ok(RecordAtom::Value(value)),
                    ("reference", Payload::Name(parts)) => Ok(RecordAtom::Reference(name(&parts)?)),
                    _ => Err(BindingRefusal::Encoding),
                })
                .collect::<Result<_, _>>()?;
            Ok(DeclarationRecord {
                name: name(&declaration.name)?,
                atoms,
            })
        })
        .collect()
}

const NOMINAL: [(&str, &str); 6] = [
    (
        "minerva.kairos.stamp.wire.DecodeError",
        "ReaderBeforeStampDecodeError",
    ),
    (
        "minerva.metis.version_vector.wire.DecodeError",
        "ReaderBeforeVectorDecodeError",
    ),
    (
        "minerva.metis.epoch.snapshot.decode.reader.CountPreflightError",
        "ReaderBeforeCountPreflightError",
    ),
    (
        "minerva.metis.epoch.snapshot.error.EpochLedgerCollection",
        "ReaderBeforeEpochLedgerCollection",
    ),
    (
        "minerva.metis.epoch.snapshot.error.EpochLedgerVectorField",
        "ReaderBeforeEpochLedgerVectorField",
    ),
    (
        "minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError",
        "ReaderBeforeEpochLedgerDecodeError",
    ),
];

const INSTANCES: [(&str, &str); 6] = [
    (
        "instDiscriminantDecodeErrorIsize",
        "instDiscriminantReaderBeforeStampDecodeErrorIsize",
    ),
    (
        "instDiscriminantDecodeErrorIsize_1",
        "instDiscriminantReaderBeforeVectorDecodeErrorIsize",
    ),
    (
        "instDiscriminantCountPreflightErrorIsize",
        "instDiscriminantReaderBeforeCountPreflightErrorIsize",
    ),
    (
        "instDiscriminantEpochLedgerCollectionIsize",
        "instDiscriminantReaderBeforeEpochLedgerCollectionIsize",
    ),
    (
        "instDiscriminantEpochLedgerVectorFieldIsize",
        "instDiscriminantReaderBeforeEpochLedgerVectorFieldIsize",
    ),
    (
        "instDiscriminantEpochLedgerDecodeErrorIsize",
        "instDiscriminantReaderBeforeEpochLedgerDecodeErrorIsize",
    ),
];

fn parts(path: &str) -> Vec<String> {
    path.split('.').map(|part| format!("s{part}")).collect()
}

fn renamed(source: &[String]) -> Result<String, BindingRefusal> {
    if source.first().map(String::as_str) == Some("sminerva") {
        let mut target = source.to_vec();
        for (path, leaf) in NOMINAL {
            let prefix = parts(path);
            if target.starts_with(&prefix) {
                target[prefix.len() - 1] = format!("s{leaf}");
                break;
            }
        }
        target.splice(..0, ["sRepair".into(), "sReaderBefore".into()]);
        return name(&target);
    }
    for (from, to) in INSTANCES {
        if source == [format!("s{from}")] {
            return name(&[format!("s{to}")]);
        }
    }
    Err(BindingRefusal::Scope)
}

impl ReaderBindingProposal {
    /// Decodes both endpoints and proposes the reviewed Reader name map.
    ///
    /// # Errors
    /// Refuses unsupported encodings, resource excess, wrong roles, missing
    /// extraction roots, and names outside the fixed proposal policy.
    pub fn parse(raw: &str, baseline: &str) -> Result<Self, BindingRefusal> {
        let source = decode(raw, "raw")?;
        let target = decode(baseline, "baseline")?;
        for root in [
            "snapshot_reader_extraction_root",
            "snapshot_reader_remaining_extraction_root",
            "read_count",
        ] {
            let expected = parts(&format!(
                "minerva.metis.epoch.snapshot.decode.reader.{root}"
            ));
            if !source
                .iter()
                .any(|declaration| declaration.name == expected)
            {
                return Err(BindingRefusal::Scope);
            }
        }
        let renames = source
            .iter()
            .map(|declaration| Ok((name(&declaration.name)?, renamed(&declaration.name)?)))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            source: records(source)?,
            target: records(target)?,
            renames,
        })
    }

    /// Raw declarations submitted to the independent auditor.
    pub fn source(&self) -> &[DeclarationRecord] {
        &self.source
    }

    /// Baseline declarations submitted to the independent auditor.
    pub fn target(&self) -> &[DeclarationRecord] {
        &self.target
    }

    /// Proposed source-to-baseline name pairs.
    pub fn renames(&self) -> &[(String, String)] {
        &self.renames
    }
}

#[cfg(test)]
mod tests;
