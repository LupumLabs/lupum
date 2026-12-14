//! Checked declaration sharing for the structural-admission extraction lane.
//!
//! Retained declaration bodies are copied from supplied captures. Sharing checks
//! recognize the recorded owner equality and closed, existing owner repairs.

use std::collections::{BTreeMap, BTreeSet};

use crate::causal_merge::lean;
use crate::proof_tooling::{Error, ErrorCode};
use serde_json::{Value, json};

type Result<T> = std::result::Result<T, Error>;

/// Canonical modules whose bytes the caller must supply to the pure sharing check.
pub const CANONICAL_FILES: &[&str] = &[
    "VersionVector/Types.lean",
    "Station/Types.lean",
    "Station/Funs.lean",
    "CausalStore/Types.lean",
    "DotFun/Types.lean",
    "StationSummary/Types.lean",
    "StationSummary/Funs.lean",
];

/// The two generated source modules in one capture.
#[derive(Clone, Copy)]
pub struct Capture<'a> {
    /// Generated type module, before sharing.
    pub types: &'a str,
    /// Generated function module, before sharing.
    pub functions: &'a str,
}

/// Validated output, constructed before the caller creates destination files.
pub struct Shared {
    /// Seven extraction-root relative Lean file names and their exact contents.
    pub files: BTreeMap<String, String>,
    /// The recorded sharing census and explicit normalization boundary.
    pub inventory: Value,
}

fn need(condition: bool, detail: impl Into<String>) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(Error::new(
            ErrorCode::StructuralSharing,
            "declarations",
            detail,
        ))
    }
}

const SUMMARY_TYPES: [&str; 2] = [
    "/-- [minerva::metis::dot_set::DotSetStation]",
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::closure]",
];
const SUMMARY_FIELDS: [&str; 2] = [
    "/-- [minerva::metis::dot_set::{minerva::metis::dot_set::DotSetStation}::floor]:",
    "/-- [minerva::metis::dot_set::{minerva::metis::dot_set::DotSetStation}::high_water]:",
];
const SUMMARY_READERS: [&str; 4] = [
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::{impl core::ops::function::FnOnce<(&'_ minerva::metis::dot_set::station::StationDots,), minerva::metis::dot_set::DotSetStation> for minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::closure<'_0>}::call_once]:",
    "/-- Trait implementation: [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::{impl core::ops::function::FnOnce<(&'_ minerva::metis::dot_set::station::StationDots,), minerva::metis::dot_set::DotSetStation> for minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::closure<'_0>}]",
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station]:",
    "/-- [minerva::metis::dot_set::reads::dot_set_station_summary_extraction_root]:",
];
const HIGH_WATER: &str =
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::high_water_of]:";
const ABSORPTION: &str = "/-- [minerva::metis::dot_set::station::{minerva::metis::dot_set::station::StationDots}::absorb]: loop body 0:";
// Complete inputs of the existing Station scalar normalizers, after qualification.
const ABSORPTION_RAW: &str = "def metis.dot_set.station.StationDots.absorb_loop.body
  (self : metis.dot_set.station.StationDots) :
  Result (ControlFlow metis.dot_set.station.StationDots (Std.U64 ×
    (alloc.collections.btree.set.BTreeSet Std.U64 Global)))
  := do
  if self.floor < core.num.U64.MAX
  then
    let i ← self.floor + 1#u64
    let (b, bs) ←
      alloc.collections.btree.set.BTreeSet.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
        self.above i
    if b
    then ok (cont { floor := i, above := bs })
    else ok (done (self.floor, bs))
  else ok (done (self.floor, self.above))";
const HIGH_WATER_RAW: &str = "def metis.dot_set.reads.DotSet.high_water_of
  (self : metis.dot_set.DotSet) (station : Std.U32) : Result Std.U64 := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32
      self.stations station
  match o with
  | none => ok 0#u64
  | some slot => metis.dot_set.station.StationDots.high_water slot";
const BORROW: &str = "/-- Trait declaration: [core::borrow::Borrow]";
const ZEROABLE: &str = "/-- Trait declaration: [core::num::nonzero::ZeroablePrimitive]";
const STATION_DOTS: &str = "/-- [minerva::metis::dot_set::station::StationDots]";
const DOT_SET: &str = "/-- [minerva::metis::dot_set::DotSet]";
const DOT: &str = "/-- [minerva::metis::dot::Dot]";
const DOTTED: &str = "/-- [minerva::metis::causal_store::pair::Dotted]";
const DOT_FUN: &str = "/-- [minerva::metis::dot_fun::DotFun]";
const SHARED_TYPES: [(&str, &str); 11] = [
    (BORROW, "VersionVector"),
    (
        "/-- Trait declaration: [core::num::nonzero::private::Sealed]",
        "Station",
    ),
    (ZEROABLE, "Station"),
    (
        "/-- [alloc::collections::btree::map::entry::Entry]",
        "VersionVector",
    ),
    (STATION_DOTS, "Station"),
    (DOT_SET, "Station"),
    (DOTTED, "CausalStore"),
    (DOT, "Station"),
    (DOT_FUN, "DotFun"),
    (SUMMARY_TYPES[0], "StationSummary"),
    (SUMMARY_TYPES[1], "StationSummary"),
];
const OWNED_TYPES: [&str; 5] = [
    "/-- [rhapsody::common::Identity]",
    "/-- [rhapsody::common::ElementId]",
    "/-- [rhapsody::common::Limits]",
    "/-- [rhapsody::common::Resource]",
    "/-- [rhapsody::common::Error]",
];
const READER_TYPES: [&str; 5] = [
    BORROW,
    SUMMARY_TYPES[0],
    SUMMARY_TYPES[1],
    STATION_DOTS,
    DOT_SET,
];
const ZEROABLE_CAPTURED: &str = "structure core.num.nonzero.ZeroablePrimitive (Self : Type) (Self_NonZeroInner : Type) where markerCopyInst : core.marker.Copy Self privateSealedInst : core.num.nonzero.private.Sealed Self markerCopyInst : core.marker.Copy Self_NonZeroInner";
const ZEROABLE_OWNED: &str = "structure core.num.nonzero.ZeroablePrimitive (Self : Type) (Self_NonZeroInner : Type) where markerCopyInst : core.marker.Copy Self privateSealedInst : core.num.nonzero.private.Sealed Self markerCopyInst' : core.marker.Copy Self_NonZeroInner";

fn summary(header: &str) -> bool {
    SUMMARY_FIELDS.contains(&header) || SUMMARY_READERS.contains(&header)
}

fn checked_types<'a>(source: &'a str, expected: &[&str], label: &str) -> Result<Vec<&'a str>> {
    let items = lean::declarations(source)?;
    need(
        lean::declaration_count(source, true) == items.len(),
        format!("{label}: unaccounted declaration"),
    )?;
    let mut seen = BTreeSet::new();
    for item in &items {
        let name = lean::header(item);
        need(
            expected.contains(&name),
            format!("{label}: unaccounted declaration {name}"),
        )?;
        need(
            seen.insert(name),
            format!("{label}: duplicate declaration {name}"),
        )?;
        let count = item
            .lines()
            .filter(|line| {
                let words: &[&str] = if name == SUMMARY_TYPES[1] {
                    &["def"]
                } else {
                    &["structure", "inductive"]
                };
                words.iter().any(|word| {
                    line.strip_prefix(word)
                        .is_some_and(|tail| tail.chars().next().is_some_and(lean::js_whitespace))
                })
            })
            .count();
        need(
            count == 1,
            format!("{label}: expected one inventoried carrier or closure alias {name}"),
        )?;
        need(
            lean::body_declarations(&lean::body(item)?) == 1,
            format!("{label}: unaccounted declaration inside {name}"),
        )?;
    }
    for name in expected {
        need(
            seen.contains(name),
            format!("{label}: missing declaration {name}"),
        )?;
    }
    Ok(items)
}

fn same_type(captured: &str, canonical: &str, name: &str) -> Result<()> {
    if name == ZEROABLE {
        need(
            lean::body(captured)? == ZEROABLE_CAPTURED,
            "pinned captured ZeroablePrimitive body",
        )?;
        need(
            lean::body(canonical)? == ZEROABLE_OWNED,
            "pinned canonical ZeroablePrimitive body",
        )
    } else {
        need(
            lean::body(captured)? == lean::body(canonical)?,
            format!("shared type body: {name}"),
        )
    }
}

fn same_station_body(captured: &str, canonical: &str, name: &str) -> Result<()> {
    let captured = lean::body(captured)?;
    let canonical = lean::body(canonical)?;
    if captured == canonical {
        return Ok(());
    }
    // Compare only complete pinned pre/post pairs; retained declarations are untouched.
    let pair = match name {
        ABSORPTION => Some((
            ABSORPTION_RAW,
            ABSORPTION_RAW
                .replace("core.num.U64.MAX", "MinervaExtract.ScalarLiterals.maxU64")
                .replace("+ 1#u64", "+ MinervaExtract.ScalarLiterals.oneU64"),
        )),
        HIGH_WATER => Some((
            HIGH_WATER_RAW,
            HIGH_WATER_RAW.replace("ok 0#u64", "ok MinervaExtract.ScalarLiterals.zeroU64"),
        )),
        _ => None,
    };
    let matches = if let Some((raw, normalized)) = pair {
        captured == lean::body(raw)? && canonical == lean::body(&normalized)?
    } else {
        false
    };
    need(matches, format!("shared Station body: {name}"))
}

fn owner<'a>(
    canonical: &'a BTreeMap<String, String>,
    module: &str,
    leaf: &str,
) -> Result<Vec<&'a str>> {
    let key = format!("{module}/{leaf}.lean");
    let text = canonical.get(&key).ok_or_else(|| {
        Error::new(
            ErrorCode::StructuralSharing,
            &key,
            "missing canonical owner",
        )
    })?;
    lean::declarations(text)
}

fn emit(
    files: &mut BTreeMap<String, String>,
    module: &str,
    imports: &[&str],
    namespace: &str,
    blocks: &[&str],
    qualify: bool,
) {
    let mut output = String::from(
        "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- Checked shared-owner declaration selection; bodies retain captured source semantics.\n",
    );
    for import in imports {
        output.push_str(&format!("import {import}\n"));
    }
    output.push_str(&format!("open Aeneas Aeneas.Std Result ControlFlow Error\nset_option linter.dupNamespace false\nnoncomputable section\nnamespace {namespace}\n\n"));
    let contents = blocks.join("");
    output.push_str(&if qualify {
        contents.replace("minerva.metis.", "metis.")
    } else {
        contents
    });
    output.push_str(&format!("\nend {namespace}\n"));
    files.insert(format!("{}.lean", module.replace('.', "/")), output);
}

/// Validate both captures against their canonical owners and render all seven modules.
/// No destination is created by this operation, including on any refusal path.
pub fn share(
    admission: Capture<'_>,
    readers_capture: Capture<'_>,
    canonical: &BTreeMap<String, String>,
) -> Result<Shared> {
    let expected_types = SHARED_TYPES
        .iter()
        .map(|(name, _)| *name)
        .chain(OWNED_TYPES)
        .collect::<Vec<_>>();
    let types = checked_types(admission.types, &expected_types, "admission types")?;
    let reader_types = checked_types(readers_capture.types, &READER_TYPES, "reader types")?;
    for (name, module) in SHARED_TYPES {
        same_type(
            lean::exact(&types, name)?,
            lean::exact(&owner(canonical, module, "Types")?, name)?,
            name,
        )?;
    }
    for name in READER_TYPES {
        let module = SHARED_TYPES
            .iter()
            .find(|(header, _)| *header == name)
            .map(|(_, module)| *module)
            .ok_or_else(|| {
                Error::new(
                    ErrorCode::StructuralSharing,
                    name,
                    "missing shared type owner",
                )
            })?;
        same_type(
            lean::exact(&reader_types, name)?,
            lean::exact(&owner(canonical, module, "Types")?, name)?,
            name,
        )?;
        need(
            lean::body(lean::exact(&reader_types, name)?)?
                == lean::body(lean::exact(&types, name)?)?,
            format!("cross-capture reader type: {name}"),
        )?;
    }
    let functions = lean::declarations(admission.functions)?;
    let reader_functions = lean::declarations(readers_capture.functions)?;
    let station = owner(canonical, "Station", "Funs")?;
    let mut shared = Vec::new();
    for block in functions.iter().chain(&reader_functions) {
        let header = lean::header(block);
        if block.starts_with("/-- [minerva::metis::")
            && (!block.starts_with("/-- [minerva::metis::dot_set::reads::") || header == HIGH_WATER)
            && !block.starts_with("/-- [minerva::metis::causal_store::")
            && !summary(header)
        {
            same_station_body(block, lean::exact(&station, header)?, header)?;
            if !shared.contains(&header) {
                shared.push(header);
            }
        }
    }
    let readers = reader_functions
        .iter()
        .copied()
        .filter(|block| {
            block.starts_with("/-- [minerva::metis::dot_set::reads::")
                && !summary(lean::header(block))
        })
        .collect::<Vec<_>>();
    let mut summaries = Vec::new();
    for name in SUMMARY_FIELDS {
        summaries.push(lean::exact(&functions, name)?);
    }
    for name in SUMMARY_READERS {
        summaries.push(lean::exact(&reader_functions, name)?);
    }
    let canonical_summaries = owner(canonical, "StationSummary", "Funs")?;
    for block in &summaries {
        need(
            lean::body(block)?
                == lean::body(lean::exact(&canonical_summaries, lean::header(block))?)?,
            "shared summary body",
        )?;
    }
    for name in SUMMARY_READERS {
        for block in functions.iter().filter(|block| lean::header(block) == name) {
            need(
                lean::body(block)? == lean::body(lean::exact(&reader_functions, name)?)?,
                "cross-capture summary body",
            )?;
        }
    }
    need(
        readers.len() == 6,
        "two readers, loop body/loop and two owned roots",
    )?;
    for block in functions.iter().filter(|block| {
        block.starts_with("/-- [minerva::metis::dot_set::reads::")
            && !summary(lean::header(block))
            && lean::header(block) != HIGH_WATER
    }) {
        need(
            lean::body(block)? == lean::body(lean::exact(&readers, lean::header(block))?)?,
            "cross-capture reader body",
        )?;
    }
    let dotted = lean::exact(&types, DOTTED)?;
    let accessor = lean::exact(
        &functions,
        "/-- [minerva::metis::causal_store::pair::{minerva::metis::causal_store::pair::Dotted<S>}::context]:",
    )?;
    let payload = lean::exact(&types, DOT_FUN)?;
    let owned_types = types
        .iter()
        .copied()
        .filter(|block| OWNED_TYPES.contains(&lean::header(block)))
        .collect::<Vec<_>>();
    let owned_functions = functions
        .iter()
        .copied()
        .filter(|block| block.starts_with("/-- [rhapsody::core#1::"))
        .collect::<Vec<_>>();
    need(
        owned_types.len() == 5 && owned_functions.len() == 9,
        "owned declaration count",
    )?;
    let mut files = BTreeMap::new();
    emit(
        &mut files,
        "StationSummary.Types",
        &["Station.Types"],
        "minerva",
        &SUMMARY_TYPES
            .iter()
            .map(|name| lean::exact(&reader_types, name))
            .collect::<Result<Vec<_>>>()?,
        true,
    );
    emit(
        &mut files,
        "StationSummary.Funs",
        &["StationSummary.Types", "Station.Funs"],
        "minerva",
        &summaries,
        true,
    );
    emit(
        &mut files,
        "CausalStore.Types",
        &["Station.Types"],
        "minerva",
        &[dotted],
        true,
    );
    emit(
        &mut files,
        "CausalStore.Funs",
        &["CausalStore.Types"],
        "minerva",
        &[accessor],
        true,
    );
    let mut reader_output = readers
        .iter()
        .map(|block| (*block).to_owned())
        .collect::<Vec<_>>();
    let last = reader_output
        .last_mut()
        .ok_or_else(|| Error::new(ErrorCode::StructuralSharing, "readers", "missing readers"))?;
    *last = format!("{}\n", last.trim_end_matches(lean::js_whitespace));
    emit(
        &mut files,
        "Station.StructuralReaders",
        &["Station.Funs"],
        "minerva",
        &reader_output.iter().map(String::as_str).collect::<Vec<_>>(),
        true,
    );
    emit(
        &mut files,
        "StructuralAdmission.Types",
        &["Aeneas", "DotFun.Types", "CausalStore.Types"],
        "rhapsody",
        &owned_types,
        false,
    );
    emit(
        &mut files,
        "StructuralAdmission.Funs",
        &[
            "StructuralAdmission.Types",
            "Station.StructuralReaders",
            "StationSummary.Funs",
            "CausalStore.Funs",
        ],
        "rhapsody",
        &owned_functions,
        false,
    );
    let inventory = json!({
        "sharedStationBodies": shared,
        "sharedTypes": SHARED_TYPES.iter().map(|(declaration, module)| json!({"declaration":declaration,"owner":format!("{module}.Types")})).collect::<Vec<_>>(),
        "readerTypes": READER_TYPES, "retainedTypes": OWNED_TYPES,
        "summaries": SUMMARY_FIELDS.into_iter().chain(SUMMARY_READERS).collect::<Vec<_>>(),
        "readers": readers.iter().map(|block| lean::header(block)).collect::<Vec<_>>(),
        "sharedCarrierAndAccessor": ([dotted, accessor, payload].iter().map(|block| lean::header(block)).collect::<Vec<_>>()),
        "admission": owned_functions.iter().map(|block| lean::header(block)).collect::<Vec<_>>(),
        "normalization": "Only declaration selection, whitespace, and minerva qualification inside the minerva namespace. Shared type checks recognize only the exact pinned ZeroablePrimitive final Copy field identifier repair. Shared Station checks also recognize the complete pinned pre/post body pairs of the existing zero and absorption scalar normalizers. No retained body, use, lifetime or Result transformation.",
        "zeroableComparison": {"captured":ZEROABLE_CAPTURED,"canonical":ZEROABLE_OWNED},
        "stationScalarComparisons": [
            {"declaration":ABSORPTION,"normalizer":"normalize-station-absorption.awk"},
            {"declaration":HIGH_WATER,"normalizer":"normalize-station-zero.awk"},
        ],
    });
    Ok(Shared { files, inventory })
}
