//! Preserved structural-sharing controls against the `horatio::structural_admission` library API.

use std::collections::BTreeMap;

use horatio::structural_admission::{self, Capture, Shared};

const DOT: &str = "/-- [minerva::metis::dot::Dot]";
const ROW: &str = "/-- [minerva::metis::dot_set::station::StationDots]";
const CONTEXT: &str = "/-- [minerva::metis::dot_set::DotSet]";
const ZEROABLE: &str = "/-- Trait declaration: [core::num::nonzero::ZeroablePrimitive]";
const SUMMARY: &str = "/-- [minerva::metis::dot_set::DotSetStation]";
const SUMMARY_ALIAS: &str =
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::station::closure]";
const SUMMARY_ROOT: &str =
    "/-- [minerva::metis::dot_set::reads::dot_set_station_summary_extraction_root]:";
const HIGH_WATER: &str =
    "/-- [minerva::metis::dot_set::reads::{minerva::metis::dot_set::DotSet}::high_water_of]:";
const BORROW: &str = "/-- Trait declaration: [core::borrow::Borrow]";

fn canonical() -> BTreeMap<&'static str, &'static str> {
    macro_rules! file {
        ($name:literal) => {
            (
                $name,
                include_str!(concat!("../../proofs/MinervaExtract/", $name, ".lean")),
            )
        };
    }
    BTreeMap::from([
        file!("VersionVector/Types"),
        file!("Station/Types"),
        file!("Station/Funs"),
        file!("CausalStore/Types"),
        file!("CausalStore/Funs"),
        file!("DotFun/Types"),
        file!("StationSummary/Types"),
        file!("StationSummary/Funs"),
        file!("Station/StructuralReaders"),
        file!("StructuralAdmission/Types"),
        file!("StructuralAdmission/Funs"),
    ])
}

fn blocks(source: &str) -> Vec<String> {
    let begin = source.find("/-- ").unwrap();
    let end = source.rfind("\nend ").unwrap();
    let source = &source[begin..end];
    let mut indices = vec![0];
    indices.extend(source.match_indices("\n/-- ").map(|(index, _)| index + 1));
    indices.push(source.len());
    indices
        .windows(2)
        .map(|pair| source[pair[0]..pair[1]].to_owned())
        .collect()
}

fn header(block: &str) -> &str {
    block.split('\n').next().unwrap()
}
fn named(file: &str, name: &str) -> String {
    blocks(canonical()[file])
        .into_iter()
        .find(|block| header(block) == name)
        .unwrap()
}

struct Fixture {
    admission_types: Vec<String>,
    reader_types: Vec<String>,
    admission_functions: Vec<String>,
    reader_functions: Vec<String>,
}

fn fixture() -> Fixture {
    let owners = canonical();
    let mut shared = vec![
        named("VersionVector/Types", BORROW),
        named(
            "Station/Types",
            "/-- Trait declaration: [core::num::nonzero::private::Sealed]",
        ),
        named("Station/Types", ZEROABLE).replace(
            "markerCopyInst' : core.marker.Copy Self_NonZeroInner",
            "markerCopyInst : core.marker.Copy Self_NonZeroInner",
        ),
        named(
            "VersionVector/Types",
            "/-- [alloc::collections::btree::map::entry::Entry]",
        ),
        named("Station/Types", ROW),
        named("Station/Types", CONTEXT),
        named(
            "CausalStore/Types",
            "/-- [minerva::metis::causal_store::pair::Dotted]",
        ),
        named("Station/Types", DOT),
        named("DotFun/Types", "/-- [minerva::metis::dot_fun::DotFun]"),
    ];
    shared.extend(blocks(owners["StationSummary/Types"]));
    shared.extend(blocks(owners["StructuralAdmission/Types"]));
    let mut admission_functions = blocks(owners["CausalStore/Funs"]);
    admission_functions.extend(blocks(owners["Station/StructuralReaders"]));
    admission_functions.push(named("Station/Funs", HIGH_WATER));
    admission_functions.extend(
        blocks(owners["StationSummary/Funs"])
            .into_iter()
            .filter(|block| header(block) != SUMMARY_ROOT),
    );
    admission_functions.extend(blocks(owners["StructuralAdmission/Funs"]));
    let mut reader_functions = blocks(owners["Station/StructuralReaders"]);
    reader_functions.extend(
        blocks(owners["StationSummary/Funs"])
            .into_iter()
            .filter(|block| {
                !block.starts_with(
                    "/-- [minerva::metis::dot_set::{minerva::metis::dot_set::DotSetStation}::",
                )
            }),
    );
    let mut reader_types = vec![named("VersionVector/Types", BORROW)];
    reader_types.extend(blocks(owners["StationSummary/Types"]));
    reader_types.extend([named("Station/Types", ROW), named("Station/Types", CONTEXT)]);
    Fixture {
        admission_types: shared,
        reader_types,
        admission_functions,
        reader_functions,
    }
}

fn run(input: Fixture) -> Result<Shared, horatio::proof_tooling::Error> {
    let wrap = |namespace: &str, declarations: &[String]| {
        format!(
            "namespace {namespace}\n\n{}\nend {namespace}\n",
            declarations.join("")
        )
    };
    let admission_types = wrap("rhapsody", &input.admission_types);
    let admission_functions = wrap("rhapsody", &input.admission_functions);
    let reader_types = wrap("minerva", &input.reader_types);
    let reader_functions = wrap("minerva", &input.reader_functions);
    let owners = canonical()
        .into_iter()
        .map(|(name, text)| (format!("{name}.lean"), text.to_owned()))
        .collect::<BTreeMap<_, _>>();
    structural_admission::share(
        Capture {
            types: &admission_types,
            functions: &admission_functions,
        },
        Capture {
            types: &reader_types,
            functions: &reader_functions,
        },
        &owners,
    )
}

#[test]
fn canonical_carriers_preserve_all_seven_selected_generated_files_byte_for_byte() {
    let shared = run(fixture()).expect("canonical fixture admitted");
    for relative in [
        "StationSummary/Types",
        "StationSummary/Funs",
        "CausalStore/Types",
        "CausalStore/Funs",
        "Station/StructuralReaders",
        "StructuralAdmission/Types",
        "StructuralAdmission/Funs",
    ] {
        assert_eq!(
            shared.files[&format!("{relative}.lean")],
            canonical()[relative],
            "{relative}"
        );
    }
    let inventory = &shared.inventory;
    assert_eq!(inventory["sharedTypes"].as_array().unwrap().len(), 11);
    assert_eq!(inventory["readerTypes"].as_array().unwrap().len(), 5);
    assert_eq!(inventory["retainedTypes"].as_array().unwrap().len(), 5);
    assert_ne!(
        inventory["zeroableComparison"]["captured"],
        inventory["zeroableComparison"]["canonical"]
    );
}

#[test]
fn fresh_pinned_source_shapes_preserve_outputs_and_refuse_scalar_body_mutations() {
    use horatio::structural_admission::{self, Capture};
    let admission_types = include_str!("../src/structural_admission/fixtures/admission-types.lean");
    let admission_functions =
        include_str!("../src/structural_admission/fixtures/admission-funs.lean");
    let reader_types = include_str!("../src/structural_admission/fixtures/readers-types.lean");
    let reader_functions = include_str!("../src/structural_admission/fixtures/readers-funs.lean");
    let provenance: serde_json::Value = serde_json::from_str(include_str!(
        "../src/structural_admission/fixtures/provenance.json"
    ))
    .unwrap();
    for (name, bytes) in [
        ("admission-types.lean", admission_types),
        ("admission-funs.lean", admission_functions),
        ("readers-types.lean", reader_types),
        ("readers-funs.lean", reader_functions),
    ] {
        assert_eq!(
            horatio::proof_tooling::sha256(bytes.as_bytes()),
            provenance["files"][name]
        );
    }
    let owners = canonical()
        .into_iter()
        .map(|(name, text)| (format!("{name}.lean"), text.to_owned()))
        .collect::<BTreeMap<_, _>>();
    let inspect = |functions: &str, owners: &BTreeMap<String, String>| {
        structural_admission::share(
            Capture {
                types: admission_types,
                functions,
            },
            Capture {
                types: reader_types,
                functions: reader_functions,
            },
            owners,
        )
    };
    let shared = inspect(admission_functions, &owners).expect("fresh pinned owner comparisons");
    assert_eq!(shared.files.len(), 7);
    for (file, contents) in &shared.files {
        assert_eq!(contents, &owners[file], "fresh captured {file}");
    }
    let absorption = "/-- [minerva::metis::dot_set::station::{minerva::metis::dot_set::station::StationDots}::absorb]: loop body 0:";
    for (name, old, new) in [
        (absorption, "core.num.U64.MAX", "core.num.U64.MIN"),
        (absorption, "+ 1#u64", "+ 2#u64"),
        (absorption, "self.above i", "self.above self.floor"),
        (
            absorption,
            "core.core.clone.CloneGlobal",
            "core.core.clone.OtherClone",
        ),
        (
            absorption,
            "else ok (done (self.floor, bs))",
            "else ok (done (i, bs))",
        ),
        (
            absorption,
            "core.num.U64.MAX",
            "MinervaExtract.ScalarLiterals.maxU64",
        ),
        (
            absorption,
            "  else ok (done (self.floor, self.above))",
            "  else ok (done (self.floor, self.above))\ndef extra := 0",
        ),
        (HIGH_WATER, "ok 0#u64", "ok 1#u64"),
        (HIGH_WATER, "station : Std.U32", "station : Std.U64"),
        (
            HIGH_WATER,
            "self.stations station",
            "self.stations self.floor",
        ),
    ] {
        let original = blocks(admission_functions)
            .into_iter()
            .find(|block| header(block) == name)
            .expect("actual captured declaration");
        assert!(original.contains(old), "actual mutation target {old}");
        let changed = original.replace(old, new);
        assert_ne!(changed, original);
        let changed = admission_functions.replacen(&original, &changed, 1);
        let error = inspect(&changed, &owners)
            .err()
            .expect("changed full body refused");
        assert!(error.to_string().contains("shared Station body"), "{error}");
    }
    let mut changed_owner = owners.clone();
    let station = changed_owner.get_mut("Station/Funs.lean").unwrap();
    let original = station.clone();
    *station = station.replace("ScalarLiterals.maxU64", "ScalarLiterals.zeroU64");
    assert_ne!(*station, original);
    let error = inspect(admission_functions, &changed_owner)
        .err()
        .expect("the canonical half of the full pair is pinned too");
    assert!(error.to_string().contains("shared Station body"), "{error}");
}

fn change(items: &mut [String], name: &str, mutate: impl FnOnce(&str) -> String) {
    let item = items
        .iter_mut()
        .find(|block| header(block) == name)
        .unwrap();
    let changed = mutate(item);
    assert_ne!(*item, changed, "negative control must change {name}");
    *item = changed;
}
fn extra_field(block: &str) -> String {
    format!("{}\n  unaccounted : Std.U64\n\n", block.trim_end())
}
const NEW_CARRIER: &str =
    "/-- [minerva::metis::Uncovered]\nstructure metis.Uncovered where\n  value : Std.U64\n\n";

macro_rules! control {
    ($name:ident, $label:literal, $reason:literal, $mutate:expr) => {
        #[test]
        fn $name() {
            let mut input = fixture();
            ($mutate)(&mut input);
            let error = run(input).err().expect(concat!("must refuse ", $label));
            let diagnostic = error.to_string();
            assert!(diagnostic.contains($reason), "{}: {diagnostic}", $label);
        }
    };
}

control!(
    added_dot_field,
    "added Dot field",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, DOT, extra_field)
);
control!(
    added_station_dots_field,
    "added StationDots field",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, ROW, extra_field)
);
control!(
    added_dot_set_field,
    "added DotSet field",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, CONTEXT, extra_field)
);
control!(
    altered_dotted_carrier,
    "altered Dotted carrier",
    "shared type body",
    |i: &mut Fixture| change(
        &mut i.admission_types,
        "/-- [minerva::metis::causal_store::pair::Dotted]",
        extra_field
    )
);
control!(
    altered_dot_fun_carrier,
    "altered DotFun carrier",
    "shared type body",
    |i: &mut Fixture| change(
        &mut i.admission_types,
        "/-- [minerva::metis::dot_fun::DotFun]",
        extra_field
    )
);
control!(
    altered_borrow_field_type,
    "altered Borrow field type",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, BORROW, |b| b
        .replace("Result Borrowed", "Result Self"))
);
control!(
    altered_sealed_carrier,
    "altered Sealed carrier",
    "shared type body",
    |i: &mut Fixture| change(
        &mut i.admission_types,
        "/-- Trait declaration: [core::num::nonzero::private::Sealed]",
        extra_field
    )
);
control!(
    altered_entry_constructor,
    "altered Entry constructor",
    "shared type body",
    |i: &mut Fixture| change(
        &mut i.admission_types,
        "/-- [alloc::collections::btree::map::entry::Entry]",
        |b| b.replace("| Vacant :", "| Changed :")
    )
);
control!(
    zeroable_non_name_change,
    "ZeroablePrimitive non-name change",
    "pinned captured ZeroablePrimitive body",
    |i: &mut Fixture| change(&mut i.admission_types, ZEROABLE, |b| b.replace(
        "core.marker.Copy Self_NonZeroInner",
        "core.marker.Copy Self"
    ))
);
control!(
    zeroable_different_identifier,
    "ZeroablePrimitive different identifier",
    "pinned captured ZeroablePrimitive body",
    |i: &mut Fixture| change(&mut i.admission_types, ZEROABLE, |b| b.replace(
        "markerCopyInst : core.marker.Copy Self_NonZeroInner",
        "arbitrary : core.marker.Copy Self_NonZeroInner"
    ))
);
control!(
    mismatched_reader_station_dots,
    "mismatched reader StationDots",
    "shared type body",
    |i: &mut Fixture| change(&mut i.reader_types, ROW, extra_field)
);
control!(
    mismatched_reader_dot_set,
    "mismatched reader DotSet",
    "shared type body",
    |i: &mut Fixture| change(&mut i.reader_types, CONTEXT, extra_field)
);
control!(
    matching_altered_carriers_in_both_captures,
    "matching altered carriers in both captures",
    "shared type body",
    |i: &mut Fixture| {
        change(&mut i.admission_types, CONTEXT, extra_field);
        change(&mut i.reader_types, CONTEXT, extra_field);
    }
);
control!(
    altered_station_summary_carrier,
    "altered station summary carrier",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, SUMMARY, extra_field)
);
control!(
    altered_actual_closure_alias,
    "altered actual closure alias",
    "shared type body",
    |i: &mut Fixture| change(&mut i.admission_types, SUMMARY_ALIAS, |b| b
        .replace("Std.U32", "Std.U64"))
);
control!(
    mismatched_reader_summary,
    "mismatched reader summary",
    "shared type body",
    |i: &mut Fixture| change(&mut i.reader_types, SUMMARY, extra_field)
);
control!(
    mismatched_reader_borrow,
    "mismatched reader Borrow",
    "shared type body",
    |i: &mut Fixture| change(&mut i.reader_types, BORROW, |b| b
        .replace("Result Borrowed", "Result Self"))
);
control!(
    new_uncovered_alias,
    "new uncovered alias",
    "unaccounted declaration",
    |i: &mut Fixture| i
        .admission_types
        .push("/-- [minerva::metis::UncoveredAlias]\ndef metis.UncoveredAlias := Std.U32\n".into())
);
control!(
    changed_summary_getter,
    "changed summary getter",
    "shared summary body",
    |i: &mut Fixture| change(
        &mut i.admission_functions,
        "/-- [minerva::metis::dot_set::{minerva::metis::dot_set::DotSetStation}::floor]:",
        |b| b.replace("ok self.floor", "ok self.high_water")
    )
);
control!(
    changed_reused_high_water_reader,
    "changed reused high-water reader",
    "shared Station body",
    |i: &mut Fixture| change(&mut i.admission_functions, HIGH_WATER, |b| b
        .replace("MinervaExtract.ScalarLiterals.zeroU64", "1#u64"))
);
control!(
    missing_admission_carrier,
    "missing admission carrier",
    "missing declaration",
    |i: &mut Fixture| i.admission_types.retain(|b| header(b) != DOT)
);
control!(
    duplicate_admission_carrier,
    "duplicate admission carrier",
    "duplicate declaration",
    |i: &mut Fixture| i.admission_types.push(named("Station/Types", DOT))
);
control!(
    new_uncovered_admission_carrier,
    "new uncovered admission carrier",
    "unaccounted declaration",
    |i: &mut Fixture| i.admission_types.push(NEW_CARRIER.into())
);
control!(
    undocumented_extra_carrier,
    "undocumented extra carrier",
    "unaccounted declaration",
    |i: &mut Fixture| i
        .admission_types
        .push("structure metis.Hidden where\n  value : Std.U64\n".into())
);
control!(
    inline_extra_carrier,
    "inline extra carrier inside retained block",
    "unaccounted declaration",
    |i: &mut Fixture| i
        .admission_types
        .push("@[reducible] structure metis.Hidden where\n  value : Std.U64\n".into())
);
control!(
    missing_owned_type,
    "missing owned type",
    "missing declaration",
    |i: &mut Fixture| i
        .admission_types
        .retain(|b| header(b) != "/-- [rhapsody::common::Error]")
);
control!(
    duplicate_owned_type,
    "duplicate owned type",
    "duplicate declaration",
    |i: &mut Fixture| i.admission_types.push(named(
        "StructuralAdmission/Types",
        "/-- [rhapsody::common::Error]"
    ))
);
control!(
    new_uncovered_owned_type,
    "new uncovered owned type",
    "unaccounted declaration",
    |i: &mut Fixture| i.admission_types.push(
        "/-- [rhapsody::common::Uncovered]\nstructure common.Uncovered where\n  value : Std.U64\n"
            .into()
    )
);
control!(
    missing_reader_carrier,
    "missing reader carrier",
    "missing declaration",
    |i: &mut Fixture| {
        i.reader_types.pop();
    }
);
control!(
    duplicate_reader_carrier,
    "duplicate reader carrier",
    "duplicate declaration",
    |i: &mut Fixture| i.reader_types.push(named("Station/Types", ROW))
);
control!(
    new_uncovered_reader_carrier,
    "new uncovered reader carrier",
    "unaccounted declaration",
    |i: &mut Fixture| i.reader_types.push(NEW_CARRIER.into())
);
