//! Repository-only checks against canonical models and actual Bounds sources.

use horatio::bounds_observation::{
    self as bounds, Mutation, NEW_FUNCTIONS, NEW_TYPES, Reason, SHARED_FUNCTIONS, SHARED_TYPES,
};

const SHARED_TYPES_TEXT: &str = include_str!("../../proofs/Issy/Issy/Lifecycle/Types.lean");
const SHARED_FUNS_TEXT: &str = include_str!("../../proofs/Issy/Issy/Lifecycle/Funs.lean");
const BOUNDS: &str = include_str!("../../proofs/Issy/Issy/Lifecycle/Bounds.lean");

fn block<'a>(source: &'a str, name: &str) -> &'a str {
    let starts: Vec<_> = ["structure", "def", "noncomputable def"]
        .into_iter()
        .flat_map(|kind| {
            source
                .match_indices(&format!("\n{kind} {name}"))
                .map(|(index, _)| index)
                .filter(|index| {
                    source.as_bytes()[index + kind.len() + name.len() + 2].is_ascii_whitespace()
                })
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(starts.len(), 1, "one actual declaration for {name}");
    let code = starts[0];
    let begin = source[..code].rfind("/--").unwrap();
    let after = &source[code..];
    let end = after
        .find("\n\n/--")
        .or_else(|| after.find("\n\nend issy_lifecycle"))
        .unwrap();
    &source[begin..code + end]
}

fn generated() -> (String, String) {
    let file = |canonical: &str, shared: &[&str], new: &[&str], types: bool| {
        let header = canonical
            .split_once("namespace issy_lifecycle\n")
            .unwrap()
            .0;
        let header = if types {
            header.replacen("import Desc.Discriminant\n", "", 1)
        } else {
            header.to_owned()
        };
        let blocks: Vec<_> = shared
            .iter()
            .map(|name| block(canonical, name))
            .chain(new.iter().map(|name| block(BOUNDS, name)))
            .collect();
        format!(
            "{header}namespace issy_lifecycle\n\n{}\n\nend issy_lifecycle\n",
            blocks.join("\n\n")
        )
    };
    (
        file(SHARED_TYPES_TEXT, SHARED_TYPES, NEW_TYPES, true),
        file(SHARED_FUNS_TEXT, SHARED_FUNCTIONS, NEW_FUNCTIONS, false),
    )
}

#[test]
fn reconciliation_retains_actual_bodies_and_complete_inventory() {
    let (types, funs) = generated();
    let prepared = bounds::prepare(&types, &funs, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT).unwrap();
    assert_eq!(prepared.source(), BOUNDS);
    assert_eq!(prepared.inventory().types.new.len(), 5);
    assert_eq!(prepared.inventory().functions.new.len(), 11);
}

#[test]
fn shared_restoration_drift_is_refused() {
    let (types, funs) = generated();
    let changed = bounds::replace_once(
        &funs,
        "  ok (self.resource, back, back'a)",
        "  ok (self.resource, back'a, back)",
    )
    .unwrap();
    assert_eq!(
        bounds::prepare(&types, &changed, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT)
            .unwrap_err()
            .reason,
        Reason::SharedBody
    );
}

#[test]
fn extra_duplicate_and_forbidden_declarations_are_refused() {
    let (types, funs) = generated();
    for changed in [
        types.replacen(
            "structure bounds.Bounds where",
            "structure bounds.Foreign where",
            1,
        ),
        types.replacen(
            "structure bounds.BoundsRefusal where",
            "structure bounds.Bounds where",
            1,
        ),
        types.replacen(
            "structure bounds.Bounds where",
            "axiom bad : True\nstructure bounds.Bounds where",
            1,
        ),
    ] {
        assert!(bounds::prepare(&changed, &funs, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT).is_err());
    }
}

#[test]
fn appended_commands_cannot_escape_actual_generated_inventory() {
    let (types, funs) = generated();
    for addition in [
        "\nabbrev bounds.Foreign := Unit",
        "\n  theorem bounds.Foreign : True := by trivial",
        "\n  set_option maxHeartbeats 1",
        "\n  #check bounds.Bounds",
        "; abbrev bounds.Foreign := Unit",
        "\n  assert_not_exists bounds.Unreviewed",
        "\n  assert_not_imported Unreviewed.Module",
        "\n  with_weak_namespace Unreviewed def foreign := Unit",
        "\n  /-! unreviewed module documentation -/",
        "\n  /-- unreviewed declaration documentation -/",
    ] {
        let changed = bounds::replace_once(
            &types,
            "  pair : release.borrowed.field.Pair",
            &format!("  pair : release.borrowed.field.Pair{addition}"),
        )
        .unwrap();
        assert_eq!(
            bounds::prepare(&changed, &funs, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT)
                .unwrap_err()
                .reason,
            Reason::Shape,
            "{addition}"
        );
        let changed = bounds::replace_once(
            &funs,
            "  ok self.pair.left",
            &format!("  ok self.pair.left{addition}"),
        )
        .unwrap();
        assert_eq!(
            bounds::prepare(&types, &changed, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT)
                .unwrap_err()
                .reason,
            Reason::Shape,
            "{addition}"
        );
    }
}

#[test]
fn actual_source_comments_cannot_hide_unreviewed_commands() {
    let (types, funs) = generated();
    for command in [
        "abbrev bounds.Foreign := Unit",
        "theorem bounds.Foreign : True := by trivial",
        "assert_not_exists bounds.Unreviewed",
    ] {
        let changed = bounds::replace_once(
            &types,
            "Visibility: public -/\nstructure bounds.Bounds where",
            &format!("Visibility: public -/ {command} /-\n-/\nstructure bounds.Bounds where"),
        )
        .unwrap();
        assert_eq!(
            bounds::prepare(&changed, &funs, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT)
                .unwrap_err()
                .reason,
            Reason::Shape
        );
        let changed = bounds::replace_once(
            &funs,
            "Visibility: public -/\ndef bounds.Bounds.lower",
            &format!("Visibility: public -/ {command} /-\n-/\ndef bounds.Bounds.lower"),
        )
        .unwrap();
        assert_eq!(
            bounds::prepare(&types, &changed, SHARED_TYPES_TEXT, SHARED_FUNS_TEXT)
                .unwrap_err()
                .reason,
            Reason::Shape
        );
    }
}

#[test]
fn actual_source_mutations_are_nonvacuous() {
    let bounds = include_str!("../../proofs/Issy/lifecycle/bounds.rs");
    let leaf = include_str!("../../proofs/Issy/contract/try_bounds_u32.rs");
    let observer = include_str!("../../proofs/Issy/lifecycle/bounds_intuit.rs");
    for mutation in Mutation::ALL {
        let source = match mutation.path() {
            "contract/try_bounds_u32.rs" => leaf,
            "lifecycle/bounds.rs" => bounds,
            "lifecycle/bounds_intuit.rs" => observer,
            path => panic!("unenrolled mutation source: {path}"),
        };
        assert_ne!(mutation.apply(source).unwrap(), source);
        assert!(mutation.apply("").is_err());
        assert!(mutation.apply(&format!("{source}\n{source}")).is_err());
    }
}

#[test]
fn actual_issy_registry_closure_is_finite_and_pinned() {
    let packages = bounds::registry_packages(include_str!("../../Cargo.lock")).unwrap();
    assert!(!packages.is_empty());
    assert!(packages.len() < 64);
    assert!(packages.iter().all(|package| package.checksum.len() == 64));
}
