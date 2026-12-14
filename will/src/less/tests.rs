use std::collections::BTreeMap;

use super::*;
use crate::evaluate::tests::{all_pass, observed, records};
use crate::project::tests::project;
use crate::{LeanName, Outcome, Target};

fn claim(text: &str) -> ClaimId {
    ClaimId::new(text).unwrap()
}

fn node(name: &str, module: &str, uses: &[&str], reaches: &[&str]) -> Declaration {
    Declaration {
        name: name.into(),
        module: LeanModule::new(module).unwrap(),
        uses: uses.iter().map(|used| (*used).into()).collect(),
        reaches: reaches.iter().map(|module| (*module).into()).collect(),
        // The fixture's one derived name; records get the flag from sources.
        derived: name.ends_with(".match_1"),
        // And its one name the sources mention without a proof term using it.
        mentioned: name == "Demo.simp_helper",
    }
}

/// `add_spec` reaches `add` and `helper`, which reaches back: a cycle.
/// `unused` and `leftover` are reached by no theorem.
fn graph() -> Vec<Declaration> {
    vec![
        node("Demo.add", "Demo.Budget.Funs", &[], &["Aeneas.Std"]),
        node(
            "Demo.add_spec",
            "Demo.Budget.Proofs",
            &["Demo.add", "Demo.helper"],
            &["Init.Core"],
        ),
        node("Demo.helper", "Demo.Budget.Proofs", &["Demo.add_spec"], &[]),
        node("Demo.leftover", "Demo.Budget.Funs", &[], &[]),
        node("Demo.leftover.match_1", "Demo.Budget.Funs", &[], &[]),
        node("Demo.simp_helper", "Demo.Budget.Proofs", &[], &[]),
        node("Demo.unused", "Demo.Budget.Proofs", &["Demo.add"], &[]),
    ]
}

fn names(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|item| (*item).to_owned()).collect()
}

#[test]
fn cones_follow_supports_models_and_premises_down_to_declarations() {
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    let lean = EvidenceId::new("add-lean").unwrap();
    records.get_mut(&lean).unwrap().graph = Some(graph());
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let less = Less::new(&evaluator);

    let add = less.cone(&claim("ADD"));
    assert_eq!(add.claims, [claim("ADD"), claim("ADD-MODEL")].into());
    assert_eq!(
        add.evidence,
        ["add-kani", "add-lean", "add-translation"]
            .map(|id| EvidenceId::new(id).unwrap())
            .into()
    );
    assert_eq!(
        add.declarations,
        names(&["Demo.add", "Demo.add_spec", "Demo.helper"])
    );
    assert_eq!(
        add.modules,
        ["Demo.Budget.Funs", "Demo.Budget.Proofs"]
            .map(|module| LeanModule::new(module).unwrap())
            .into()
    );
    assert_eq!(add.reaches, names(&["Aeneas.Std", "Init.Core"]));
    assert!(add.ungraphed.is_empty());

    // AUDIT has no support of its own; it rests on ADD as a premise.
    let audit = less.cone(&claim("AUDIT"));
    assert!(audit.claims.contains(&claim("ADD-MODEL")));
    assert_eq!(audit.declarations, add.declarations);

    // Generated and written modules are told apart.
    assert_eq!(
        less.unreached().unwrap(),
        [
            Unreached {
                module: LeanModule::new("Demo.Budget.Funs").unwrap(),
                generated: true,
                declarations: vec!["Demo.leftover".into()],
                mentioned: Vec::new(),
                auxiliary: vec!["Demo.leftover.match_1".into()],
            },
            Unreached {
                module: LeanModule::new("Demo.Budget.Proofs").unwrap(),
                generated: false,
                declarations: vec!["Demo.unused".into()],
                mentioned: vec!["Demo.simp_helper".into()],
                auxiliary: Vec::new(),
            },
        ]
    );
}

#[test]
fn a_record_without_a_graph_leaves_the_cone_incomplete() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let less = Less::new(&evaluator);
    let cone = less.cone(&claim("ADD-MODEL"));
    // The claimed theorem is in the cone even without a graph.
    assert_eq!(cone.declarations, names(&["Demo.add_spec"]));
    assert_eq!(
        cone.ungraphed,
        [EvidenceId::new("add-lean").unwrap()].into()
    );
    assert!(!cone.settled());
    assert_eq!(
        less.unreached(),
        Err(Withheld {
            ungraphed: vec![EvidenceId::new("add-lean").unwrap()],
            stale: Vec::new(),
        })
    );
}

#[test]
fn open_proofs_rank_by_the_claims_they_hold_back() {
    let project = project();
    let observed = observed(&project);
    let open = Outcome::Open {
        theorems: BTreeMap::from([(
            LeanName::new("Demo.add_spec").unwrap(),
            vec!["sorryAx".into()],
        )]),
        sorry: Vec::new(),
        unfinished: vec!["Demo.helper".into(), "Demo.unused".into()],
    };
    let mut records = records(&project, &observed, &[("add-lean", open)]);
    let lean = EvidenceId::new("add-lean").unwrap();
    records.get_mut(&lean).unwrap().graph = Some(graph());
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let blockers = Less::new(&evaluator).blockers();
    let ranked: Vec<(&str, usize)> = blockers
        .iter()
        .map(|blocker| (blocker.declaration.as_str(), blocker.claims.len()))
        .collect();
    // Every claim reaches add_spec and helper; nothing reaches unused.
    let all = project.claims().count();
    assert_eq!(
        ranked,
        [
            ("Demo.add_spec", all),
            ("Demo.helper", all),
            ("Demo.unused", 0)
        ]
    );
    assert!(
        blockers
            .iter()
            .all(|blocker| blocker.current && blocker.evidence == lean)
    );
}

#[test]
fn a_declaration_is_written_when_its_source_spells_every_part_of_its_name() {
    let source = "namespace Demo\n\nstructure Atom where\n  value : Nat\nderiving Repr, DecidableEq\n\ntheorem lookup_eq_some : True := trivial\n\nprivate def accepted : Bool := true\nend Demo\n";
    let words = source_words(source);
    for written in [
        "Demo.Atom",
        "Demo.Atom.value",
        "Demo.lookup_eq_some",
        "_private.Demo.Sound.0.Demo.accepted",
    ] {
        assert!(written_in(written, &words), "{written}");
    }
    // What Lean derives carries a part the source never spells, `deriving`
    // instances included.
    for derived in [
        "Demo.Atom.recOn",
        "Demo.Atom.value.injEq",
        "Demo.instReprAtom",
        "Demo.instReprAtom.repr",
        "Demo.instDecidableEqAtom.decEq",
        "Demo.lookup_eq_some._proof_1",
        "Demo.accepted.match_1",
        "_private.Demo.Sound.0.Demo.accepted.match_1.splitter",
    ] {
        assert!(!written_in(derived, &words), "{derived}");
    }
}

#[test]
fn without_a_graph_a_claimed_open_theorem_still_holds_its_claims_back() {
    let project = project();
    let observed = observed(&project);
    let open = Outcome::Open {
        theorems: BTreeMap::from([(
            LeanName::new("Demo.add_spec").unwrap(),
            vec!["sorryAx".into()],
        )]),
        sorry: Vec::new(),
        unfinished: vec!["Demo.helper".into()],
    };
    let records = records(&project, &observed, &[("add-lean", open)]);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let blockers = Less::new(&evaluator).blockers();
    let ranked: Vec<(&str, usize, bool)> = blockers
        .iter()
        .map(|blocker| {
            (
                blocker.declaration.as_str(),
                blocker.claims.len(),
                blocker.certain,
            )
        })
        .collect();
    // The named theorem holds back every claim resting on it; whether the
    // helper does is unknown, so it is not called removable.
    let all = project.claims().count();
    assert_eq!(
        ranked,
        [("Demo.add_spec", all, false), ("Demo.helper", 0, false)]
    );
}

#[test]
fn a_stale_graph_is_flagged_and_withholds_pruning() {
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    let lean = EvidenceId::new("add-lean").unwrap();
    let record = records.get_mut(&lean).unwrap();
    record.graph = Some(graph());
    // The checked source changed since the graph was recorded.
    for digest in record.inputs.values_mut() {
        *digest = crate::Sha256::of(b"before the edit");
    }
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let less = Less::new(&evaluator);
    let cone = less.cone(&claim("ADD-MODEL"));
    assert_eq!(cone.stale, [lean.clone()].into());
    assert!(!cone.settled());
    assert_eq!(
        less.unreached(),
        Err(Withheld {
            ungraphed: Vec::new(),
            stale: vec![lean],
        })
    );
    assert!(less.blockers().iter().all(|blocker| !blocker.certain));
}

#[test]
fn a_graph_with_a_dangling_edge_is_refused() {
    let dangling = vec![node(
        "Demo.add_spec",
        "Demo.Budget.Proofs",
        &["Demo.missing"],
        &[],
    )];
    assert!(crate::record::graph_problem(&dangling).is_some());
    assert!(crate::record::graph_problem(&graph()).is_none());
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    let lean = EvidenceId::new("add-lean").unwrap();
    let record = records.get_mut(&lean).unwrap();
    record.graph = Some(dangling);
    assert!(crate::Record::from_json(&record.to_json()).is_err());
    record.graph = Some(graph());
    assert_eq!(
        crate::Record::from_json(&record.to_json()).unwrap(),
        *record
    );
}

#[test]
fn a_declaration_two_checks_compile_keeps_the_wider_checks_mention() {
    // A second check compiles the same modules and one more, whose tactics
    // name simp_helper; it sorts first, so the narrower check is read last.
    let manifest = format!(
        "{}\n[[evidence]]\nid = \"add-full-lean\"\nsummary = \"Lean checks add with its tactics.\"\nconfiguration = \"lean\"\nchecker = \"lean\"\nmodules = [\"Demo.Budget.Types\", \"Demo.Budget.Funs\", \"Demo.Budget.Proofs\", \"Demo.Budget.Tactics\"]\ntheorems = [\"Demo.add_spec\"]\n",
        crate::project::tests::MANIFEST
    );
    let project = crate::Project::new(&manifest, crate::project::tests::pin()).unwrap();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    records.extend(crate::evaluate::tests::records(
        &project,
        &observed,
        &[(
            "add-full-lean",
            crate::evaluate::tests::pass(&project, "add-full-lean"),
        )],
    ));
    let full = EvidenceId::new("add-full-lean").unwrap();
    records.get_mut(&full).unwrap().graph = Some(graph());
    let lean = EvidenceId::new("add-lean").unwrap();
    records.get_mut(&lean).unwrap().graph = Some(
        graph()
            .into_iter()
            .map(|mut node| {
                node.mentioned = false;
                node
            })
            .collect(),
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let less = Less::new(&evaluator);
    let merged = less.merged();
    assert!(merged["Demo.simp_helper"].mentioned);
    assert!(merged["Demo.leftover.match_1"].derived);
    let proofs = less
        .unreached()
        .unwrap()
        .into_iter()
        .find(|item| item.module.as_str() == "Demo.Budget.Proofs")
        .unwrap();
    assert_eq!(proofs.mentioned, ["Demo.simp_helper"]);
    assert_eq!(proofs.declarations, ["Demo.unused"]);
}

#[test]
fn an_escaped_identifier_is_one_component_and_one_word() {
    assert_eq!(
        name_components("Demo.«helper-name».«a.b».c"),
        ["Demo", "helper-name", "a.b", "c"]
    );
    assert_eq!(
        name_components("_private.Demo.Sound.0.Demo.«helper-name»"),
        ["Demo", "helper-name"]
    );
    let source = "namespace Demo\ndef «helper-name» : Nat := 0\ntheorem «a.b» : True := trivial\ninfixl:65 \" +++ \" => Nat.add\nend Demo\n";
    let words = source_words(source);
    for written in [
        "Demo.«helper-name»",
        "Demo.«a.b»",
        "_private.Demo.Sound.0.Demo.«helper-name»",
    ] {
        assert!(written_in(written, &words), "{written}");
    }
    // The syntax a notation command makes is Lean's, though escaped too.
    assert!(!written_in("Demo.«term_+++_»", &words));
    // Defined once and used once: named in source.
    let counts = word_counts([source, "example : Demo.«helper-name» = 0 := rfl\n"]);
    assert!(mentioned_in("Demo.«helper-name»", &counts));
    assert!(!mentioned_in("Demo.«a.b»", &counts));
    // An escape around a plain identifier counts once.
    assert!(!mentioned_in(
        "Demo.plain",
        &word_counts(["def «plain» := 0"])
    ));
}

#[test]
fn a_declaration_a_tactic_names_counts_as_mentioned() {
    // `simp only [helper]` can leave a proof term that never names helper;
    // the source still does, so helper is not reported as unnamed.
    let proofs = "theorem helper : (1 : Nat) = 2 := by sorry\ntheorem goal : True := by simp only [helper]\n";
    let other = "-- nothing here names unused\ntheorem unused : True := trivial\n";
    let counts = word_counts([proofs, other]);
    assert!(mentioned_in("Demo.helper", &counts));
    assert!(mentioned_in("_private.Demo.Proofs.0.Demo.helper", &counts));
    // A comment counts too: mentions over-count, which only withholds advice.
    assert!(mentioned_in("Demo.unused", &counts));
    assert!(!mentioned_in("Demo.goal", &counts));
}
