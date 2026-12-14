use std::collections::BTreeMap;

use proptest::prelude::*;

use super::*;
use crate::fixture::{THEOREM, pin, project};
pub(crate) use crate::fixture::{all_pass, observed, pass, records};
use crate::{PointerWidth, SorrySite};

fn id(text: &str) -> EvidenceId {
    EvidenceId::new(text).unwrap()
}

fn claim(text: &str) -> ClaimId {
    ClaimId::new(text).unwrap()
}

fn refused() -> Outcome {
    Outcome::Refused {
        diagnostic: "unsupported".into(),
    }
}

fn open() -> Outcome {
    Outcome::Open {
        theorems: BTreeMap::from([(LeanName::new(THEOREM).unwrap(), vec!["sorryAx".into()])]),
        sorry: vec![SorrySite {
            module: crate::LeanModule::new("Demo.Budget.Proofs").unwrap(),
            line: 4,
            column: 8,
        }],
        unfinished: Vec::new(),
    }
}

#[test]
fn every_check_current_supports_every_checked_claim() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("ADD")).status,
        ClaimStatus::Supported
    );
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Supported
    );
    let audit = evaluator.claim(&claim("AUDIT"));
    assert_eq!(
        audit.status,
        ClaimStatus::Unsupported,
        "no support of its own"
    );
    assert_eq!(audit.premises, [(claim("ADD"), ClaimStatus::Supported)]);
    assert!(evaluator.open_sorry().is_empty());
}

#[test]
fn a_refused_translation_leaves_the_model_theorem_on_the_model() {
    let project = project();
    let observed = observed(&project);
    let records = records(
        &project,
        &observed,
        &[
            ("add-translation", refused()),
            ("add-lean", pass(&project, "add-lean")),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Supported
    );
    let add = evaluator.claim(&claim("ADD"));
    assert_eq!(add.status, ClaimStatus::Suspended, "Kani has not run");
    assert_eq!(add.supports[1].status(), SupportStatus::ModelOnly);
}

#[test]
fn an_open_proof_is_reported_with_its_sorry() {
    let project = project();
    let observed = observed(&project);
    let records = records(
        &project,
        &observed,
        &[
            ("add-translation", pass(&project, "add-translation")),
            ("add-lean", open()),
        ],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Open
    );
    assert_eq!(
        evaluator.claim(&claim("ADD")).supports[1].status(),
        SupportStatus::Open
    );
    let sorry = evaluator.open_sorry();
    assert_eq!(sorry.len(), 1);
    assert!(sorry[0].2, "the record is current");
}

#[test]
fn a_fixed_width_check_applies_only_to_its_width() {
    let project = project();
    let observed = observed(&project);
    let records = records(
        &project,
        &observed,
        &[("add-kani", pass(&project, "add-kani"))],
    );
    let on = |bits| {
        let target = Target {
            pointer_width: Some(bits),
        };
        Evaluator::new(&project, &records, &observed, target)
            .claim(&claim("ADD"))
            .status
    };
    assert_eq!(on(PointerWidth::W64), ClaimStatus::Supported);
    assert_eq!(
        on(PointerWidth::W32),
        ClaimStatus::Unsupported,
        "Kani and the extraction both ran for the 64-bit host only"
    );
}

#[test]
fn editing_a_proof_stales_its_record_and_only_its_record() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let mut edited = observed.clone();
    let proof = RelPath::new("lean/Demo/Budget/Proofs.lean").unwrap();
    edited.0.insert(proof.clone(), Some(Sha256::of(b"edited")));
    let evaluator = Evaluator::new(&project, &records, &edited, Target::default());
    let Freshness::Stale(drift) = &evaluator.evidence(&id("add-lean")).freshness else {
        panic!("edited proof is stale");
    };
    assert!(
        matches!(&drift[..], [Drift::Input { artifact: Artifact::Merci(path), .. }] if *path == proof)
    );
    assert_eq!(
        evaluator.evidence(&id("add-kani")).freshness,
        Freshness::Current
    );
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Suspended
    );
    assert_eq!(
        evaluator.claim(&claim("ADD")).status,
        ClaimStatus::Supported,
        "Kani still holds"
    );
}

#[test]
fn a_hand_edited_generated_file_stales_the_translation() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let mut edited = observed.clone();
    edited.0.insert(
        RelPath::new("lean/Demo/Budget/Funs.lean").unwrap(),
        Some(Sha256::of(b"hand")),
    );
    let evaluator = Evaluator::new(&project, &records, &edited, Target::default());
    let Freshness::Stale(drift) = &evaluator.evidence(&id("add-translation")).freshness else {
        panic!("translation output drifted");
    };
    assert!(matches!(&drift[..], [Drift::Output { .. }]));
}

#[test]
fn reliance_follows_proof_edges_not_software_edges() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let audit = ComponentId::new("audit").unwrap();
    assert_eq!(
        evaluator.relied_on(&audit),
        [claim("AUDIT"), claim("ADD"), claim("AUDIT-EXACT")]
    );
    let add = ComponentId::new("add").unwrap();
    assert_eq!(evaluator.relied_on(&add), [claim("ADD")]);
    let via_model = &evaluator.claim(&claim("ADD")).supports[1];
    let assumed: Vec<String> = evaluator
        .assumptions(&claim("ADD"), via_model)
        .iter()
        .map(ToString::to_string)
        .collect();
    assert_eq!(assumed, ["translation"]);
}

fn moved(paths: &[&str]) -> Pin {
    let mut next = pin();
    next.revision = "2222222222222222222222222222222222222222".parse().unwrap();
    for path in paths {
        next.files
            .insert(RelPath::new(path).unwrap(), Sha256::of(b"moved"));
    }
    next
}

#[test]
fn a_moved_source_reruns_its_checks_and_defers_the_proof() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let impact = evaluator.impact(&moved(&["src/budget.rs"]));
    assert_eq!(impact.rerun, [id("add-kani"), id("add-translation")]);
    assert_eq!(impact.pending, [id("add-lean")]);
    assert_eq!(
        impact.claims.len(),
        4,
        "ADD, ADD-MODEL, and AUDIT-SPEC are suspended; AUDIT-EXACT loses its model"
    );
    assert!(impact.claims.contains(&(
        claim("ADD"),
        ClaimStatus::Supported,
        ClaimStatus::Suspended
    )));
    let components: Vec<String> = impact.components.iter().map(ToString::to_string).collect();
    assert_eq!(components, ["add", "audit"]);
}

#[test]
fn a_moved_caller_changes_software_edges_only() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let impact = evaluator.impact(&moved(&["src/lib.rs", "README.md"]));
    assert!(impact.rerun.is_empty() && impact.pending.is_empty() && impact.claims.is_empty());
    assert_eq!(impact.software_only, [RelPath::new("src/lib.rs").unwrap()]);
    assert_eq!(impact.untracked, [RelPath::new("README.md").unwrap()]);
}

fn outcome_strategy() -> impl Strategy<Value = Option<u8>> {
    // None: no record; 0 pass; 1 fail; 2 refused; 3 open.
    prop_oneof![Just(None), (0u8..4).prop_map(Some)]
}

proptest! {
    #[test]
    fn an_implementation_claim_never_stands_on_a_model_alone(
        kani in outcome_strategy(),
        translation in outcome_strategy(),
        lean in outcome_strategy(),
        stale_lean: bool,
        width in prop_oneof![Just(None), Just(Some(PointerWidth::W32)), Just(Some(PointerWidth::W64))],
    ) {
        let project = project();
        let observed = observed(&project);
        let mut outcomes = Vec::new();
        for (evidence, choice) in [("add-kani", kani), ("add-translation", translation), ("add-lean", lean)] {
            if let Some(choice) = choice {
                let outcome = match choice {
                    0 => pass(&project, evidence),
                    1 => Outcome::Fail { diagnostic: "no".into() },
                    2 => refused(),
                    _ => open(),
                };
                outcomes.push((evidence, outcome));
            }
        }
        let records = records(&project, &observed, &outcomes);
        let mut now = observed.clone();
        if stale_lean {
            now.0.insert(RelPath::new("lean/Demo/Budget/Proofs.lean").unwrap(), Some(Sha256::of(b"x")));
        }
        let evaluator = Evaluator::new(&project, &records, &now, Target { pointer_width: width });
        let add = evaluator.claim(&claim("ADD")).status;
        let kani_holds = evaluator.evidence(&id("add-kani")).holds();
        let link_holds = evaluator.evidence(&id("add-translation")).holds();
        let model = evaluator.claim(&claim("ADD-MODEL")).status;
        let spec = evaluator.claim(&claim("AUDIT-SPEC")).status;
        let exact = evaluator.claim(&claim("AUDIT-EXACT")).status;
        // "Model only" means the model theorem holds now.
        let open_link = if spec == ClaimStatus::Supported { ClaimStatus::ModelOnly } else { ClaimStatus::Unsupported };
        prop_assert_eq!(exact, open_link, "an open correspondence never carries a model claim to the code");
        if add == ClaimStatus::Supported {
            prop_assert!(kani_holds || (link_holds && model == ClaimStatus::Supported));
        }
        if kani_holds {
            prop_assert_eq!(add, ClaimStatus::Supported);
        }
        if !link_holds && !kani_holds {
            prop_assert!(add < ClaimStatus::Supported);
        }
    }

    #[test]
    fn impact_is_exact_and_monotone(
        first in proptest::collection::btree_set(0usize..4, 0..4),
        extra in proptest::collection::btree_set(0usize..4, 0..4),
    ) {
        const FILES: [&str; 4] = ["src/budget.rs", "src/lib.rs", "README.md", "Cargo.toml"];
        let project = project();
        let observed = observed(&project);
        let records = all_pass(&project, &observed);
        let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
        let smaller: Vec<&str> = first.iter().map(|&index| FILES[index]).collect();
        let larger: Vec<&str> = first.union(&extra).map(|&index| FILES[index]).collect();
        let small = evaluator.impact(&moved(&smaller));
        let large = evaluator.impact(&moved(&larger));
        let reads_budget = smaller.contains(&"src/budget.rs");
        prop_assert_eq!(small.rerun.len(), if reads_budget { 2 } else { 0 });
        prop_assert_eq!(small.pending.len(), usize::from(reads_budget));
        prop_assert!(small.rerun.iter().all(|e| !small.pending.contains(e)));
        prop_assert!(small.rerun.iter().all(|e| large.rerun.contains(e)));
        prop_assert!(small.pending.iter().all(|e| large.pending.contains(e) || large.rerun.contains(e)));
        prop_assert!(small.claims.iter().all(|(_, before, after)| after < before));
        prop_assert_eq!(small.changed.len(), smaller.len());
        let classified = small.software_only.len() + small.untracked.len() + usize::from(reads_budget);
        prop_assert_eq!(classified, smaller.len());
    }
}

#[test]
fn an_open_correspondence_keeps_a_proved_model_claim_on_the_model() {
    let project = project();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("AUDIT-SPEC")).status,
        ClaimStatus::Supported
    );
    let exact = evaluator.claim(&claim("AUDIT-EXACT"));
    assert_eq!(exact.status, ClaimStatus::ModelOnly);
    assert!(matches!(
        &exact.supports[..],
        [SupportEval::ViaModel {
            evidence: None,
            status: SupportStatus::ModelOnly,
            ..
        }]
    ));
}

#[test]
fn a_passing_translation_record_without_its_outputs_is_stale() {
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    records
        .get_mut(&id("add-translation"))
        .unwrap()
        .outputs
        .clear();
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.evidence(&id("add-translation")).freshness,
        Freshness::Stale(vec![Drift::Definition])
    );
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Supported
    );
    assert_eq!(
        evaluator.claim(&claim("ADD")).supports[1].status(),
        SupportStatus::Pending,
        "the generated path waits on a rerun"
    );
}

#[test]
fn moving_back_to_the_recorded_revision_reruns_nothing() {
    // Records made at the fixture pin; the project has since moved its pin
    // without rerunning anything.
    let recorded = project();
    let observed = observed(&recorded);
    let records = all_pass(&recorded, &observed);
    let moved = Project::new(crate::project::tests::MANIFEST, moved(&["src/budget.rs"])).unwrap();
    let evaluator = Evaluator::new(&moved, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("ADD")).status,
        ClaimStatus::Suspended
    );
    let back = evaluator.impact(&pin());
    assert!(back.rerun.is_empty() && back.pending.is_empty(), "{back:?}");
    assert!(back.claims.is_empty(), "standing only improves");
    assert_eq!(back.changed.len(), 1);
}

#[test]
fn a_recorded_axiom_outside_the_ceiling_fails_the_theorem() {
    let project = project();
    let observed = observed(&project);
    let mut records = all_pass(&project, &observed);
    let Outcome::Pass { theorems, .. } = &mut records.get_mut(&id("add-lean")).unwrap().outcome
    else {
        panic!("a passing Lean record");
    };
    theorems.insert(
        LeanName::new(THEOREM).unwrap(),
        vec!["propext".into(), "Lean.ofReduceBool".into()],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.evidence(&id("add-lean")).freshness,
        Freshness::Current
    );
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Unsupported
    );
    assert_eq!(
        evaluator.claim(&claim("ADD")).supports[1].status(),
        SupportStatus::Fails
    );
}

#[test]
fn assumptions_include_those_inherited_through_premises() {
    let manifest = crate::project::tests::MANIFEST
        .replacen(
            "statement = \"The model of add accepts exactly when the sum fits.\"",
            "statement = \"The model of add accepts exactly when the sum fits.\"\nassumes = [\"kani-sound\"]",
            1,
        )
        .replacen(
            "statement = \"The specification of audit is exact.\"",
            "statement = \"The specification of audit is exact.\"\npremises = [\"ADD-MODEL\"]",
            1,
        );
    let project = Project::new(&manifest, pin()).unwrap();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let spec = &evaluator.claim(&claim("AUDIT-SPEC")).supports[0];
    let assumed = evaluator.assumptions(&claim("AUDIT-SPEC"), spec);
    assert!(
        assumed.contains(&AssumptionId::new("kani-sound").unwrap()),
        "{assumed:?}"
    );
    let exact = &evaluator.claim(&claim("AUDIT-EXACT")).supports[0];
    assert!(
        evaluator
            .assumptions(&claim("AUDIT-EXACT"), exact)
            .contains(&AssumptionId::new("kani-sound").unwrap())
    );
}

#[test]
fn shared_premises_are_visited_once() {
    // Each claim rests on the two before it: about 2^40 paths, 40 claims.
    let mut manifest = crate::project::tests::MANIFEST.to_owned();
    for layer in 0..40 {
        let premises = match layer {
            0 => String::new(),
            1 => "premises = [\"M0\"]\n".to_owned(),
            _ => format!("premises = [\"M{}\", \"M{}\"]\n", layer - 1, layer - 2),
        };
        manifest.push_str(&format!(
            "\n[[claim]]\nid = \"M{layer}\"\nmodel = \"add-model\"\nstatement = \"Layer {layer}.\"\n\
             {premises}supports = [{{ evidence = \"add-lean\", theorem = \"Demo.add_spec\" }}]\n"
        ));
    }
    let project = Project::new(&manifest, pin()).unwrap();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let started = std::time::Instant::now();
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let top = &evaluator.claim(&claim("M39")).supports[0];
    let _ = evaluator.assumptions(&claim("M39"), top);
    assert_eq!(
        evaluator.claim(&claim("M39")).status,
        ClaimStatus::Supported
    );
    assert!(
        started.elapsed() < std::time::Duration::from_secs(5),
        "{:?}",
        started.elapsed()
    );
}

#[test]
fn an_open_link_over_an_unproved_model_is_no_support() {
    let project = project();
    let observed = observed(&project);
    // No Lean record: the model claim is suspended, not proved.
    let records = records(
        &project,
        &observed,
        &[("add-translation", pass(&project, "add-translation"))],
    );
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(
        evaluator.claim(&claim("AUDIT-SPEC")).status,
        ClaimStatus::Suspended
    );
    assert_eq!(
        evaluator.claim(&claim("AUDIT-EXACT")).status,
        ClaimStatus::Unsupported
    );
}

#[test]
fn a_deep_graph_declared_dependents_first_evaluates_without_recursion() {
    // 20,000 model claims, each resting on the next one declared after it.
    const DEPTH: usize = 20_000;
    let mut manifest = crate::project::tests::MANIFEST.to_owned();
    for layer in 0..DEPTH {
        let premises = if layer + 1 < DEPTH {
            format!("premises = [\"D{}\"]\n", layer + 1)
        } else {
            String::new()
        };
        manifest.push_str(&format!(
            "\n[[claim]]\nid = \"D{layer}\"\nmodel = \"add-model\"\nstatement = \"Depth {layer}.\"\n\
             {premises}supports = [{{ evidence = \"add-lean\", theorem = \"Demo.add_spec\" }}]\n"
        ));
    }
    let project = Project::new(&manifest, pin()).unwrap();
    let observed = observed(&project);
    let records = all_pass(&project, &observed);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    assert_eq!(evaluator.claim(&claim("D0")).status, ClaimStatus::Supported);
    let support = &evaluator.claim(&claim("D0")).supports[0];
    assert!(evaluator.assumptions(&claim("D0"), support).is_empty());
}

#[test]
fn a_swept_unfinished_declaration_is_open_and_shown() {
    let project = project();
    let observed = observed(&project);
    let open = Outcome::Open {
        theorems: BTreeMap::from([(LeanName::new(THEOREM).unwrap(), vec!["propext".into()])]),
        sorry: Vec::new(),
        unfinished: vec!["_private.Demo.Budget.Proofs.0.helper".into()],
    };
    let records = records(&project, &observed, &[("add-lean", open)]);
    let evaluator = Evaluator::new(&project, &records, &observed, Target::default());
    let open = evaluator.open_declarations();
    assert_eq!(open.len(), 1);
    assert_eq!(open[0].1, "_private.Demo.Budget.Proofs.0.helper");
    // The named theorem is closed, so the model claim still holds; the
    // unfinished helper is reported, never hidden.
    assert_eq!(
        evaluator.claim(&claim("ADD-MODEL")).status,
        ClaimStatus::Supported
    );
}
