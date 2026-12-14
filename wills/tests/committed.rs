//! The committed Merci tree is current. Every project validates against its
//! pin, every record speaks for the files committed beside it, and every pin
//! matches its project's Git objects, so published status never presents a stale
//! result as current. A failure names the `merci` command that repairs it.

use std::path::{Path, PathBuf};
use std::process::Command;

use wills::{
    ClaimId, ClaimStatus, Evaluator, EvidenceId, Freshness, Outcome, SupportEval, SupportStatus,
    Target, Workspace,
};

fn root() -> PathBuf {
    std::env::var_os("MERCI_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../merci"))
}

fn workspace() -> Workspace {
    Workspace::open(root()).expect("the Merci root opens")
}

#[test]
#[ignore = "requires a committed Merci workspace (set MERCI_ROOT)"]
fn every_record_is_current() {
    let workspace = workspace();
    let projects = workspace.projects().unwrap();
    assert!(!projects.is_empty());
    for id in projects {
        let loaded = workspace
            .load(&id)
            .unwrap_or_else(|error| panic!("{id}: {error}"));
        let evaluator = Evaluator::new(
            &loaded.project,
            &loaded.records,
            &loaded.observed,
            Target::default(),
        );
        for evidence in loaded.project.evidence() {
            let state = evaluator.evidence(&evidence.id);
            assert_eq!(
                state.freshness,
                Freshness::Current,
                "{id}/{}: rerun `merci check {id} {}`",
                evidence.id,
                evidence.id
            );
        }
    }
}

#[test]
#[ignore = "requires a committed Merci workspace (set MERCI_ROOT)"]
fn every_pin_matches_its_checkout() {
    let workspace = workspace();
    for id in workspace.projects().unwrap() {
        let pin = workspace.pin(&id).unwrap();
        let checkout = workspace.checkout(&id).unwrap();
        assert!(
            checkout.is_dir(),
            "{id}: clone {} beside the repository",
            pin.origin
        );
        let git = |args: &[&str]| {
            Command::new("git")
                .env("GIT_NO_REPLACE_OBJECTS", "1")
                .arg("-C")
                .arg(&checkout)
                .args(args)
                .output()
                .expect("git runs")
        };
        let head = git(&["rev-parse", "HEAD"]);
        let at_pin = head.status.success()
            && String::from_utf8_lossy(&head.stdout).trim() == pin.revision.as_str();
        for (path, digest) in &pin.files {
            let object = format!("{}:{path}", pin.revision);
            let output = git(&["cat-file", "blob", &object]);
            // A gate's isolated copy of the clone keeps its HEAD commit but
            // not the commit's objects. When HEAD is the pinned revision, the
            // files on disk are the pinned files, so their digests must match;
            // a modified file still differs from the pin.
            let bytes = if output.status.success() {
                output.stdout
            } else {
                assert!(at_pin, "{id}: {object} is missing; fetch {}", pin.revision);
                std::fs::read(
                    path.components()
                        .fold(checkout.clone(), |file, part| file.join(part)),
                )
                .unwrap_or_else(|error| panic!("{id}: {path}: {error}"))
            };
            assert_eq!(
                wills::Sha256::of(&bytes),
                *digest,
                "{id}: {path} differs from the pin"
            );
        }
    }
}

fn claim(text: &str) -> ClaimId {
    ClaimId::new(text).unwrap()
}

/// The first slice's acceptance: one Marcellus claim traced from its pinned
/// source through its assumptions to two independent checker results, and
/// the next claim stopped, visibly, at its correspondence: proved on a model,
/// unlinked to the code.
#[test]
#[ignore = "requires a committed Merci workspace (set MERCI_ROOT)"]
fn marcellus_budget_is_traced_and_audit_stops_at_its_correspondence() {
    let workspace = workspace();
    let loaded = workspace
        .load(&wills::ProjectId::new("marcellus").unwrap())
        .unwrap();
    let evaluator = Evaluator::new(
        &loaded.project,
        &loaded.records,
        &loaded.observed,
        Target::default(),
    );

    let budget = evaluator.claim(&claim("BUDGET-TRANSACTIONAL"));
    assert_eq!(budget.status, ClaimStatus::Supported);
    assert_eq!(budget.supports.len(), 2);
    assert!(
        budget
            .supports
            .iter()
            .all(|support| support.status() == SupportStatus::Holds)
    );
    let SupportEval::ViaModel { claim: model, .. } = &budget.supports[1] else {
        panic!("the second support goes through the generated model");
    };
    let SupportEval::Theorem {
        axioms: Some(axioms),
        ..
    } = &evaluator.claim(model).supports[0]
    else {
        panic!("the model claim is a recorded theorem");
    };
    assert_eq!(axioms, &wills::AXIOM_CEILING);
    let kani = loaded
        .records
        .get(&EvidenceId::new("budget-kani").unwrap())
        .unwrap();
    assert!(matches!(
        kani.outcome,
        Outcome::Pass {
            checks: Some(24),
            ..
        }
    ));

    // The algorithm is proved exact on a hand-written model, but neither the
    // refused translation nor the open link carries that theorem to the code.
    let audit = evaluator.claim(&claim("AUDIT-SOUND"));
    assert_eq!(audit.status, ClaimStatus::ModelOnly);
    assert_eq!(
        evaluator.claim(&claim("AUDIT-ALGORITHM-EXACT")).status,
        ClaimStatus::Supported
    );
    assert!(matches!(
        &audit.supports[..],
        [
            SupportEval::ViaModel {
                status: SupportStatus::Fails,
                evidence: Some(_),
                ..
            },
            SupportEval::ViaModel {
                status: SupportStatus::ModelOnly,
                evidence: None,
                ..
            },
        ]
    ));
    let translation = loaded
        .records
        .get(&EvidenceId::new("audit-translation").unwrap())
        .unwrap();
    assert!(
        matches!(&translation.outcome, Outcome::Refused { diagnostic } if diagnostic.contains("nested loops"))
    );
    assert!(evaluator.open_sorry().is_empty());

    let audit_component = wills::ComponentId::new("audit").unwrap();
    assert_eq!(
        evaluator.relied_on(&audit_component),
        [claim("AUDIT-SOUND"), claim("BUDGET-TRANSACTIONAL")]
    );
}

#[test]
#[ignore = "requires a committed Merci workspace (set MERCI_ROOT)"]
fn a_write_in_progress_does_not_break_loading() {
    // A copy of the Merci root, so the test never writes into the repository.
    let copy = std::env::temp_dir().join(format!("merci-partial-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    let copied = Command::new("cp")
        .arg("-R")
        .arg(root().join("projects"))
        .arg(root().join("lean"))
        .arg(&copy)
        .status()
        .unwrap();
    assert!(copied.success());
    let records = copy.join("projects/marcellus/records");
    std::fs::write(records.join(".budget-kani.json.4242-0.tmp"), b"partial").unwrap();
    let loaded = Workspace::open(&copy)
        .unwrap()
        .load(&wills::ProjectId::new("marcellus").unwrap());
    std::fs::remove_dir_all(&copy).unwrap();
    loaded.unwrap();
}
