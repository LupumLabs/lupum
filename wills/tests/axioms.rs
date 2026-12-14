//! The axiom provider against Lean 4.31's known imported-cycle under-count,
//! beside Aeneas, whose libraries reserve common words such as `name`.
//! It needs a Lean host workspace, so it runs only on request:
//! `cargo test -p wills --test axioms -- --ignored`.

use std::path::{Path, PathBuf};
use std::process::Command;

use wills::{AXIOM_PROVIDER, LeanName, lean_axioms};

fn lake_env(host: &Path, name: &str) -> String {
    let output = Command::new("lake")
        .args(["env", "printenv", name])
        .current_dir(host)
        .output()
        .expect("lake runs");
    assert!(output.status.success(), "lake env in {}", host.display());
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
#[ignore = "needs the Lean host workspace; run with --ignored"]
fn the_provider_counts_what_an_imported_cycle_hides() {
    let host = std::env::var_os("MERCI_LEAN_HOST").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../proofs"),
        PathBuf::from,
    );
    let lean = PathBuf::from(lake_env(&host, "LEAN_SYSROOT")).join("bin/lean");
    let search = lake_env(&host, "LEAN_PATH");
    let root = std::env::temp_dir().join(format!("merci-axioms-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("Fixture")).unwrap();
    std::fs::create_dir_all(root.join("olean/Fixture")).unwrap();
    std::fs::write(
        root.join("Fixture/Cycle.lean"),
        "axiom capability : Prop\n\
         inductive Carrier where\n  | plain : Carrier\n  | carries : capability → Carrier\n",
    )
    .unwrap();
    let built = Command::new(&lean)
        .arg(format!("--root={}", root.display()))
        .arg("-o")
        .arg(root.join("olean/Fixture/Cycle.olean"))
        .arg("Fixture/Cycle.lean")
        .current_dir(&root)
        .status()
        .unwrap();
    assert!(built.success());
    let probe = format!(
        "import Fixture.Cycle\nimport Aeneas\nimport Lean\n{AXIOM_PROVIDER}\n\
         #print axioms Carrier.plain\n#eval MerciProbe.report ``Carrier.plain\n"
    );
    std::fs::write(root.join("Probe.lean"), probe).unwrap();
    let output = Command::new(&lean)
        .arg("Probe.lean")
        .env(
            "LEAN_PATH",
            format!("{}:{search}", root.join("olean").display()),
        )
        .current_dir(&root)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "{text}");
    // Lean's own provider reports no axioms for the imported constructor.
    assert!(
        text.contains("'Carrier.plain' does not depend on any axioms"),
        "{text}"
    );
    // Merci's provider reads the bodies and finds the axiom.
    let reported = lean_axioms(&text);
    assert_eq!(
        reported[&LeanName::new("Carrier.plain").unwrap()],
        ["capability"],
        "{text}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
#[ignore = "needs the Lean host workspace; run with --ignored"]
fn the_probe_finds_a_sorry_lean_did_not_warn_about() {
    let host = std::env::var_os("MERCI_LEAN_HOST").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../proofs"),
        PathBuf::from,
    );
    let lean = PathBuf::from(lake_env(&host, "LEAN_SYSROOT")).join("bin/lean");
    let search = lake_env(&host, "LEAN_PATH");
    let root = std::env::temp_dir().join(format!("merci-sweep-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("Fixture")).unwrap();
    std::fs::create_dir_all(root.join("olean/Fixture")).unwrap();
    std::fs::write(
        root.join("Fixture/Hidden.lean"),
        "set_option warn.sorry false\n\
         theorem Fixture.listed : 1 = 1 := rfl\n\
         theorem Fixture.unlisted : 2 + 2 = 5 := by sorry\n",
    )
    .unwrap();
    let built = Command::new(&lean)
        .arg(format!("--root={}", root.display()))
        .arg("-o")
        .arg(root.join("olean/Fixture/Hidden.olean"))
        .arg("Fixture/Hidden.lean")
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(built.status.success());
    assert!(
        !String::from_utf8_lossy(&built.stdout).contains("sorry"),
        "Lean stays silent"
    );
    let modules = [wills::LeanModule::new("Fixture.Hidden").unwrap()];
    let theorems = [LeanName::new("Fixture.listed").unwrap()];
    let (probe, _) = wills::lean_axiom_probe(&modules, &theorems);
    std::fs::write(root.join("Probe.lean"), probe).unwrap();
    let output = Command::new(&lean)
        .arg("Probe.lean")
        .env(
            "LEAN_PATH",
            format!("{}:{search}", root.join("olean").display()),
        )
        .current_dir(&root)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "{text}");
    assert!(lean_axioms(&text)[&theorems[0]].is_empty(), "{text}");
    assert_eq!(
        wills::lean_unfinished(&text),
        ["Fixture.unlisted"],
        "{text}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}
