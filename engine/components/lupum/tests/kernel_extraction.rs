//! Keep the shipped integer kernel and both generated Lean files in lockstep.

use sha2::{Digest, Sha256};
use std::{fs, path::Path};

const BOUND: [&str; 8] = [
    "engine/components/lupum/src/kernel/mod.rs",
    "engine/components/lupum/src/kernel/work_meter.rs",
    "engine/components/lupum/src/kernel/step_fsm.rs",
    "engine/components/lupum/src/kernel/score_gate.rs",
    "engine/components/lupum/src/kernel/scene_budget.rs",
    "engine/components/lupum/src/kernel/clock_grid.rs",
    "proofs/MinervaExtract/LupumKernel/Types.lean",
    "proofs/MinervaExtract/LupumKernel/Funs.lean",
];

#[test]
fn kernel_extraction_matches_every_source_and_generated_module() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let directory = root.join("engine/components/lupum/src/kernel");
    for entry in fs::read_dir(directory).unwrap() {
        let file = entry.unwrap().path();
        if file.extension().is_some_and(|ext| ext == "rs") {
            assert!(
                BOUND.iter().any(|path| file == root.join(path)),
                "unbound source {file:?}"
            );
        }
    }

    let manifest =
        fs::read_to_string(root.join("proofs/MinervaExtract/LupumKernel/extraction.sha256"))
            .expect("tracked extraction manifest");
    let mut records = manifest.lines();
    for path in BOUND {
        let bytes = fs::read(root.join(path))
            .unwrap_or_else(|err| panic!("{path} failed to load with {err}"));
        let expected = format!("{:x}  {path}", Sha256::digest(bytes));
        assert_eq!(
            records.next(),
            Some(expected.as_str()),
            "refresh the extraction using proofs/MinervaExtract/LupumKernel/mod.adoc"
        );
    }
    assert_eq!(records.next(), None, "unexpected extraction record");
}
