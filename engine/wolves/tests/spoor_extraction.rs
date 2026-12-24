//! Binds `wolves::spoor` to the Lean model extracted from it.
//!
//! The proofs in `proofs/MinervaExtract/WolvesSpoor` describe the generated model, so a change to
//! either Rust source, to the extraction root or to a generated file must not land alone. That
//! module's `mod.adoc` has the regeneration procedure.

use std::fs;
use std::path::Path;

use sha2::{Digest, Sha256};

/// Every file `extraction.sha256` must cover, relative to the repository root.
const BOUND_FILES: [&str; 5] = [
    "engine/wolves/src/spoor.rs",
    "engine/wolves/src/capability.rs",
    "proofs/MinervaExtract/WolvesSpoor/root.rs",
    "proofs/MinervaExtract/WolvesSpoor/Types.lean",
    "proofs/MinervaExtract/WolvesSpoor/Funs.lean",
];

#[test]
fn spoor_source_matches_its_lean_extraction() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest =
        fs::read_to_string(root.join("proofs/MinervaExtract/WolvesSpoor/extraction.sha256"))
            .expect("extraction manifest is tracked");
    let recorded: Vec<(&str, &str)> = manifest
        .lines()
        .map(|line| line.split_once("  ").expect("`shasum -a 256` line"))
        .collect();

    let covered: Vec<&str> = recorded.iter().map(|&(_, path)| path).collect();
    assert_eq!(
        covered, BOUND_FILES,
        "manifest must bind exactly these files"
    );

    for (digest, path) in recorded {
        let bytes = fs::read(root.join(path)).expect("bound file is tracked");
        let actual: String = Sha256::digest(&bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(
            actual, digest,
            "{path} changed without regenerating the Lean model; \
             see proofs/MinervaExtract/WolvesSpoor/mod.adoc"
        );
    }
}
