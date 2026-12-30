//! Binds `wolves::spoor` to the Lean model extracted from it.
//!
//! The proofs in `proofs/MinervaExtract/WolvesSpoor` (in `lupum` / `lupum-pub`) describe the
//! generated model, so a change to either Rust source, to the extraction root, or to a generated
//! file must not land alone. That module's `mod.adoc` has the regeneration procedure.
//!
//! When run inside the `lupum` / `lupum-pub` monorepo, this test verifies all five entries in
//! `proofs/MinervaExtract/WolvesSpoor/extraction.sha256`. When run in the standalone `wolves`
//! repository, it verifies `src/spoor.rs` and `src/capability.rs` against the exact pinned
//! SHA-256 digests from that manifest so standalone edits cannot silently drift the Lean model.

use std::fs;
use std::path::Path;

use sha2::{Digest, Sha256};

/// Every file `extraction.sha256` must cover, relative to the monorepo root.
const BOUND_FILES: [&str; 5] = [
    "engine/wolves/src/spoor.rs",
    "engine/wolves/src/capability.rs",
    "proofs/MinervaExtract/WolvesSpoor/root.rs",
    "proofs/MinervaExtract/WolvesSpoor/Types.lean",
    "proofs/MinervaExtract/WolvesSpoor/Funs.lean",
];

/// Pinned digests for the two Rust sources extracted by `proofs/MinervaExtract/WolvesSpoor`.
const PINNED_RUST_SOURCES: [(&str, &str); 2] = [
    (
        "6341805c234cdf4fdbc19e9ffe05381a2e84b70629d92855d5e04ec4b634461f",
        "src/spoor.rs",
    ),
    (
        "e446edb3acd2178951f419984cc0b8ed754895b126bdce9525c56967f71bc7b3",
        "src/capability.rs",
    ),
];

fn sha256_hex(path: &Path) -> String {
    let bytes =
        fs::read(path).unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
    Sha256::digest(&bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

#[test]
fn spoor_source_matches_its_lean_extraction() {
    let crate_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let monorepo_root = crate_root.join("../..");
    let manifest_path = monorepo_root.join("proofs/MinervaExtract/WolvesSpoor/extraction.sha256");

    if manifest_path.is_file() {
        let manifest = fs::read_to_string(&manifest_path).expect("extraction manifest is tracked");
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
            let actual = sha256_hex(&monorepo_root.join(path));
            assert_eq!(
                actual, digest,
                "{path} changed without regenerating the Lean model; \
                 see proofs/MinervaExtract/WolvesSpoor/mod.adoc"
            );
        }
    } else {
        for (digest, path) in PINNED_RUST_SOURCES {
            let actual = sha256_hex(&crate_root.join(path));
            assert_eq!(
                actual, digest,
                "{path} changed without updating the WolvesSpoor Lean extraction pin; \
                 coordinate with proofs/MinervaExtract/WolvesSpoor/mod.adoc in lupum"
            );
        }
    }
}
