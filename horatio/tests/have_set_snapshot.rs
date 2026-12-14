//! Repository-only guard keeping Horatio's have-set source snapshot synchronized
//! with Minerva's live `metis/dot_set/wire/mod.rs`.

use std::fs;
use std::path::Path;

#[test]
fn have_set_source_snapshot_matches_minerva() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let snapshot = manifest.join("source-snapshots/metis-dot-set-wire.rs");
    let live_source = manifest.join("../minerva/src/metis/dot_set/wire/mod.rs");
    if live_source.is_file() {
        let snapshot_bytes = fs::read(&snapshot).expect("read have-set source snapshot");
        let live_bytes = fs::read(&live_source).expect("read Minerva have-set source");
        assert_eq!(
            snapshot_bytes, live_bytes,
            "Horatio's have-set source snapshot drifted from Minerva; refresh it in the same review"
        );
    }
}
