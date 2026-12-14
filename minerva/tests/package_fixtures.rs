//! Repository gate for fixtures copied into the published Minerva archive.

use std::fs;
use std::path::Path;

#[test]
fn packaged_lock_skeleton_matches_the_pinned_horatio_fixture() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let packaged = fs::read(root.join("tests/fixtures/static_locks.skeleton.json"))
        .expect("packaged lock skeleton");
    let pinned = fs::read(root.join("../horatio/tests/fixtures/static_locks.skeleton.json"))
        .expect("pinned Horatio lock skeleton");
    assert_eq!(packaged, pinned, "renew both fixtures together");
}
