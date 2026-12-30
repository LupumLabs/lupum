//! Verifies that `dogfood`'s packaged licence files match the workspace root.

use std::fs;
use std::path::Path;

#[test]
fn licences_are_regular_copies_of_workspace_licences() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir.parent().expect("workspace root");

    for file in ["LICENSE-MIT", "LICENSE-APACHE"] {
        let local = manifest_dir.join(file);
        let root = workspace_root.join(file);
        assert!(
            fs::symlink_metadata(&local)
                .expect("local licence metadata")
                .file_type()
                .is_file(),
            "dogfood/{file} must be a regular file"
        );
        assert_eq!(
            fs::read(&local).expect("read local licence"),
            fs::read(&root).expect("read root licence"),
            "dogfood/{file} must match the workspace root {file}"
        );
    }
}
