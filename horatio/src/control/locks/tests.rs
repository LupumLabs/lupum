//! The library identities shared with the guard lane stay equal.

use super::{DESTRUCT, GUARD, MEM_DROP, MUTEX, RESULT};

const GUARD_PROFILE: &str = include_str!("../guards/profile.rs");

fn constant(name: &str, path: &[&str]) -> String {
    let parts: Vec<String> = path.iter().map(|part| format!("{part:?}")).collect();
    format!("const {name}: &[&str] = &[{}];", parts.join(", "))
}

#[test]
fn shared_library_identities_agree_with_the_guard_lane() {
    for (name, path) in [("MUTEX", MUTEX), ("GUARD", GUARD), ("RESULT", RESULT)] {
        let line = constant(name, path);
        assert!(GUARD_PROFILE.contains(&line), "guard lane lost {line}");
    }
    let (drop_path, drop_item) = MEM_DROP;
    for needle in [
        format!("name(&{drop_path:?})").replace(['[', ']'], ""),
        format!("\"{drop_item}\""),
        format!("name(&{DESTRUCT:?})").replace(['[', ']'], ""),
        "is(\"lock\")".to_owned(),
        "is(\"drop_glue\")".to_owned(),
    ] {
        let found = GUARD_PROFILE.replace(['[', ']'], "").contains(&needle);
        assert!(found, "guard lane lost {needle}");
    }
}
