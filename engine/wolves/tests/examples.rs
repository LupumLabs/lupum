//! Runs the example, which asserts what it shows, and holds the readme to the front page.
#![cfg(feature = "alloc")]

use std::error::Error;

#[path = "../examples/delegated_swarm.rs"]
mod delegated_swarm;

#[test]
fn delegated_swarm_holds() -> Result<(), Box<dyn Error>> {
    delegated_swarm::main()
}

/// The example of the front page runs with the docs. The one of the readme is the same, so it holds too.
#[test]
fn the_readme_shows_the_example_of_the_front_page() {
    fn example<'a>(page: &'a str, fence: &str) -> Vec<&'a str> {
        let lines = page.lines().skip_while(|line| *line != fence).skip(1);
        let shown = lines.take_while(|line| *line != "```");
        shown.filter(|line| !line.starts_with("# ")).collect()
    }
    let of_readme = example(include_str!("../README.md"), "```rust");
    assert!(of_readme.len() > 10);
    assert_eq!(of_readme, example(include_str!("../src/front.md"), "```"));
}

#[test]
fn the_docs_show_seven_modules_and_nothing_flat() {
    let lines: Vec<_> = include_str!("../src/lib.rs").lines().collect();
    let shown = lines.windows(2).filter(|two| {
        let is_public = two[1].starts_with("pub ");
        is_public && two[0] != "#[doc(hidden)]"
    });
    let shown: Vec<_> = shown.map(|two| two[1]).collect();
    let seven = [
        "affordance",
        "gang",
        "lineage",
        "policy",
        "relay",
        "scope",
        "security",
    ];
    assert_eq!(shown, seven.map(|name| format!("pub mod {name};")));
}
