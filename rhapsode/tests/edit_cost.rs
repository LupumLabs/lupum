//! What it costs to insert where many insertions stand, and to delete from a long text.
//! Run it alone, with `cargo test --release --test edit_cost -- --ignored --nocapture`.
//! To compare, copy it into an older commit under the names there:
//! at `1705f60`, `receive_change` for `receive`,
//! `Rhapsode` for `Text` and `Limits::default()` for `TextLimits::MAX`, all at the crate root.

use std::time::Instant;

use rhapsode::text::{DocumentId, TextLimits};
use rhapsode::{Text, Writer};

/// Two replicas that hold this text, which neither of them wrote.
fn pair(text: &str) -> [Text; 2] {
    let replica = |station| {
        let writer = Writer::assume_exclusive(station);
        Text::new(DocumentId(0), writer, TextLimits::MAX)
    };
    let mut author = replica(3);
    let typed = author.insert(0, text).unwrap();
    [1, 2].map(|station| {
        let mut reader = replica(station);
        reader.receive(&typed).unwrap();
        reader
    })
}

/// Times these edits on fresh replicas, then counts the memory they take once more.
fn measure<T>(name: &str, edits: usize, prepare: impl Fn() -> T, edit: impl Fn(&mut T)) {
    let mut taken = Vec::from_iter((0..5).map(|_| {
        let mut held = prepare();
        let start = Instant::now();
        edit(&mut held);
        start.elapsed().as_secs_f64() * 1e3
    }));
    taken.sort_by(f64::total_cmp);
    let mut held = prepare();
    let used = allocation_counter::measure(|| edit(&mut held));
    let (min, median) = (taken[0], taken[taken.len() / 2]);
    let (retained, allocated) = (used.bytes_current, used.bytes_total);
    println!("| {name} | {edits} | {min:.2} | {median:.2} | {retained} | {allocated} |");
}

#[test]
#[ignore = "a benchmark"]
fn editing_a_text() {
    println!("| edits | count | min ms | median ms | bytes retained | allocated |");
    println!("|---|---|---|---|---|---|");
    const ROUNDS: usize = 5_000;
    let crowded = || pair("[|]");
    measure("two peers at one caret", 2 * ROUNDS, crowded, |held| {
        for round in 0..2 * ROUNDS {
            let edit = held[round % 2].insert(1, "x").unwrap();
            held[1 - round % 2].receive(&edit).unwrap();
        }
    });
    measure("one writer at two carets", 2 * ROUNDS, crowded, |held| {
        for round in 0..ROUNDS {
            held[0].insert(1, "x").unwrap();
            held[0].insert(round + 3, "x").unwrap();
        }
    });

    let long = || pair(&"x".repeat(200_000));
    for count in [1, 1_000] {
        // Scattered, and the first has almost the whole text behind it.
        let places = move || (1..=count).map(|at| at * 7_919 % 199_000);
        measure("own deletes", count, long, |held| {
            for at in places() {
                held[0].delete(at..at + 1).unwrap();
            }
        });
        let sent = || {
            let [mut author, reader] = long();
            let edits = places().map(|at| author.delete(at..at + 1).unwrap());
            (Vec::from_iter(edits), reader)
        };
        measure("a peer's deletes", count, sent, |(edits, reader)| {
            for edit in edits {
                reader.receive(edit).unwrap();
            }
        });
    }
}
