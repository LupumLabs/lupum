//! Write an owned sequence as text, then run it against the actual store.

use vav::surface::Sequence;
use vave::{
    continuation::sequence::{Prepared, Progress, Stop},
    desc::{self, prepared::Limits},
};

const ROOM: Limits = Limits {
    prefix: 16,
    trace: 64,
};

/// Three appends, then a refusing append whose argument reads a dependent record.
///
/// `y` and `z` each observe the parity of the cursor returned to the owner
/// they consume. The record's length depends on its label.
const PROGRAM: &str = "
fn run(
    input: ::vav::owned::Owner,
    seed: ::core::primitive::bool,
    flip: ::core::primitive::bool,
) -> ::vav::owned::Owner {
    let w = input.append(seed);
    let x = w.append(w.cursor_is_odd() && flip);
    let y = x.append(if x.cursor_is_odd() { seed } else { !seed });
    let z = y.refuse_after_append({
        let odd = y.cursor_is_odd();
        match [if is_first() { odd } else { flip }; if odd { 3 } else { 0 }] {
            [] => false,
            [first, .., last] => first && !last,
        }
    });
    z
}";

/// The same sequence, computed without the store.
fn expected(seed: bool, flip: bool) -> [bool; 4] {
    // A fresh resource has cursor one after `w`, two after `x`, three after `y`.
    let w = seed;
    let x = flip;
    let y = !seed;
    // `y` returned an odd cursor, so the record is `[true, flip, flip]`.
    let z = !flip;
    [w, x, y, z]
}

fn run(seed: bool, flip: bool) -> Vec<bool> {
    let sequence = Sequence::parse(PROGRAM.parse().unwrap()).unwrap();
    let names: Vec<String> = (0..4)
        .map(|invocation| sequence.bound(invocation).unwrap().as_str().to_owned())
        .collect();
    let program = sequence.admit(4).unwrap();
    let plan = Prepared::new(program.capture(vec![seed, flip]).unwrap()).unwrap();

    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(4);
    let Progress::Stopped(execution) = plan.start(&mut store, owner, ROOM).unwrap() else {
        panic!("the limits admit four appends");
    };
    // The names report where the sequence stopped.
    assert_eq!(execution.stop(), Stop::Refused);
    assert_eq!(names[execution.stage()], "z");
    let prefix = store
        .view(execution.owner().unwrap())
        .unwrap()
        .prefix
        .clone();
    println!(
        "seed={seed} flip={flip}: `{}` refused after writing {prefix:?}",
        names[execution.stage()]
    );
    prefix
}

fn main() {
    for seed in [false, true] {
        for flip in [false, true] {
            assert_eq!(run(seed, flip), expected(seed, flip));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_runs_as_its_meaning_on_the_store() {
        main();
    }
}
