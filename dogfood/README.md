# dogfood

Deterministic fault injection for Rust: write a test body once, then sweep, seed, replay,
shrink and fuzz the faults it meets. `#![no_std]`, no runtime dependencies, no unsafe code.

> **Standalone Use & Dependencies (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`):**
> Use `dogfood` standalone via `cargo add --dev dogfood@0.1.0` for deterministic fault sweeping, seeded exploration, shrinking, and ticket replay.
> Zero runtime crate dependencies; works in any Rust project with no sibling crates or host runtime required.

## The law

Every fault is a choice, and way 0 is the world behaving. A test body asks its `Service`
wherever the world may fail (`fault`) or the workload may vary (`pick`), and acts out the
answer. Four drivers answer:

- `sweep`: every set of faults up to a depth, the smallest first, until one breaks. Every
  pick is way 0.
- `explore`: seeded luck, over the faults and the workload; a break is shrunk.
- `replay`: the one path of a ticket.
- `fuzz`: the bytes of a fuzzer; a break is shrunk.

## From a sweep to a mended bug

```rust
use dogfood::service::{Failure, Service, replay, sweep};

/// Adds one to a remote counter, and asks again when no reply comes.
fn add_one(world: &mut Service, looks_first: bool) -> Result<(), &'static str> {
    let mut count = 0;
    for _ in 0..3 {
        if looks_first && count == 1 { break; }
        match world.fault(2) {
            None => { count += 1; break; }
            Some(0) => {}          // refused
            Some(_) => count += 1, // done, but the reply is lost
        }
    }
    if count > 1 { Err("counted twice") } else { Ok(()) }
}

let Err(Failure::Broke { ticket, error }) = sweep(2, 1_000, |s| add_one(s, false)) else {
    panic!("the sweep finds the bug");
};
assert_eq!(error, "counted twice");
// At step 0, way 2 of 3. The digits seal the steps up to there.
assert_eq!(ticket.to_string(), "dogfood1:0.2/3#63cbe1e4");

// Red while the bug is there, green once it is mended.
assert!(replay(&ticket, |s| add_one(s, false)).is_err());
assert!(replay(&ticket, |s| add_one(s, true)).is_ok());
```

A ticket reproduces a break in the body it was cut from. Once the steps up to its last mark
have changed, a replay that meets no break says `Drift`; the docs of `Ticket` name one edit
that it cannot see. The lasting regression test is the sweep.

## `inspect`: can your checks fail?

A check that never fails proves nothing, so a `Suite` plants bugs and sees each check fail.

```rust
use dogfood::Verdict;
use dogfood::inspect::{Fault, Probe, Suite};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bug { OffByOne }

fn last(list: &[u8], probe: &Probe<Bug>) -> Option<u8> {
    let back = if probe.is(Bug::OffByOne) { 2 } else { 1 };
    list.get(list.len().checked_sub(back)?).copied()
}

let report = Suite::new()
    .check("the last one", |probe| Verdict::held_if(last(&[1, 2], probe) == Some(2)))
    .run(&[Fault::new(Bug::OffByOne, "the last one")]);
assert_eq!(report.verdict(), Verdict::Held, "{report}");
```

Every check runs on clean code first. One that holds there runs on each bug alone, and in
the end all run on clean code once more. A bug is caught when the check it names breaks and
has asked the probe about it in that very run.

`Escaped` (the check met its bug and held) and `Idle` (a check held on every bug, or caught
none and no bug names it) make the report `Broke`. What cannot be told, such as a check that
does not hold on clean code, is `Undecided`, and never a pass.

## `tasting`: may the new one replace the old one?

Run both on the same choices and record how each pair compares. The evidence is counts, the
first worse pair, and your name for what was compared. Under another name it decides nothing,
so put a version or a hash in it.

```rust
use dogfood::tasting::{Claim, Tasting};
use dogfood::{Seed, Verdict, service::explore};
use std::num::{NonZeroU32, NonZeroU64};

/// Where `x` is, and how many looks that took.
fn scan(list: &[u32], x: u32) -> (Option<usize>, usize) {
    let found = list.iter().position(|y| *y == x);
    (found, found.map_or(list.len(), |at| at + 1))
}
fn halve(list: &[u32], x: u32) -> (Option<usize>, usize) {
    let mut looks = 0;
    let found = list.binary_search_by(|y| { looks += 1; y.cmp(&x) });
    (found.ok(), looks)
}

let pair = ("scan 1", "halve 1");
let (mut answers, mut looks) = (Tasting::new(pair), Tasting::new(pair));
let _ = explore(Seed::new(1), 1_000, |s| {
    let list: Vec<u32> = (0..s.pick(50)).map(|i| 2 * i).collect();
    let x = s.pick(100);
    let (old, new) = (scan(&list, x), halve(&list, x));
    looks.record(Some(old.1.cmp(&new.1))); // fewer is better
    answers.agree(&old.0, &new.0)
}).unwrap();
let same = Claim::Same { pairs: NonZeroU64::new(1_000).unwrap(), skips: 0 };
let better = Claim::Better { bits: NonZeroU32::new(20).unwrap() };
assert_eq!(answers.finish().evaluate(&pair, same), Verdict::Held);
assert_eq!(looks.finish().evaluate(&pair, better), Verdict::Held);
```

If at each differing pair the new one is no likelier to win than to lose, whatever came
before, the chance that it ever reaches `b` bits is at most 2^-b, however often you look. A
pair that could not be compared counts as lost. 19 wins and no loss make 10 bits, and while
fewer than about 56 in 100 are won there are none. The docs of `tasting` tell how they are
counted, and why.

## What it does not do

- It does not mutate your source: you plant the bugs.
- It has no async runtime and no scheduler, and does not explore how threads interleave.
- It has one statistical bound, the one above, which says nothing about cases unlike those
  tasted, nor about picking the best of many candidates.

## What a body owes

| A body | or else |
|---|---|
| is a function of its answers: no clock, no other randomness, no memory of former runs | `Flaky`, `Drift`, or a pass that means little |
| bounds its own loops, since way 0 may be the answer for ever | it hangs, or `Overrun` |
| hands back its service; `Service::lend` puts it into a `'static` hook and brings it home | `Astray` |
| returns `Err` when a promise is broken | a panic takes the ticket with it |

A body that asserts needs three lines around it:

```rust
use dogfood::service::{Failure, Service, sweep};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn caught(body: impl Fn(&mut Service)) -> impl Fn(&mut Service) -> Result<(), &'static str> {
    move |s| catch_unwind(AssertUnwindSafe(|| body(s))).map_err(|_| "panicked")
}

let result = sweep(1, 10, caught(|s| assert_eq!(s.fault(1), None)));
assert!(matches!(result, Err(Failure::Broke { .. })));
```

## Features and versions

- `alloc`, on by default, needs atomic pointers. Without it `tasting`, `Seed` and
  `Verdict` remain.
- Rust 1.98 or later, edition 2024.
- Ticket text and the stream of `Seed` are stable from 0.1.0 on. The runs that `explore`
  makes of a seed are not: keep the ticket.

Dual-licensed under `MIT OR Apache-2.0`.
