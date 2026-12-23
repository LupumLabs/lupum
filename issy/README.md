# Issy

Inference Satisfiability in Seeple yondmist

Issy is the entry point to a family of small, bounded mathematics crates. It
has three parts. `issy::bisimulation`, always present, checks certificates that
two states of finite transition systems behave differently. Three macros bring
checked logic into ordinary Rust: `issy!` turns a small Isabelle-style Boolean
language into Rust functions and expressions, `#[issy::post]` states a
postcondition beside a Rust function, and `#[issy::settle]` attaches an Agda
contract to a Boolean function. Compiling either attribute checks its form and
records an obligation; it does not run a prover. Finally, one module re-exports
each mathematics crate.

```toml
[dependencies]
issy = "0.2.0"
```

No feature is on by default, so this gives `issy::bisimulation` alone:

| Feature | Adds |
| --- | --- |
| `macros` | `issy!`, `#[issy::post]` and `#[issy::settle]`, from `issy-macros` 0.2.0 |
| `affect` | `issy::affect`: finite cube and simplex geometry and the affine execution boundary (`affect` 0.2.0, over `affectus` and `affectio`) |
| `belle` | `issy::belle`: bounded implication logic and Isar header parsing (`belle` 0.2.0); its finite-model interpretation needs Belle's `intuit` feature, enabled on a direct `belle` dependency |
| `intuit` | `issy::intuit`: intuitionistic forcing over finite models (`intuit` 0.2.0) |
| `intuitif` | `issy::intuitif`: bounded selection among proposed observations (`intuitif` 0.2.0) |
| `potentia` | `issy::potentia`: finite quivers and free paths (`potentia` 0.2.0) |
| `vav` | `issy::vav`: bounded Rust fragments for Boolean lowering, dependent captures and owned sequences (`vav` 0.2.0) |
| `full` | All of the above |
| `cli` | The `issy` [command line](#command-line) and no library items; `full` leaves it out |

For the macros, run `cargo add issy --features macros` or write
`issy = { version = "0.2.0", features = ["macros"] }`; `features = ["full"]`
adds the macros and all six modules. The modules carry each crate with its
default features; to enable another, such as Vav's `quiver`, also depend on
that crate with the feature and Cargo will unify them. The crate itself is
`no_std` and forbids unsafe code, and the checker needs no allocation and no
dependencies; of the modules, `vav` needs `std`. The macro expansions name only
`::core`, so a consumer of the macros needs no other dependency.

## Examples

The checker needs no feature. Here the left system can retry (label 0 loops on
its only state) and the right system cannot, and the certificate is one
challenge with no possible reply:

```rust
use issy::bisimulation::{Challenge, Spoiler, SpoilerBudget, SpoilerQuery, Steps, Verdict};

fn main() {
    let mut left = Steps::empty(1).unwrap();
    assert!(left.connect(0, 0));
    let right = Steps::empty(1).unwrap();
    let challenges = [Challenge {
        left: 0, right: 0, label: 0, from_left: true, target: 0,
        replies_start: 0, replies_len: 0, depth: 1,
    }];
    let certificate = Spoiler { challenges: &challenges, replies: &[], root: 0 };
    let budget = SpoilerBudget::for_sizes(1, 1, 1).unwrap();
    let query = SpoilerQuery { left: 0, right: 0 };
    let verdict = certificate.check_with_budget(&[left], &[right], query, budget);
    assert_eq!(verdict, Ok(Verdict::Apart { depth: 1 }));
}
```

With the `macros` feature:

```rust
use issy::issy;

issy! {
    definition choose (condition :: bool) (value :: bool) where
        if condition then value else False
}

fn main() {
    let enabled = true;
    let ready = false;
    let allowed = issy! { term if enabled then ready else False };
    assert_eq!(allowed, choose(enabled, ready));
}
```

The package's examples run from the unpacked crate with
`cargo run --example <name>`, adding `--features full` for all but
`verify_agent_certificate`, which checks a certificate and rejects a forged one.
The others are `boolean`, `rollback`, `intuitionistic`, and `phase_barrier`,
which puts `#[issy::settle]` on a function called inside an `issy::affect`
computation.

## Guarantees and limits

### `issy::bisimulation`

Two states are bisimilar when every move of one can be matched by a move of the
other with the same label, leading again to bisimilar states. The caller
supplies both systems, as one `Steps` relation per label over at most 64 states
(`SPOILER_MAX_STATES`), and a certificate, a `Spoiler`: a list of `Challenge`
records, each naming a pair of states and a move of one of them, and citing an
earlier record for every reply the other state could make. `Spoiler::check`
returns `Verdict::Apart { depth }` only if every record checks; that proves the
root pair not bisimilar in the supplied tables, and `depth` is an upper bound
on the number of rounds of moves needed to expose the difference.
`Verdict::Invalid`, which names the failing record and obligation, and
`Verdict::Malformed` establish nothing about the pair, and no result ever
establishes bisimilarity. Finding a certificate, and making sure the tables
describe the systems you care about, are left to the caller.

`check_with_budget` runs its preflight before checking any record, in this
order: it refuses with `SpoilerRefusal::Resource` if the labels, records or
reply indices exceed the caller's `SpoilerBudget`; returns
`Verdict::Malformed(Shape::Root)` if the root index names no record; refuses
with `SpoilerRefusal::Query` if the root record describes a different pair; and
refuses with `SpoilerRefusal::Resource` if any claimed depth exceeds the
budget.
`SpoilerBudget::for_sizes(labels, n, m)` returns a budget of `n * m` records,
`n * m * max(n, m)` reply indices and depth `n + m - 1`, within which some
certificate of every pair that is not bisimilar fits. It returns `None` for an
empty alphabet, a state count outside `1..=64`, or a reply bound that does not
fit in `usize`, as on 16-bit targets. Checking uses constant
scratch space and no allocation; its work is linear in the labels, records and
citations read, and each record reads at most 65 citations.

### `issy!`

`definition` emits a private function with up to eight explicit `bool`
parameters. Its body uses `True`, `False`, parameter names, parentheses and
total `if ... then ... else ...` expressions. `term` uses Boolean variables from
the surrounding Rust scope: each occurrence takes one of the eight input
positions, even when a name repeats, and Rust resolves the names and checks
their types. The expansion copies their values from left to right, including
those in branches that are not taken. Names are limited to 64 UTF-8 bytes
including any `r#`, and nesting to 32 levels including the outermost
expression. `assert definition` also emits a `const fn` and checks every
Boolean input, at most 256 cases, during constant evaluation; a false case
fails compilation even if the function is never called. With `core`'s own
`panic!` the error gives the definition's name and the assignment; if a
stand-in `panic!` returns, the path-free index check still fails the case,
without the assignment. Vav checks admission during expansion, and the
emitted code uses plain `bool`.

### `#[issy::post]`

```rust
#[issy::post(|returned| returned == old(cell) && cell == requested)]
fn replace(cell: &mut bool, requested: bool) -> bool {
    let before = *cell;
    *cell = requested;
    before
}

fn main() {
    let mut cell = false;
    assert_eq!((replace(&mut cell, true), cell), (false, true));
}
```

The closure's parameter is the return value, `cell` is the final value of a
mutable input, and `old(cell)` is its value on entry. Predicates use Boolean
literals, names, `old(name)`, `!`, `&&`, `||`, `==`, `!=`, parentheses, total
`if` expressions and matches on a `Result<bool, bool>` return. A Rust string
literal can carry a named Isar `lemma` or `theorem` instead, of at most 16 KiB
of decoded source, which observes `entry_<parameter>`, `returned` and
`final_<parameter>`.

Compilation checks only the annotation's form: the signature, the predicate or
Isar header, and the names it observes. The function compiles and runs exactly
as written, and nothing in an ordinary build checks that the property holds.
That check is done by a verifier that lives in the Issy repository with its
pinned Charon, Aeneas, Lean and Isabelle toolchain. The annotated function must
be safe, synchronous, non-generic, without a `where` clause and with the
default ABI, with one to eight distinctly named parameters and no receiver,
and carry at most one postcondition. The macro admits these forms:

| Predicate form | Value inputs | Mutable inputs | Return |
| --- | --- | --- | --- |
| Closure or Isar | `bool` | Zero or one `&mut bool` | `bool` or `Result<bool, bool>` |
| Isar | `bool`, `u32` | One or two `&mut u32` | `Result<u32, u32>` |
| Isar header | `bool`, `u32`, `Option<u32>`, single-identifier named types | None | Single-identifier named type |

The repository's scalar verifier checks closure predicates and the scalar Isar
forms of the first two rows. The named-outcome form of the last row is checked
only by a dedicated checker for one repository fixture, the lifecycle
`protocol::dispatch` function.

The predicate is compiled only in verification builds, under
`cfg(issy_verify)`. To keep `unexpected_cfgs` checking on, declare it in the
consuming package:

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(issy_verify)"] }
```

### `#[issy::settle]`

`#[issy::settle]` attaches an Agda contract to a pure Boolean function. In
this version compilation settles admission only: the function lies in the
closed Boolean fragment below and is emitted with only a type check added.
Admission is syntactic; the type check fails to compile unless each spelled
type is the primitive `bool`, so a crate renamed to `core` cannot supply
another `bool`. The named proof is
settled by an explicit Agda run on the obligation that `issy settle emit`
writes; a successful build does not mean the contract holds.
Settling the proof at compile time from a checker-issued receipt is not
implemented.

```rust
#[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
pub const fn meet(
    x: ::core::primitive::bool,
    y: ::core::primitive::bool,
) -> ::core::primitive::bool {
    x && y
}

fn main() {
    const BOTH: bool = meet(true, true);
    assert!(BOTH && !meet(true, false));
}
```

`module` names a dotted Agda module, which the obligation imports as
`Spec`. `predicate` names a predicate on the curried function, and `proof`
names a definition that must inhabit it at the generated implementation.
Each argument is required exactly once as a plain string literal of at
most 128 ASCII bytes, and other keys are refused.

The function is safe, synchronous, and monomorphic, optionally `const`,
with at most eight by-value parameters. Its parameters and return type are
spelled `::core::primitive::bool`. Its body uses Boolean literals,
parameters, `!`, `&&`, `||`, parentheses, and `if` with `else`.
Documentation attributes are allowed. Other attributes that reach the
macro, calls, statements, and macros are refused at the offending tokens,
and a refused function is not emitted. An attribute Rust has already
evaluated, such as a true `#[cfg(...)]` written above `#[issy::settle]`,
never reaches the macro; `issy settle emit`, which reads the source file,
refuses it. The function's rustdoc gains the generated Agda module, and
the expansion adds no runtime code or dependency.

The [command line](#command-line) writes and checks the obligation.
`#[issy::settle]` replaces `#[cubical::contract]` from the `cubical` 0.0.1
pilot.

## Command line

The `cli` feature builds the `issy` binary. It writes and checks the
obligations of `#[issy::settle]` and prepares inputs for Agda and Rzk runs; it
runs neither checker.

```sh
cargo install issy --features cli
```

| Command | Effect |
| --- | --- |
| `issy settle emit F` | Writes the Agda obligation for the one annotated function in `F` |
| `issy settle check-encoding F A` | Checks the saved obligation `A` against the exact bytes of `F` |
| `issy settle bundle F A --module N P ...` | Writes the frozen inputs of an Agda run, with the Vav and Cubical support modules, as one JSON object; each `--module` adds module `N` from file `P` |
| `issy rzk emit F` | Writes a source-bound Rzk module for the unannotated Boolean function in `F` |
| `issy rzk check-encoding F R` | Checks the saved Rzk module `R` against the exact bytes of `F` |
| `issy agda prepare-builtins E D` | Prepares Agda's builtin interfaces with the native Agda 2.8.0.2 executable `E` and the data root `D`, on Linux and macOS |

`issy help`, `-h` and `--help` print the usage, and `--version` the version,
to standard output. The exit status is 0 on success, 2 when the arguments
match no command, and 1 for any refusal or failure. Output can be partial
after a failure, so check the status before using it. A passing check does not
mean the proof holds. The file commands need Unix and refuse elsewhere. The
[corpus notes](https://github.com/almanaculum/wills/blob/issy-v0.2.0/issy/tests/agda/README.md)
give each command's bounds and formats.

## Related crates

The macros are implemented in `issy-macros` on top of `belle::frontend`;
depend on `issy` with the `macros` feature, which re-exports them at the same
paths. The six modules are
the crates listed above, each with its own README. `issy::bisimulation` is the
checker that `merci` 0.1.0 published as `merci::bisimulation` and `minerva`
0.3.1 exported from `minerva::metis`, with the same types. `minerva`, the crate
for causal concurrency, is not part of `issy`.

## Evidence

The bisimulation checker is translated to Lean with Charon and Aeneas, and
`Issy.Bisimulation.Native` states and proves that it is total and that
acceptance makes the root pair apart, hence not bisimilar, assuming the
translation is faithful. Rust tests
cover every fault, a property test checks that arbitrary inputs never panic and
never yield `Apart` for systems without transitions, and a repository test
compares the checker with an independent rank oracle on finite systems.

For `#[issy::post]`, the repository's verifier builds the submitted function in
a fresh package, extracts it with Charon and Aeneas, proves its execution
equation in Lean and asks Isabelle to check an Isar statement in that context.
It covers a scalar fragment of `bool` and `u32` values, branches, comparisons,
admitted helper calls and at most two mutable cells, and refuses loops, heap
access and arithmetic on words. Its claims concern the function as extracted
with the recorded tools and configuration; translation adequacy is trusted, and
applying a proof to a registry build requires matching sources, dependencies
and tools. The block that `#[issy::post]` emits for Charon under
`cfg(issy_verify)` writes no `::core` path: it copies its types from the
signature, names `Ok` and `Err` through the signature's `Result` path and
returns the bare `bool`. A module item named `bool` or `Result` reaches that
block as it reaches the signature, so the two agree; if that item is not the
builtin `bool` or `core::result::Result`, the verification build fails or the
verifier refuses the capture. The macro reads the profile it admits from tokens
and the verifier reads its own from resolved types; an alias such as
`type u32 = bool` can make them differ, and the proof concerns the verifier's.
For `assert definition`, Rust's constant
evaluation is the check. The repository's lane for emitted definitions records
the hashes of its inputs and generated Lean in
`proofs/Issy/emitted/emission.json`, which lags its sources; it is renewed only
by a pinned Aeneas run, and that run has not been made on the current tree. The
[assurance
notes](https://github.com/almanaculum/wills/blob/issy-v0.2.0/issy/ASSURANCE.md)
in the repository describe how to run the verifier and check a settled
contract from a checkout, and list their assumptions.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
