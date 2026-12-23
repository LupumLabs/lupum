# Issy: notes and evidence

This is repository documentation for the `issy` crate. It holds the material
that the crate README carried before the 0.2.0 release: the bisimulation
checker's example and proof pointer, the detailed rules of each macro, the
commands that run the postcondition verifier and the `issy` command line from a
checkout, and the assumptions behind their results. The verifier
guide is [`proofs/Issy/README.md`](../proofs/Issy/README.md).

Issy lets you write bounded Boolean expressions and state postconditions beside
ordinary Rust functions. The `issy!` macro checks an Isabelle-like Boolean
fragment through Vav and emits Rust. The `#[issy::post]` attribute declares an
obligation for the workspace verifier to check against compiler-extracted
execution.

From crates.io, `#[issy::post]` is an annotation. Compilation checks its form:
the signature profile, the predicate or Isar header, and the names it observes.
The function compiles and runs exactly as written, and nothing checks that the
property holds. That check is done by the verifier, which lives in the
[repository](https://github.com/almanaculum/wills) with its pinned Charon,
Aeneas, Lean and Isabelle toolchain and runs only from its checkout.

## Bisimulation certificates

`issy::bisimulation` verifies a supplied challenge and reply certificate
against two labelled tables of up to 64 states each with a shared label order.
`Spoiler::check_with_budget` binds the requested pair and limits labels,
records, reply storage, and depth. `Apart` proves that the queried states
differ in branching behavior. Other verdicts leave equivalence undecided.

```sh
cargo run -p issy --no-default-features --example verify_agent_certificate
```

The `no_std` checker needs no allocation or library dependencies with
`default-features = false`. Lean proves the extracted checker sound; see
“Bisimulation certificates” in [`proofs/Issy/README.md`](../proofs/Issy/README.md).
The Rust guarantee assumes adequacy of the pinned translation.

From a repository checkout, run
`cargo test -p issy --no-default-features --test bisimulation_audit` to check
the native verifier against an independent finite-system rank oracle. The same checker
was published as `merci::bisimulation` in `merci` 0.1.0 and exported from
`minerva::metis` in `minerva` 0.3.1.

## Getting started

In a checkout, the macros can be used as a path dependency on the checkout's
crate, where `<checkout>` is the checkout's root:

```sh
cargo add --path <checkout>/issy --features macros
```

`issy!`, `#[issy::post]` and `#[issy::settle]` require the `macros` feature,
which is off by default; add `features = ["macros"]`, or `features = ["full"]`
for the macros and every module.

The macros run during compilation and their expansions work in `no_std`
consumers. Run the pinned verifier from a workspace checkout. The scalar
runner builds the submitted source in a fresh Cargo package using the
checkout's Issy crate as a path dependency and the dependency versions in
its workspace lockfile. The proof concerns the extracted function from that
build. Applying it to a registry build requires establishing that the
relevant sources, dependencies, tools, and build configuration match. For
setup, start with `proofs/Issy/README.md` in the checkout.

Each Rust example below is a complete `src/main.rs` for a package that
depends on Issy.

## Generate Boolean Rust expressions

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

`definition` emits a private function with up to eight explicit `bool`
parameters. Its body can use `True`, `False`, parameter names, parentheses,
and total `if ... then ... else ...` expressions.

`term` uses Boolean identifiers from the invocation's Rust scope. Each
occurrence occupies one of the eight parameter positions, including repeated
names. Rust resolves the admitted bindings and checks their types. The
expansion copies their values from left to right, including references in
unselected branches. Vav checks admission during expansion and the emitted
code uses primitive Booleans.

The Boolean forms accept raw and Unicode names up to 64 UTF-8 bytes in
the identifier token, including any `r#` prefix. The reserved spellings
`definition`, `where`, `if`, `then`, `else`, `True`, `False`, and `bool`
are checked after stripping `r#`. The expression nesting limit is 32 levels,
including the outermost expression. Vav's token and program limits also apply.

### Check a definition for every input

```rust
use issy::issy;

issy! {
    assert definition reflexive (value :: bool) where
        if value then value else True
}

fn main() {
    const CHECKED: bool = reflexive(false);
    assert!(CHECKED);
}
```

`assert definition` emits a const-callable function and checks each Boolean
assignment during Rust constant evaluation, up to 256 cases. A false case
fails compilation, even when the function is unused. With `core`'s own
`panic!`, the error gives the definition name and assignment; if a stand-in
`panic!` returns, the path-free index check still fails the case, without the
assignment. The check covers that definition. Use `post` to express a
property of a Rust function.

Run the [Boolean example](examples/boolean.rs) from the crate's directory
with `cargo run --features macros --example boolean`.

## Postconditions beside Rust

A closure predicate can describe the complete return and final state of a
Boolean update:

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

The closure binder denotes the complete return. `cell` denotes its final
value, `old(cell)` denotes its entry value, and ordinary value parameters
denote their entry values. Predicates support Boolean literals, names,
`old(name)`, `!`, `&&`, `||`, `==`, `!=`, parentheses, total `if`
expressions, and matches on a `Result<bool, bool>` return binder. Each match
has one unguarded `Ok(value)` arm and one unguarded `Err(error)` arm. Several
matches can appear in separate subexpressions outside other match arms. Each
arm's payload name is local to that arm and distinct from the parameters and
return binder.

Ordinary compilation checks annotation syntax. The generated predicate is only
present during verification builds, so native execution uses the Rust body.
Declare the generated configuration in your consuming Cargo package to keep
`unexpected_cfgs` checking enabled:

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(issy_verify)"] }
```

### Annotate with Isar

A Rust string literal can carry a named Isar `lemma` or `theorem`. The
statement sees `entry_<parameter>` for each input, `returned` for the
complete return, and `final_<parameter>` for each mutable input, in
parameter order. Isar spells Rust's standard `Ok` and `Err` as `Inl`
and `Inr`.

```rust
#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let previous = *target;
    if allowed {
        *target = requested;
        Ok(previous)
    } else {
        Err(previous)
    }
}

fn main() {
    let mut target = 7;
    assert_eq!((try_replace(&mut target, 11, false), target), (Err(7), 7));
    assert_eq!((try_replace(&mut target, 11, true), target), (Ok(7), 11));
}
```

An Isar annotation requires ASCII parameter names and allows up to 16 KiB
of decoded source. Compilation checks the statement header and observation
names. For a scalar signature, an annotation can include an Isar proof body.
The verifier supplies `execution` to structured scalar proofs and admits a
restricted set of commands and methods, including `auto` and `simp`. See the
Isar sections of `proofs/Issy/README.md` in the workspace for the supported
profile. A header-only scalar obligation uses automatic checking. Named-outcome
annotations require a statement header by itself.

### Admitted signatures

Use a safe, synchronous function with a body, a nongeneric signature, and
Rust's default ABI. Omit `extern` and `where`. The one to eight parameters
use distinct names or `mut name` bindings, with elided lifetimes on mutable
references. Receivers and parameter attributes are refused. The verifier
additionally checks the compiler-resolved signature and the admitted
execution of the body. The scalar verifier requires exactly one linked
postcondition for the selected top-level function. During expansion, the
macro rejects another attribute on the item when it is spelled `post`,
`issy::post`, or `::issy::post`.

Parameter names and closure binders have a 64-byte UTF-8 limit, including
`r#`. Closure predicate references can use up to 66 bytes to accommodate a
raw prefix on a longest admitted name.

| Predicate form | Value inputs | Mutable inputs | Return |
| --- | --- | --- | --- |
| Closure or Isar | `bool` | Zero or one `&mut bool` | `bool` or `Result<bool, bool>` |
| Isar | `bool`, `u32` | One or two `&mut u32` | `Result<u32, u32>` |
| Isar header | `bool`, `u32`, `Option<u32>`, single-identifier named types | None | Single-identifier named type |

The named outcome syntax is used by the workspace's lifecycle dispatch
experiment. Its dedicated checker quotes the statement in Isabelle and
proves it in Lean for that extracted function. See “Lifecycle outcome
predicates” in the workspace verifier guide.

### Verify the fallible update

Set `AENEAS_ROOT` and `ISABELLE_ROOT` to the pinned installations described
in the workspace verifier guide. Run this from the workspace root with a
new output directory outside the checkout.

```sh
python3 proofs/Issy/check-postcondition.py \
  proofs/Issy/contract/try_replace_u32.rs try_replace \
  /tmp/issy-replace-proof --lean-property exact
```

Lean checks the symbolic execution equation over all admitted inputs.
Isabelle checks the Isar statement using that execution context.
`--lean-property exact` also reconstructs and proves a complete one-cell
result/state equation in Lean. Use `--lean-property guarded` for supported
partial guarantees, including two-cell properties. See “Guarded observation
predicates reconstructed in Lean” and “Two-cell outcomes” in the workspace
verifier guide for the supported forms.

The output directory contains the verification report in `verification.json`.
For Isar, `isabelle/context.txt` contains the observation context and the
checked closed proposition. To see a refusal, copy
`proofs/Issy/contract/try_replace_u32.rs` to `/tmp/issy-bad-replace.rs` and
change the successful write to `*target = previous`. Run the same command
with that source and a fresh output directory such as
`/tmp/issy-bad-replace-proof`. Rust accepts the function and verification
rejects the property. The maintained controls in
`proofs/Issy/test-symbolic-u32.py` also vary return values, branch conditions
and call sequencing.

## Compose policies and prove rollback

The rollback example stages a candidate when the caller is authorized and
maintenance is off. A second helper accepts the staged value when validation
succeeds and the operation is still active. Each uses `issy!` for its Boolean
policy. Starting at `7`, staging `11`, then cancelling returns `Err(7)`
and restores the cell to `7`. [Workflow source](examples/rollback/workflow.rs)

```sh
cargo run -p issy --features macros --example rollback
python3 proofs/Issy/check-postcondition.py \
  issy/examples/rollback/workflow.rs update \
  /tmp/issy-rollback-proof --lean-property exact
```

The caller proof uses checked equations for the helpers with their
implementations closed. The model covers the cell and the returned result.
The restoring write is part of the helper's behavior. An `Err` return leaves
the cell in the state produced by the function.

A helper can have its own `#[issy::post]`. Verify that annotation with the
helper as the selected root. A caller's ordinary verification reports linked
helper annotations under `helper_postconditions` with `"checked": false`.
The maintained helper-contract example separately checks each root and
re-proves the helper contracts inside the caller proof. The annotated helpers
are in `proofs/Issy/contract/rollback_contracts.rs`. See “Helper contracts
consumed by a caller” in the workspace verifier guide.

## Capturing Rust context

Rust resolves the lexical bindings and types of `term` identifiers. For
postconditions, Horatio validates the compiler-derived parameter identities,
types, return, and mutable places across native and annotated extraction.
Intermediate locals can contribute to the execution without becoming
observations in the property.

The supported symbolic scalar fragment covers Bool and U32 values, branching,
Boolean negation, U32 comparisons, calls to admitted helpers and reads and writes
to the admitted cells. Other eligible Boolean bodies use finite evaluation.
U32 cell verification is symbolic. Two-cell roots can call pure scalar helpers.
The verifier refuses unsupported operations such as general heap access, loops,
and word arithmetic. See “Isar properties over generated observations” in
the workspace verifier guide for the execution boundary.

The checked claims concern the function as extracted with the recorded tools
and configuration. Translation adequacy and the primitives' meaning across the
proof systems are part of the trust boundary. Concurrency and external effects
are outside the cell model. See “Exact Isar properties reconstructed in
Lean” in the workspace verifier guide for the remaining assumptions.

## Interpret generated values in an information model

The intuitionistic example uses actual `issy!` definitions as Boolean
valuations for Belle's optional `intuit` feature. A valuation that changes
from false to true is persistent on its two-world frame. One that changes
from true to false is refused. The example also interprets the open theorem
`[Q ==> R, P ==> Q] ⊢ P ==> R`. Interpretation refuses with 29 work units and
succeeds when retried with 30 on the same node buffer. The answers concern the
supplied finite frame and whether the theorem's premises hold. The proof
correspondence is described in the checkout at
`proofs/Minerva/Minerva/Verification/Belle/README.md`. [Example source](examples/intuitionistic.rs)

```sh
cargo run -p issy --features macros --example intuitionistic
```

## Agda contracts with `#[issy::settle]`

The `phase_barrier` example, `cargo run -p issy --features macros,affect --example phase_barrier`, uses
the re-exported `issy::affect` types and `#[issy::settle(...)]` on a pure function
inside a resource action. Compilation checks admission only and does not verify
that action. Source sent to `issy settle emit` must still contain
exactly one function using the canonical `#[issy::settle(...)]` path.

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

The command line is the `issy` binary, built with the `cli` feature. To
check a named proof, put the annotated function alone
in a file, emit its obligation into a fresh directory beside the Vav and
Cubical support modules and the specification module, and run the Agda
version that `issy/tests/agda/README.md` pins there only if every step before
it succeeded. For the repository's `meet` fixture and its `VavBoolSpec`
module:

```sh
scratch=$(mktemp -d) &&
  cargo +1.98.0 run --locked -p issy --features cli -- settle emit issy/tests/fixtures/meet.rs > "$scratch/VavGenerated.agda" &&
  cp -R vav/agda/Vav issy/agda/Cubical issy/tests/agda/VavBoolSpec.agda "$scratch/" &&
  (cd "$scratch" && agda --no-libraries --ignore-interfaces --safe --cubical --warning=error -i . VavGenerated.agda)
```

A dotted module such as `Spec.Inner` and each module it imports go at their
module paths under the directory, here `Spec/Inner.agda`.

`issy/verify.py` replays the repository's own fixtures and
generated controls; it takes no input of yours.
