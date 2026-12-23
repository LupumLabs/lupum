# Belle

`belle` is the logic behind Issy's macros. Its default crate is a small,
bounded kernel for implication: it parses formulas such as `P ==> Q`, builds
theorems with three inference rules, and keeps proof terms that record which
assumption each step uses. The `frontend` feature adds what the macros need,
checking Boolean definitions, postcondition annotations and Agda contract
declarations through Vav. The `intuit` feature interprets formulas and
theorems in finite Intuit models.

```toml
[dependencies]
belle = "0.2.0"
```

| Feature | Default | Adds |
| --- | --- | --- |
| `frontend` | no | `belle::frontend`: admission and Rust emission for `issy!`, `#[issy::post]` and `#[issy::settle]`, through `vav` 0.2.0 (without its `quiver` feature), `proc-macro2`, `quote` and `syn` |
| `intuit` | no | `belle::interpretation`: interpretation in finite models through `intuit` 0.2.0 |

Without features the crate is `no_std`, needs `alloc` and has no dependencies.

## Example

```rust
use belle::{Formula, Theorem};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let p = Formula::parse("P")?;
    // Assume P, then discharge the assumption: a closed proof of P ==> P.
    let identity = Theorem::assume(p.clone()).introduce(&p)?;
    assert!(identity.hypotheses().is_empty());
    assert_eq!(identity.conclusion().to_string(), "(P ==> P)");
    Ok(())
}
```

## Guarantees and limits

A formula is `primary ["==>" formula]` with `primary := identifier | "(" formula ")"`;
implication associates to the right and identifiers match
`[A-Za-z][A-Za-z0-9_]*`. `Formula::parse` refuses source over 16 KiB
(`MAX_SOURCE_BYTES`) before scanning, atoms over 64 bytes (`MAX_ATOM_BYTES`)
and formulas over 255 nodes (`MAX_NODES`) or depth 32 (`MAX_DEPTH`), with a
typed error and byte position. `Theorem` has no public constructor besides its
rules: `assume`, `introduce`, which discharges a hypothesis, and `eliminate`,
which applies an implication to its exact premise. A theorem holds at most 32
hypotheses (`MAX_HYPOTHESES`), a refused rule leaves its inputs unchanged, and
a theorem with hypotheses is conditional, not a closed proof.

`term::Term` is a checked derivation over at most 32 numbered assumption slots
(`term::MAX_SCOPE`), with at most 255 nodes and depth 32. Its four constructors
are the only way to build one, and equality is up to renaming of bound slots.
`Term::erase` replays a term through the kernel and returns the `Theorem`. It
has no error type: it relies on replay never being refused, which the tests
exercise but no proof covers for every term.

`belle::isar` reads a fixed subset of Isabelle's outer syntax: at most 16 KiB of
source, 4,096 tokens including whitespace and comments, and nesting depth 64.
`parse_statement` accepts one named `lemma` or `theorem` header. Parsing grants
no meaning, typing or proof. `belle::certificate::decode` reads a transport
packet of at most 266 bytes into a candidate that carries no proof status.

With `frontend`, `issy!` identifiers and `#[issy::post]` parameter names are
limited to 64 bytes including any `r#`, and postcondition references to 66;
expressions nest to depth 32 and definitions take at most eight Boolean
parameters, on top of Vav's token budgets. A function under `#[issy::settle]`
is parsed by Vav's fragment parser, without syn, and admitted by its Boolean
fragment; its contract arguments are limited to
128 ASCII bytes and the generated Agda obligation to 256 KiB. With `intuit`, every stage of
interpretation takes an explicit allowance, and a shortage is a refusal with no
partial answer. No part of the crate performs I/O or runs a prover.

## Related crates

The `issy` crate provides the macros behind its `macros` feature, implemented
in `issy-macros` on top of `belle::frontend`, and re-exports this crate as
`issy::belle` behind its `belle` feature. `vav` owns the
admission of the Boolean fragment. `intuit` evaluates the finite models used
by `belle::interpretation`.

## Evidence

The kernel's inference operations, the proof-term constructors and erasure,
and finite-model interpretation are translated to Lean with Charon and Aeneas.
The Lean development states and proves that successful rule applications
preserve logical validity of sequents (`Issy.Preservation`), that successful
term constructors preserve structural typing and slot association
(`Minerva.Verification.Belle.TermConstruction`), and that interpretation
returns the Intuit meaning of the exact source formula or theorem
(`Minerva.Verification.Belle`). These results assume the translation is
faithful; the parser and the macro case generator are trusted. The lane that
extracts emitted definitions records the hashes of its inputs and generated
Lean in `proofs/Issy/emitted/emission.json`, which lags its sources; it is
renewed only by a pinned Aeneas run, and that run has not been made on the
current tree. A comparison
script checks the Isar lexer and header parser against Isabelle's own on a
fixed corpus. The
[assurance notes](https://github.com/almanaculum/wills/blob/belle-v0.2.0/belle/ASSURANCE.md)
in the repository give the details. The design notes and literature questions
behind the crate, `DESIGN.md` and `RESEARCH.md`, stay in the repository.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
