# Vav

`vav` checks small, bounded fragments of Rust and keeps each one together with
its meaning. The central fragment is pure Boolean functions: `boolean::Program`
admits a `fn` of up to eight parameters spelled `::core::primitive::bool`,
whose body uses Boolean literals, parameters, `!`, `&&`, `||`, blocks and total
`if`. It lowers that function to a conditional tree, evaluates the tree
without allocating, and prints or checks Agda and Rzk encodings of exactly that
tree. Further modules
admit finite codes, dependent records and vectors, ordered field environments,
and owned sequences of resource operations with their own concrete syntax.

```toml
[dependencies]
vav = "0.2.0"
```

| Feature | Default | Adds |
| --- | --- | --- |
| `quiver` | no | `vav::quiver`, which interprets `potentia` free paths as compositions of telescope substitutions; adds `potentia` 0.2.0 and, through it, `affectus` 0.2.0 |

Without features the crate depends on `proc-macro2`, `syn` and
`unicode-normalization`. The package also carries the Agda support modules
under `agda/Vav` and the Rzk support module under `rzk/`.

## Example

```rust
use vav::boolean::Program;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let program = Program::parse(
        "fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool)
            -> ::core::primitive::bool { x && y }"
            .parse()?,
    )?;
    let term = program.lower();
    assert_eq!(term.apply(&[true, false]), Ok(false));
    assert_eq!(
        term.agda()?.as_str(),
        "(branch (param fzero) (param (fsuc fzero)) (lit false))"
    );
    Ok(())
}
```

`Program::parse` takes a `proc_macro2::TokenStream`, so the same call works
inside a procedural macro; its recursion is bounded, as described below.

## Modules

| Module | Contents |
| --- | --- |
| `boolean` | Boolean functions: admission, lowering, evaluation, Agda and Rzk encodings, quotation and substitution |
| `fragment` | The Boolean function syntax as a typed tree, parsed without syn in recursion bounded to 32 levels |
| `syntax` | Token budgets checked before syn parses, and the parser stack obligation of those entries |
| `admission` | Signature, parameter, binder and nesting admission shared with frontends such as Belle |
| `finite` | Finite codes built from `Fin(n)`, sums and products, with normal forms |
| `assignment` | A checked Boolean condition paired with two lengths |
| `record` | Length-indexed record bodies over a checked condition |
| `vector` | Boolean vector captures whose length is part of the context |
| `telescope` | Ordered environments of Booleans, lengths and vectors, and substitutions between them |
| `owned`, `surface` | Owned sequences of resource operations, and their concrete syntax |
| `sequence_family` | Finite families of codes over one captured sequence |
| `cell` | An inert request to replace one exclusively borrowed value |
| `quiver` | Interpretation of `potentia` paths (feature `quiver`) |

## Guarantees and limits

`boolean::Program::parse` does not use syn. `fragment::Function::parse` admits
at most 1,024 tokens, 32 levels of groups and 1,024 bytes per literal, then
reads the function into a typed tree; every nested production takes one of
`admission::MAX_DEPTH` levels, so for any token stream the parser recurses at
most a fixed number of functions per level over 32 levels. It refuses anything
else with a `fragment::Refusal`, a span and a closed `Kind`.

The other Rust entries parse with syn behind a token budget.
`syntax::BoundedTokens` admits at most 1,024 tokens, 32 levels of groups, 64
operator or branch tokens and 1,024 bytes per literal, refuses anything larger
with a `syn::Error` before building a syntax tree, and then parses only a
closure or a signature, the grammars of Issy's `#[issy::post]`.
`syntax::BoundedFunction` admits one function item for `surface::Sequence::parse`
under the same limits, except that a `;` directly in a brace group that lies in
the item's own token stream (such as the body, also through an invisible group
at that level) returns the operator count to its value at that group's opening
brace, so each such statement has 64 less the operators before its group. A
`;` in a nested block keeps the running count. These budgets apply after
tokenization, so a caller that reads files must bound their size first.
Admission does not recurse and runs on any stack. Parsing with syn does:
`BoundedTokens::parse_closure`, `BoundedTokens::parse_signature`,
`BoundedFunction::parse` and `surface::Sequence::parse` need
`syntax::PARSER_STACK_BYTES`, 5 MiB, on the caller's stack, and stack
exhaustion aborts the process instead of returning an error. That figure was
measured, not derived, with syn 2.0.104 unoptimised on aarch64-apple-darwin;
another parser version, target or optimisation level can need more. Boolean
expressions nest at most 32 levels including the root, and a function takes at
most eight inputs (`admission::MAX_INPUTS`). Binder names are compared after removing `r#` and
applying Unicode NFC.

`Term::apply` requires exactly one input per declared parameter and reports a
mismatch with `boolean::ArityError`. `Term::check_agda` and
`Program::check_rzk` accept a saved encoding only if it has exactly the
retained term's constructors and parameter indices; equal truth tables are not
enough. Candidates and emitted modules are limited to 256 KiB, and errors
report a kind and byte offset without echoing the candidate. The Rzk encoding
covers at most four referenced inputs (16 cases) and four conditionals.

Constructions that build syntax have fixed budgets: `finite::Budget::MAX`
allows 193 nodes and depth 32, record bodies and substituted conditions have
the same limits, and a substitution's canonical encoding is limited to 256 KiB.
Owned sequences take an explicit invocation bound from the caller. The
`quiver` interpreter charges every copied vector entry against one cumulative
allowance. Refusals are typed, and several, such as `finite::JoinRefusal`, hand
back the refused operands. The crate has no file system or prover access, and a
value of these types never by itself means that a proof was checked.

## Related crates

`belle` uses `admission` and `boolean` to check the input of Issy's `issy!`
macro. `issy` re-exports this crate as `issy::vav` behind its `vav` feature.
`potentia` supplies the paths that the `quiver` feature interprets.

## Evidence

The Boolean lowerer and the Agda encoding checker are translated to Lean with
Charon and Aeneas. The `Vav` Lean library states and proves that lowering is
total, preserves parameter scope and Boolean meaning and produces at most three
target nodes per source node (`Vav.Proofs`), and that the checker accepts a
byte string exactly when it spells the term's constructors, literals and
parameter indices at the declared arity, within the byte cap and with the
permitted ASCII whitespace (`Vav.Checker.*`). Accepted bytes are therefore not
a canonical form. Evaluation,
quotation, assignment admission, substitution, record, vector, telescope and
owned-continuation constructors have similar correspondence theorems, in
modules such as `Vav.Evaluation`, `Vav.Quotation` and `Vav.Telescope`. The
packaged Agda modules prove the encoding correspondence on the Agda side. These
results assume that the translation is faithful to the compiled Rust; parsing
and compilation are trusted. The [assurance
notes](https://github.com/almanaculum/wills/blob/vav-v0.2.0/vav/ASSURANCE.md) in
the repository give each module's contract and the theorems, tests and replays
behind it.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
