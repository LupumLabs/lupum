# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `admission`: signature, parameter, binder and nesting admission shared with
  frontends such as Belle.
- `finite`: bounded finite codes and chosen ordinal normal forms.
- `fragment`: the Boolean function syntax as a typed tree, parsed without syn.
  `Function::parse` checks the token, group and literal limits of `bound`, then
  parses in recursion that takes one of `admission::MAX_DEPTH` levels per
  nesting; `Refusal`, with a closed `Kind` and `Construct`, reports what it
  refuses at its span, and `RESERVED` lists the words that cannot be an
  identifier.
- `boolean::Program::admit`, the policy of `Program::parse` applied to a parsed
  `fragment::Function`.
- `quiver`: interpretation of Potentia free paths in the telescope fragment,
  behind the new `quiver` feature. The feature is off by default; enabling it
  adds a dependency on `potentia` 0.2.0.
- `sequence_family`: checked finite families over one captured sequence.
- `surface`: concrete syntax for finite owned sequences, with named phases and
  joins.
- `owned::sequence`, finite owned sequences with ordered record tails, and
  `owned::continuation::TailView`.
- `syntax::BoundedFunction`, which admits one function item under the limits of
  `BoundedTokens::new`, except that a `;` directly in a brace group lying in the
  item's own token stream, also through an invisible group at that level,
  returns the operator count to its value at that group's opening brace. Such a
  statement's allowance is thus 64 less the operators before its group; a `;`
  in a nested block keeps the running count. Its only parse is `syn::ItemFn`.
- `syntax::PARSER_STACK_BYTES`, 5 MiB: the stack that the caller of every entry
  that runs syn must provide: `BoundedTokens::parse_closure` and
  `parse_signature`, `BoundedFunction::parse` and `surface::Sequence::parse`.
  Admission runs on any stack; parsing recurses on the caller's stack, and
  exhaustion aborts the process. The figure is measured, not derived: the
  largest admitted streams needed about 2.8 MiB with syn 2.0.104 unoptimised
  on aarch64-apple-darwin, and another parser version, target or optimisation
  level can need more.
- `Debug` for every public type, and `Clone`, `PartialEq` and `Eq` for
  `telescope::Value`.
- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- `boolean::Program::parse` parses with `fragment::Function::parse` instead of
  syn, so it needs no parser stack. Depth 32 replaces the 64 operator
  allowance for a single function: 63 nested `!`, refused for operators in
  0.1.0, are refused for depth. It refuses inner attributes, attribute values other than one literal,
  `fn f<>`, and invisible groups other than around the item, a visibility, an
  attribute's contents or value, a block or an operand, all of which syn
  admitted.
- **Breaking:** `syntax::BoundedTokens::parse` is replaced by `parse_closure`
  and `parse_signature`, so no syn grammar that the budget does not cover, such
  as a `use` tree without its keyword, can be parsed through it.
- `boolean::rzk::ErrorKind` is `#[non_exhaustive]`.

### Fixed

- The syntax budget of `syntax::BoundedTokens` counts every Rust keyword except
  `_`, `self`, `Self`, `crate`, `super`, `true` and `false`, each call or index
  group chained after another group, and each `:` within a `use` declaration
  as operators. Long chains of `return`, `match`, `box` patterns, `as` casts,
  calls or `use` path segments, among others, were admitted and then
  overflowed the stack while the parsed tree was built, rendered or dropped,
  which in a debug-built proc macro crashes the compiler. Keywords such as `fn` and `let` now also count,
  so a stream has one or more fewer operators than in 0.1.0.

## [0.1.0] - 2026-09-27

This release and 0.0.1 are not recorded in this file.
