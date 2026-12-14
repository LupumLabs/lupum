# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `issy::bisimulation`, present in every build, checks certificates that two
  states of finite labelled transition systems of up to 64 states are not
  bisimilar, with explicit budgets and no allocation or dependencies. It is the
  checker published as `merci::bisimulation` in `merci` 0.1.0 and exported from
  `minerva::metis` in `minerva` 0.3.1, with the same types.
- Modules `affect`, `belle`, `intuit`, `intuitif`, `potentia` and `vav`, each
  re-exporting the crate of the same name behind a feature of the same name.
  The `full` feature enables all six and the macros; no feature is on by
  default.
- `#[issy::settle(module = "..", predicate = "..", proof = "..")]` attaches an
  Agda contract to a function in Vav's closed Boolean fragment and emits it
  with the generated obligation in its rustdoc and a check that each spelled
  type is the primitive `bool`. In this version
  compilation settles admission only; the named proof is settled by an explicit
  Agda run on the obligation that `issy settle emit` writes. The attribute
  replaces `#[cubical::contract]` from the `cubical` 0.0.1 contract pilot.
- The `issy` binary, behind the new `cli` feature, which `full` leaves out and
  which adds no library items. `issy settle emit`, `issy settle check-encoding`
  and `issy settle bundle` write and check `#[issy::settle]` obligations and
  Agda inputs; `issy rzk emit` and `issy rzk check-encoding` do the same for
  Rzk; `issy agda prepare-builtins` prepares Agda's builtin interfaces on Linux
  and macOS. It exits 2 when the arguments match no command and 1 for any
  refusal or failure. It replaces the `cubical` command of the repository's
  unpublished contract package, now removed, and keeps its artefact formats.
- Examples: `intuitionistic` uses `issy!` definitions as valuations for Belle's
  finite-model interpretation; `verify_agent_certificate` checks a bisimulation
  certificate and rejects a forged one; `phase_barrier`, moved from the
  `affect` crate, uses `#[issy::settle(...)]` on a function called inside an
  `issy::affect` computation.
- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`,
  and the `agda/Cubical` support modules that the binary embeds.

### Changed

- `issy` is an ordinary `no_std` library instead of a procedural-macro crate.
  The macros moved to the new `issy-macros` crate and are re-exported at the
  same paths, `issy::issy!`, `#[issy::post]` and `#[issy::settle]`, behind the
  `macros` feature, which is off by default: code that uses them must enable
  `macros` or `full`. Their expansions still name only `::core`.
- The macros use `belle` 0.2.0. `#[issy::post]` keeps the function's
  attributes and body as written, applies the token budget only to the
  predicate and signature, accepts items forwarded through `macro_rules!`,
  limits an Isar statement to 16 KiB of decoded source and refuses a second
  postcondition attribute on one function. Its verification predicate copies
  its types from the signature and writes no `::core` path, so a crate renamed
  to `core` cannot change it, and the function's statements move into their
  own block.
- The documentation states what `#[issy::post]` does in an ordinary build and
  that its verifier lives in the repository.

## [0.0.1] - 2026-09-27

Initial release.
