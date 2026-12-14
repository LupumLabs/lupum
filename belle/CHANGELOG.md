# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `interpretation`, behind the new `intuit` feature, interprets an admitted
  `Formula` or kernel `Theorem` under a named vocabulary in a finite Intuit
  model, with an explicit allowance for each step.
- `frontend::contract`, behind `frontend`, admits the Agda contract and Boolean
  function of `#[issy::settle]` and writes its obligation. It takes over the
  declaration logic of `#[cubical::contract]` from the `cubical` 0.0.1 contract
  pilot.
- docs.rs documents every feature and labels the items each one enables.
- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- `frontend` requires `vav` 0.2.0 and does not enable its optional `quiver`
  feature.
- `frontend::expand_post` keeps the function's attributes and body tokens as
  written instead of reparsing the function, so the token budget covers only
  the predicate and the signature. It accepts items forwarded through
  `macro_rules!`, limits an Isar statement to 16 KiB of decoded source and
  refuses a second postcondition attribute.
- The predicate that `frontend::expand_post` emits under `cfg(issy_verify)`
  copies each observation type from the signature, names `Ok` and `Err`
  through the signature's `Result` path and returns the bare `bool`, instead
  of writing `::core` paths, so a crate renamed to `core` cannot change it. The
  function's statements move into their own block in every profile, not only
  for named outcomes.
- Identifier and nesting bounds come from Vav's `admission` module.
  `frontend::MAX_EXPRESSION_DEPTH` is still 32.
- `issy!` refuses a lowercase `true` or `false` with the capitalized spelling to
  write, and a `term` with more than eight identifier occurrences with a message
  about occurrences rather than parameters.

## [0.0.1] - 2026-09-27

Initial release.
