# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- Requires `affectus` 0.2.0 and `affectio` 0.2.0.

### Removed

- The optional `cubical` feature and the `affect::cubical` re-export. No
  feature replaces it: depend on `issy` with its `macros` feature for
  `#[issy::settle(...)]`.
- The `phase_barrier` example. It now ships with the `issy` crate, needs its
  `macros` and `affect` features, and uses `#[issy::settle(...)]`.

## [0.0.1] - 2026-09-12

Initial release.
