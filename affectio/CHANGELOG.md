# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `desc::prepared`: a prepared single-step description transition whose
  commit allocates nothing, and `desc::prepared::bank`, which prepares from
  backing acquired in advance.
- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- Requires `affectus` 0.2.0.

### Removed

- The optional `cubical` feature and its `affectio::cubical` re-export of the
  `cubical` 0.0.1 contract pilot. No feature replaces it: to attach a contract
  to a pure function called inside an action, depend on `issy` with its
  `macros` feature and write `#[issy::settle(...)]`.

## [0.0.1] - 2026-09-12

Initial release.
