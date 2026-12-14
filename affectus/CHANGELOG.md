# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- `CubeMap` construction, application, composition and identity, and
  `SimplexMap` admission, use explicit loops instead of iterator adapters, so
  that the repository's Lean extraction can translate them. Results and the
  order of refusals are unchanged.

## [0.0.1] - 2026-09-12

Initial release.
