# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `WordSubstitution` and `ExpandedWord`: one owned, bounded image word per
  source generator, with checked expansion and composition. `ImageError`
  reports the refused generator.
- `PathMap` and `PathMapError`: maps that send generators to target identities
  or composite paths, with `map_word`, `map_path`, `then` and nerve mapping.
- `QuivMap::to_path_map`.
- The package includes the license texts, `LICENSE-APACHE` and `LICENSE-MIT`.

### Changed

- Requires `affectus` 0.2.0.
- Quiver, path and nerve admission are restructured so that the repository's
  Lean extraction can translate them. Results are unchanged.

## [0.0.1] - 2026-10-04

Initial release.
