# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.1.1] - 2026-12-08

### Changed

- Extracted the pure, zero-I/O deterministic core (manifests, pins, records,
  freshness evaluation, staleness impact, checker output parsers, and Lean
  declaration-graph analysis) into the standalone `will` 0.1.0 crate and
  re-exported it unchanged from `wills`.

## [0.1.0] - 2026-12-08

### Added

- Initial release of `wills`, a library and CLI for pinned project verification
  provenance: manifests, pins, evidence records, freshness evaluation, and
  pin-move staleness impact across `kani`, `translation` (Charon/Aeneas), and
  `lean` checkers.
- `less`: Lean declaration-graph analysis (`cone`, `unreached`, and `sorry`
  blockers) exposed both through the library and the `merciless` binary.
- `workspace`: workspace loading, atomic record writes, static site publication
  (`publish_site`), and shell-escaped repair advice (`check_command`,
  `repair_advice`, `repair_advice_for`) respecting pointer-width compatibility
  and OS command-length limits.
- Optional `fixture` feature exposing the demo project for downstream test
  suites.
- Packaged dual-license texts (`LICENSE-APACHE` and `LICENSE-MIT`).
