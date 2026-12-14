# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.1.0] - 2026-12-08

### Added

- Initial release of `will`, the pure deterministic core extracted from `wills`:
  manifests, pins, evidence records, freshness evaluation, pin-move staleness
  impact, Lean/Kani/Aeneas output parsers, and Lean declaration-graph analysis
  (`less`).
- Zero filesystem I/O, zero subprocesses, and zero OS signal dependencies,
  enabling `wasm32-unknown-unknown` and sandboxed evaluation targets.
- Optional `fixture` feature exposing the demo project for downstream test
  suites.
- Packaged dual-license texts (`LICENSE-APACHE` and `LICENSE-MIT`).
