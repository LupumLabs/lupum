# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- `Catalog::full_scan_reservation`: the conservative total allowance for
  attempting every offered entry.

### Changed

- Requires `intuit` 0.2.0. The packaged `classification_transport` and
  `recorded_rows` examples use its transport API and do not build against
  `intuit` 0.0.1.

## [0.0.1] - 2026-10-26

Initial release.
