# Changelog

All notable changes to `will` are documented in this file.

## 0.2.0 (2026-12-15)

Repurposed `will` as the `#![no_std]` session controller and wire communication
interface crate for `wdaemon` and the Marcellus ecosystem.

### Added

- `will::controller`: `no_std` branded session controller, bounded per-session
  FIFO delivery over Minerva, and exclusive seat custody (extracted from
  `adaemon::controller`).
- `will::protocol`: `no_std` validated wire types (`OpenPath`, `PathError`,
  `Request`, `Reply`, `OpenOutcome`, `FrameError`) and sans-I/O framing
  (`WDM1` / `WDY1`).
- `will::io`: `FrameRead` and `FrameWrite` traits plus typed framing helpers
  preserving silence-before-frame boundaries.

### Removed

- Legacy `0.1.0` project-verification core (archived for `merci`).
