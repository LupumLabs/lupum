# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

Initial release. The `issy!` macro and the `#[post]` attribute were part of
`issy` 0.0.1, which was itself the procedural-macro crate; `#[settle]` is new
in this release. `issy` re-exports all three at the same paths, `issy::issy!`,
`#[issy::post]` and `#[issy::settle]`, behind its `macros` feature, so depend
on `issy` rather than on this crate.

Since `issy` 0.0.1, the predicate that `#[post]` emits under `cfg(issy_verify)`
copies its types from the signature, names `Ok` and `Err` through the
signature's `Result` path and returns the bare `bool`, instead of writing
`::core` paths, and the function's statements move into their own block.
