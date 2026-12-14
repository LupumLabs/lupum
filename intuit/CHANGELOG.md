# Changelog

All notable changes to this crate are documented in this file. The format
follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before 1.0.0,
any release can change the public API.

## [0.2.0] - 2026-12-04

### Added

- Static classification transport. `Judgement::check_transport` checks a
  pointed map between two admitted models and returns a
  `TransportedClassification`, or a `TransportError` holding a
  `TransportRejection` or a `Refusal`.
- `Display` for `Rejection`, `TransportRejection`, `Matrix` and `LimitKind`.

### Migration from unpublished Minerva checkouts

The API was developed as the `minerva::intuition` module, which no published
`minerva` release contains. Code written against such a checkout migrates as
follows:

- Depend on `intuit` instead of `minerva` when only this logic is needed.
- Replace `evaluate(model, formula, world, scratch, limits)` with
  `model.query(formula, world)?.evaluate(scratch, limits)`. Query construction
  validates the subject before execution limits are considered.
- Evaluation returns `Refusal`; `Judgement::query` replaces the separate subject
  accessors. Formula and model vocabulary slots still agree by caller-assigned
  position.
- The limit discriminator is `LimitKind`, formerly `Resource`; its variants and
  refusal behavior are unchanged.
- Completion validation has public `Rejection` variants for invalid embeddings,
  changed atoms, and immediate-edge disagreement; exhaustive error matches must
  handle them.

## [0.0.1] - 2026-10-11

Initial release.
