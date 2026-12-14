# Contributing to Lupum

Thank you for your interest in contributing to Lupum.

## Licensing

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in Lupum by you, as defined in the Apache-2.0 license, shall be
dual-licensed under the [MIT License](LICENSE-MIT) and the
[Apache License, Version 2.0](LICENSE-APACHE), without any additional terms or
conditions.

## Before Opening a Pull Request

Please run the standard workspace checks from the repository root:

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
cargo test --workspace
```

Repository hygiene, Lean import boundaries, and declarative verification suites
are defined in [proofs/verify.toml](proofs/verify.toml) and run with
[MerCI](https://github.com/LupumLabs/merci) (`merci verify run hygiene` /
`merci verify run rust`). See [proofs/README.md](proofs/README.md) for Lean 4
proof targets.
