# maximum

Opt-in deterministic components and declarative views built on [`lupum`](https://crates.io/crates/lupum).

`maximum` is `#![no_std]` + `alloc`, forbids `unsafe` code, performs no I/O,
and registers nothing on import. Cargo features make individual domain
components available to compile; the embedding host still approves every
operation's `Manifest`, `CapabilitySet`, and `Limits` explicitly before
executing a rollout.

## Crate Role in LUPUM `0.1.4`

`maximum` sits in the four-crate permissive (`MIT OR Apache-2.0`) LUPUM core:

- **`lupum`:** Core `#![no_std]` `Component`, `view`, `viewport`, `host`, and
  `rlvr` SDK.
- **`maximum` (this crate):** Reusable, feature-gated deterministic components
  implementing `lupum::Component`.
- **`lupum-plugin`:** In-process tool adapter exposing an approved rollout
  behind closed JSON schemas.
- **`maximus`:** Axum HTTP/SSE gateway, verification runtime, and `lupum` CLI
  binary (`cargo install maximus`).

## Cargo Features

Default features are empty so downstream builds pay only for the domains they
enable:

- `attest`: Bounded SLSA provenance receipt and SBOM verification.
- `audio`: Bounded PCM energy and waveform reconstruction checks.
- `audit`: Policy finding inspection and bounded source checks (with `beowulf`
  masking).
- `finance`: Exact present values and bounded financial analyses (with
  `beowulf` and `libm`).
- `media`: Bounded PNG, JPEG, and WebP header inspection and RGB adaptation.
- `search`: Bounded masked document indexing and BM25 ranking (with `beowulf`
  and `libm`).
- `tabular`: Bounded tabular profiling and anonymized column views.

Additional domains (including `circuits` and `ops` in Wave 3) are added as
opt-in Cargo features in `0.1.x` without breaking existing feature selections.

## Example (`Cargo.toml`)

```toml
[dependencies]
lupum = { version = "0.1.4", default-features = false, features = ["host"] }
maximum = { version = "0.1.4", default-features = false, features = ["tabular"] }
```

## Ecosystem Repositories

- [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (`MIT OR Apache-2.0`): `lupum`, `lupum-plugin`, `maximum`, `maximus`, `rhapsody`, `rhapsode` (with bundled `rhapsode/wasm`), `fora`, `wolves`, `cubical`, `minerva`, `beowulf`, `lupo`.
- [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) (`AGPL-3.0-only`): `max`, `navier`, `mhd`, `fusion`, `helena`, `chiaroscuro`.
- [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) (`AGPL-3.0-only`): `ethos`, `kalos`, `kalos-display`, `luff`, `polis`, IDE.
- [`LupumLabs/merci`](https://github.com/LupumLabs/merci) (`AGPL-3.0-only`): `merci`, `helen`, `halina`.

## License

Dual-licensed under either MIT or Apache-2.0, at your option
(`MIT OR Apache-2.0`).
