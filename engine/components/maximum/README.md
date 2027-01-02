# maximum

Pull only the deterministic domain logic your host authorizes: CSV profiling,
BM25 search, source auditing, financial math, SLSA attestation, PCM audio, or
image header inspection, all built on [`lupum`](https://crates.io/crates/lupum)
inside the [LUPUM](https://lupum.io) core. Every component implements
`lupum::Environment` and `lupum::Operation` in `#![no_std]` + `alloc` Rust,
forbids `unsafe` code, performs zero I/O, and registers nothing on import.

Turning on a Cargo feature makes that domain available to compile, never active
by default; the embedding host still approves every operation's `Manifest`,
`CapabilitySet`, and `Limits` explicitly before running a rollout. Targets Rust
1.98 or later (`MIT OR Apache-2.0`).

## Install

Default features are empty so downstream binaries pay only for the domains they
enable:

```toml
[dependencies]
lupum = { version = "0.1.5", default-features = false, features = ["host"] }
maximum = { version = "0.1.5", default-features = false, features = ["tabular"] }
```

## Domain Features

| Feature | Capabilities | Extra Dependencies |
| :--- | :--- | :--- |
| `attest` | Bounded SLSA provenance receipt and CycloneDX SBOM checks | `serde`, `serde_json`, `sha2` |
| `audio` | Bounded PCM energy and waveform reconstruction checks | `serde` |
| `audit` | Policy finding inspection and bounded source/license checks (`audit::ci_audit`) | `beowulf`, `serde`, `serde_json`, `sha2` |
| `finance` | Exact present values and bounded financial analyses | `beowulf`, `libm`, `serde`, `sha2` |
| `media` | Bounded PNG, JPEG, and WebP header inspection and RGB adaptation | `serde` |
| `search` | Bounded masked document indexing and Okapi BM25 ranking with selectable viewport bars | `lupum/viewport`, `beowulf`, `libm`, `serde`, `sha2` |
| `tabular` | Bounded CSV profiling, group-by statistics, column pseudonymization, and selectable viewport bars | `lupum/viewport`, `hce`, `serde`, `sha2` |

### Interactive Selection Contract (`search` and `tabular`)

Both `search` and `tabular` activate the numeric `lupum/viewport` contract.
Register `Query::extract` (for `search`) or `Profile::extract` (for `tabular`)
on the default view, then bind the corresponding `choice()` control to slot 0.
The host must allow controls explicitly and stage a presentation before
committing a selectable result; headless calls still return the full checked
JSON summary (`ColumnSummary` or ranked search statistics).

Frames emitted by these extractors carry numeric bars and static labels only,
never raw cell text or document snippets, and reject comparisons, slices, and
frame intervals.

## Example: Inspecting a Manifest and Input Contract

```rust
use maximum::lupum::Operation;
use maximum::tabular::{Profile, ProfileRequest};

fn inspect_tabular() {
    let manifest = Profile::manifest().expect("valid manifest");
    assert_eq!(manifest.name(), "lupum.tabular.profile");

    let request = ProfileRequest {
        csv: "id,region,units\n1001,east,2\n1002,west,7\n1003,east,4".into(),
        filter_equals: Some(["region".into(), "east".into()]),
        anonymize_columns: vec!["id".into()],
    };
    assert_eq!(request.anonymize_columns.len(), 1);
}
```

For complete host settlement, presentation staging, and control binding flows,
see the
[LUPUM 0.1.5 host contract and migration guide](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/MIGRATION.md)
and the
[tabular selection test suite](https://github.com/LupumLabs/lupum/blob/main/engine/components/maximum/tests/tabular.rs).

## Companion Crates and Ecosystem

`maximum` sits inside the five-crate permissive (`MIT OR Apache-2.0`) core in
[`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) alongside
[`lupum`](https://crates.io/crates/lupum) (environment SDK),
[`lupum-plugin`](https://crates.io/crates/lupum-plugin) (in-process JSON tool
adapter), [`maximus`](https://crates.io/crates/maximus) (HTTP/SSE gateway and
`lupum` CLI), and [`lupi`](https://crates.io/crates/lupi) (terminal monitor).

- [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (`MIT OR Apache-2.0`): `lupum`, `maximum`, `lupum-plugin`, `maximus`, `lupi`, `polisd`, `anna`, `hce`, `rhapsody`, `rhapsode`, `fora`, `wolves`, `beowulf`, `cubical`, `minerva`, `lupo`.
- [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) (`AGPL-3.0-only`): `max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`.
- [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) (`AGPL-3.0-only`): `ethos`, `kalos`, `kalos-display`, `luff`, `polis` (with permissive `ethica`).
- [`LupumLabs/merci`](https://github.com/LupumLabs/merci) (`AGPL-3.0-only`): `merci`, `mercies`, `merciful`, `merciless`, `merci-ui`.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
