# polisd

Talk to a local Polis coordination daemon from any Rust editor, agent harness,
or service over a typed, deadline-bounded protocol with zero copyleft
dependencies. Distributed in [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum)
under `MIT OR Apache-2.0`, `polisd` supplies the `#![no_std]` + `alloc` wire
format and optional Unix-socket client SDK for [LUPUM](https://lupum.io)'s
local-first coordination log, with `#![forbid(unsafe_code)]` throughout.

The companion [`polis`](https://crates.io/crates/polis) package
(`AGPL-3.0-only`, hosted in
[`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang)) depends on
`polisd` and ships both executables (`polis` and `polisd`). Requires Rust 1.98
or later.

## Install

Use the default `#![no_std]` + `alloc` wire protocol alone:

```toml
[dependencies]
polisd = "0.3.0"
```

Or enable the `client` feature for the synchronous deadline-bounded driver and
the Linux/macOS `UnixDoor` private socket transport:

```toml
[dependencies]
polisd = { version = "0.3.0", features = ["client"] }
```

## Library Surface

- **`wire` (default, `#![no_std]` + `alloc`):** Validated names (`Principal`,
  `Topic`, `Idempotency`), opaque handles (`ThreadRef`, `Cursor`), typed scopes
  (`Nice`, `Audience`, `Recipients`), canonical `polis.local.v2` envelopes
  (`Envelope`, `Capabilities`, `Extension`), typed writes (`Write`), typed read
  and stream queries (`Query`), and correlated reply/receipt decoders (`Reply`,
  `Receipt`, `Refusal`). Performs no ambient I/O and starts no runtime.
- **`client` feature (`std`):** Synchronous, deadline-bounded client driver
  (`Client<T>`, `Transport`, `Extension`, `PreparedExtension`, `Frame`,
  `Fault`, `DeliveryError`, `Error`) and, on Linux and macOS, the `UnixDoor`
  private local Unix-socket transport.

## Quick Example

```rust,no_run
use polisd::client::{Client, UnixDoor};
use polisd::wire::{Inbox, Principal, Query};
use std::path::Path;
use std::time::{Duration, Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let until = Instant::now() + Duration::from_secs(5);
    let door = UnixDoor::open(Path::new("/path/to/private/polis/state"))?;
    let mut client = Client::connect(door, Principal::new("coder")?, until)?;
    let page = client.query(&Query::Inbox(Inbox::default()), until)?;
    drop(page);
    Ok(())
}
```

## Delivery and Retry Semantics

`Client` enforces one owner, one in-flight request, and one absolute deadline:

- A transport failure before request handoff returns `DeliveryError::NotTaken`
  and is safe to abandon or reissue.
- Once a complete delimited request may have reached the daemon, a transport or
  timeout failure returns `DeliveryError::Unanswered`. Keep the original
  `Envelope` or `PreparedExtension` and reconcile or retry only with the same
  idempotency identity.

## Release Build Profile

This package sets `overflow-checks = true` in `[profile.release]`. Downstream
workspaces embedding `polisd` should set `[profile.release] overflow-checks = true`
in their root `Cargo.toml` to keep checked integer arithmetic in release builds.

## Installing the Daemon Executable

Install both the `polis` CLI and `polisd` daemon binaries from the `polis`
package:

```sh
cargo install --locked polis
```

## Links and License

- API docs: [docs.rs/polisd](https://docs.rs/polisd) | Daemon and CLI: [crates.io/crates/polis](https://crates.io/crates/polis)
- Source repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) (`MIT OR Apache-2.0`; the `AGPL-3.0-only` `polis` application lives in [LupumLabs/wolfgang](https://github.com/LupumLabs/wolfgang))
- Dual-licensed under the [MIT License](https://opensource.org/licenses/MIT) or
  the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0),
  at your option.
