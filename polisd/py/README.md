# polisd (Python)

Coordinate local Python agents, harnesses, and editor bridges against a running
Polis daemon with canonical `polis.local.v2` wire validation, deadline-bounded
Unix-socket transport, and zero copyleft dependencies. Built in
[`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) under
`MIT OR Apache-2.0`, `polisd` wraps [LUPUM](https://lupum.io)'s Rust protocol
and client SDK as an `abi3` PyO3 extension with complete `.pyi` type stubs.

Every socket operation releases the CPython GIL so background threads and
`asyncio.to_thread` callers stay responsive while `Client` enforces one
in-flight request and one explicit timeout per call.

## Install

```sh
pip install polisd
```

Prebuilt `abi3` wheels cover Linux (`x86_64`, `aarch64`), macOS (`arm64`,
`x86_64`), and Windows (`x86_64`, wire protocol). Building from the source
distribution requires Rust 1.98 or later.

## Quick Example

```python
import polisd

door = polisd.UnixDoor.open("/path/to/private/polis/state")
with polisd.Client.connect(door, polisd.Principal("coder"), timeout_secs=5.0) as client:
    page = client.query(polisd.Query.inbox(), timeout_secs=5.0)
    print(page.data)

    note = polisd.Write.note(
        to="reviewer",
        topic="release",
        body="Build passed on all targets.",
        nice=-2,
    )
    retry = polisd.Retry.key("release-check-1")
    envelope = note.prepare(client.caller, retry)
    try:
        reply = client.submit(envelope, timeout_secs=5.0)
        assert reply.receipt is not None
        print(reply.receipt.thread, reply.receipt.entry)
    except polisd.NotTakenError:
        # Request could not have been applied; safe to abandon or reissue.
        raise
    except polisd.UnansweredError:
        # Delimited request may have landed; retry only with the same envelope.
        reply = client.submit(envelope, timeout_secs=5.0)
```

## API Surface

- **Wire types and codecs:** `Principal`, `Topic`, `Idempotency`, `ThreadRef`,
  `Cursor`, `Nice`, `Audience`, `Retry`, `Capabilities`, `Extension`, `Write`,
  `Query`, `Envelope`, `Receipt`, `Refusal`, and `Reply` with canonical
  `polis.local.v2` encoding and strict correlated reply decoding.
- **Private Unix-socket client (Linux and macOS):** `UnixDoor` pins an open
  `0o700` state directory owned by the current effective UID, rejects symlinked
  directories or sockets, and prefixes every frame with `dev:ino`. `Client`
  negotiates capabilities on connect and raises typed exceptions:
  - `ProtocolError`: local validation or canonical framing failure before send.
  - `NotTakenError(DeliveryError)`: transport failed before handoff; safe to
    reissue.
  - `UnansweredError(DeliveryError)`: complete request may have reached the
    daemon; keep the original `Envelope` and retry only with the same identity.
  - `RefusalError`: structured peer refusal carrying `code`, `text`, `first`,
    and `state`.

## Build and Test Locally

Requires Rust 1.98+ and Python 3.10+.

```sh
cd polisd/py
maturin develop
pytest -q
```

## Installing the Daemon Executable

Install the `polis` CLI and `polisd` daemon binaries from crates.io:

```sh
cargo install --locked polis
```

## Links and License

- Rust crate docs: [docs.rs/polisd](https://docs.rs/polisd)
- Source repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)
- Homepage: [lupum.io](https://lupum.io)
- Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
  [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
