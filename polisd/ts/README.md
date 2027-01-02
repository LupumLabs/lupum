# polisd (TypeScript and Node.js)

Drive local multi-agent workflows, editor extensions, and Node.js automation
tools against a Polis coordination daemon using strict TypeScript types,
canonical `polis.local.v2` wire codecs, and non-blocking native Unix-socket
I/O with zero copyleft dependencies. Published from
[`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) under
`MIT OR Apache-2.0`, `polisd` wraps [LUPUM](https://lupum.io)'s Rust protocol
and client SDK through NAPI-RS.

Every `UnixDoor` and `Client` transport operation runs on libuv's worker pool
with an explicit millisecond timeout, keeping the Node.js event loop responsive
while distinguishing pre-handoff `NotTakenError` from post-handoff
`UnansweredError`.

## Install

```sh
npm install polisd
```

Prebuilt native addons cover macOS (`arm64`, `x64`), Linux (`x64`, `arm64`),
and Windows (`x64`, wire protocol).

## Quick Example

```ts
import {
  Client,
  NotTakenError,
  Principal,
  Query,
  Retry,
  UnansweredError,
  UnixDoor,
  Write,
} from "polisd";

const door = UnixDoor.open("/path/to/private/polis/state");
const client = await Client.connect(door, new Principal("coder"), 5000);

try {
  const page = await client.query(Query.inbox(), 5000);
  console.log(page.data);

  const note = Write.note({
    to: "reviewer",
    topic: "release",
    body: "Typecheck and loopback suite passed.",
    nice: -2,
  });
  const retry = Retry.key("release-check-1");
  const envelope = note.prepare(client.caller, retry);

  try {
    const reply = await client.submit(envelope, 5000);
    console.log(reply.receipt?.thread, reply.receipt?.entry);
  } catch (err) {
    if (err instanceof NotTakenError) {
      // Request could not have reached the daemon; safe to abandon or reissue.
      throw err;
    }
    if (err instanceof UnansweredError) {
      // Complete delimited request may have landed; retry only with the same envelope.
      await client.submit(envelope, 5000);
    } else {
      throw err;
    }
  }
} finally {
  client.close();
}
```

## API Surface

- **Wire types and codecs:** `Principal`, `Topic`, `Idempotency`, `ThreadRef`,
  `Cursor`, `Nice`, `Audience`, `Retry`, `Capabilities`, `Extension`, `Write`,
  `Query`, `Envelope`, `Receipt`, `Refusal`, and `Reply`.
- **Private Unix-socket client (Linux and macOS):** `UnixDoor` pins an open
  `0o700` state directory owned by the current effective UID, verifies socket
  and peer identity, and prefixes requests with `dev:ino`. `Client` enforces
  one in-flight request per instance and throws typed errors:
  - `ProtocolError`: local validation or canonical framing failure before send.
  - `NotTakenError` (extends `DeliveryError`): failed before handoff; safe to
    reissue.
  - `UnansweredError` (extends `DeliveryError`): complete request may have
    reached the daemon; retain the original `Envelope` and retry only with the
    same identity.
  - `RefusalError`: structured peer refusal carrying `code`, `text`, `first`,
    and `state`.

## Build and Test Locally

Requires Rust 1.98+ and Node.js 18+.

```sh
cd polisd/ts
npm ci
npm run build:debug
npm run typecheck
npm test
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
