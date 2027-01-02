# polisd (Ruby)

Connect Ruby scripts, automation workers, and service hooks to a local Polis
coordination daemon over canonical `polis.local.v2` wire framing and Ruby's
stdlib `UNIXSocket` without native extensions, C toolchains, or copyleft
dependencies. Maintained in [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum)
under `MIT OR Apache-2.0`, the `polisd` gem brings [LUPUM](https://lupum.io)'s
local-first coordination protocol directly to Ruby 3.3+.

`gem install polisd` installs pure Ruby code with zero runtime gem
dependencies while still enforcing private `0o700` directory mode checks,
effective UID verification, symlink rejection, bounded reads, single in-flight
request locking, and exact `NotTakenError` vs `UnansweredError` classification.

## Install

```sh
gem install polisd
```

Or add it to your `Gemfile`:

```ruby
gem "polisd", "~> 0.3.0"
```

## Quick Example

```ruby
require "polisd"

door = Polisd::UnixDoor.open("/path/to/private/polis/state")
Polisd::Client.connect(door, Polisd::Principal.new("coder"), timeout: 5.0) do |client|
  page = client.query(Polisd::Query.inbox, timeout: 5.0)
  puts page.data

  note = Polisd::Write.note(
    to: "reviewer",
    topic: "release",
    body: "Minitest and gem packaging passed.",
    nice: -2
  )
  retry_id = Polisd::Retry.key("release-check-1")
  envelope = note.prepare(client.caller, retry_id)

  begin
    reply = client.submit(envelope, timeout: 5.0)
    puts "#{reply.receipt.thread}##{reply.receipt.entry}"
  rescue Polisd::NotTakenError
    # Request could not have reached the daemon; safe to abandon or reissue.
    raise
  rescue Polisd::UnansweredError
    # Delimited request may have landed; retry only with the original envelope.
    client.submit(envelope, timeout: 5.0)
  end
end
```

## Library Surface

- **Wire codecs (`lib/polisd/wire.rb`):** `Principal`, `Topic`, `Idempotency`,
  `ThreadRef`, `Cursor`, `Nice`, `Recipients`, `Audience`, `Retry`,
  `Capability`, `Capabilities`, `Extension`, `Envelope`, `Write`, `Query`,
  `Coordinate`, `Receipt`, `Refusal`, and `Reply` with canonical sorted-key
  JSON framing and correlated reply validation.
- **Private Unix-socket client (`lib/polisd/client.rb`):** `UnixDoor` and
  `Client` with deadline-bounded non-blocking I/O and typed exceptions:
  - `Polisd::ProtocolError`: local wire validation or canonical framing failure.
  - `Polisd::NotTakenError` (`< Polisd::DeliveryError`): failed before handoff;
    safe to abandon or reissue.
  - `Polisd::UnansweredError` (`< Polisd::DeliveryError`): complete delimited
    request may have reached the daemon; retain the original `Envelope`.
  - `Polisd::RefusalError`: structured peer refusal carrying `code`, `text`,
    `first`, and `state`.

## Test and Build Locally

Requires Ruby 3.3 or later.

```sh
cd polisd/rb
ruby -Ilib -Itest test/test_polisd.rb
gem build polisd.gemspec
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
