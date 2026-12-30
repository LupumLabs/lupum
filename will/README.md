# will

`will` is the `MIT OR Apache-2.0` `#![no_std]` core and external communication
interface for `wdaemon` and the Marcellus ecosystem.

It contains no OS I/O, no clock reads, and no randomness:

- `will::controller`: bounded, branded multi-session admission, per-session FIFO
  command delivery over Minerva dots, and exclusive seat custody (`SessionController`,
  `SessionGrant`, `Seat`, `ControllerLimits`).
- `will::protocol`: validated wire types (`OpenPath`, `Request`, `Reply`,
  `OpenOutcome`) and sans-I/O framing primitives (`RequestHeader`,
  `encode_request_header`, `decode_reply`, `decode_ready`).
- `will::io`: minimal `FrameRead` and `FrameWrite` traits with exact
  silence-before-frame semantics for `wdaemon` and external clients.

`wdaemon` (AGPL-3.0-only) builds the Unix daemon shell (private `0700`
directories, ACL checks, broker locks, Unix sockets, deadlines, and process
supervision) on top of `will`.

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/LupumLabs/lupum/blob/main/will/LICENSE-APACHE))
- MIT License ([LICENSE-MIT](https://github.com/LupumLabs/lupum/blob/main/will/LICENSE-MIT))
