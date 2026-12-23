# wolfgang-mcp

`wolfgang-mcp` is the LUPUM information-flow firewall for Model Context Protocol servers
(`MIT OR Apache-2.0`, `#![forbid(unsafe_code)]`). It wraps one MCP server over stdio, labels
everything the server says, and refuses tool calls whose data may not flow where they are
going. It is built on the `wolves` policy kernel (spoor labels, clearances, grants) and the
`beowulf` enforcement engine (masking, injection and exploit scanning, single-use permits).

## The problem

An agent that can read untrusted content, read private data, and send data out can be steered
into exfiltrating that data: the lethal trifecta. A prompt injection in a fetched page, an
issue, or an email only needs the agent to call one outbound tool with the right argument.
Per-call allowlists cannot see that: the call is allowed; its *data* is not.

## The model: spoor

Every datum carries a **spoor**: a label with three axes.

- **Confidentiality**: `public < internal < confidential < restricted`.
- **Integrity**: `trusted` or `untrusted` (content an adversary may have authored).
- **Provenance**: the set of named sources it descends from.

Labels only rise. The session's **trail** is the join of everything revealed to the agent; the
firewall cannot see the model's context, so it assumes the model may repeat anything it read.
Every outbound message is labelled with the trail and checked against the sink's **clearance**
(highest confidentiality, lowest integrity, barred sources, local or external reach). Restricted
data never reaches an external sink. Admission is exactly the set of labels below the clearance's
ceiling, so checks compose and order does not matter; the only exception is an explicit per-tool
or per-server `"release": "elicit"` opt-in, which can approve one specific flow via a single-use
operator token without lowering the trail and without bypassing `beowulf` or the restricted
boundary.

What raises the trail:

- every result, error, prompt, resource, sampling request, and progress update the server sends,
  labelled with the tool's (or server's) declared emission;
- whatever inspection finds in it: injection or exploit text marks it untrusted, detected
  secrets, card numbers, SSNs, and emails raise confidentiality, and binary payloads or text
  past the scan limit are untrusted because they cannot be vouched for.

What does not: tool definitions and server instructions whose exact digest an operator pinned.

## Sealing

A tool whose results are `seal`ed never reveals them. The agent receives a reference such as
`spoor:5f2c9a10d4e3b871:0` and can pass it as a string argument to another tool; the firewall
substitutes the content upstream and labels that call (and, unless the operator vouches
otherwise, its result) with the sealed content's spoor. This is how an agent moves an untrusted
page into a file without the page ever entering its context. `wolfgang_unseal` reveals a
sealed result and raises the trail; `wolfgang_spoor` reports the trail and the sealed references.

## What else it enforces

- **Pinning**: tool definitions are identified by a canonical SHA-256 digest. Under
  `"pinning": "enforce"` only pinned definitions are listed. Any definition that changes within
  a session is quarantined for the rest of it (a rug pull), as are names that shadow the
  firewall's own tools, definitions with injection text under a blocking policy, and tools
  that can only run as tasks unless `server.tasks: true` is enabled. On a cache-miss `tools/call` (before any `tools/list`) or
  whenever the server emits `notifications/tools/list_changed`, the firewall proactively
  fetches `tools/list` itself (following bounded pagination, carrying sanitized protocol
  metadata, and expiring unanswered refreshes after `--stall-timeout`) and holds calls
  under a bounded deferred byte budget until the refreshed roster is verified and the shared
  ledger is synced, so pinning and quarantine never depend on the client asking.
- **Egress everywhere**: tool arguments, resource reads, prompt and completion arguments, and
  answers to server requests all pass the clearance check and beowulf (allow/deny lists, size
  limits, call budgets, scanning, secret masking). Only the permit's sanitized arguments leave.
- **Closed protocol surface**: the firewall rewrites every request id, drops unknown or late
  answers, relays only known notifications (progress without its free-text message), refuses
  MCP Tasks unless explicitly enabled via `server.tasks: true`, rebuilds `initialize` and
  `server/discover` from what it can vouch for, and refuses protocol versions it does not model.
- **Provenance-tracked MCP Tasks**: opt-in via `server.tasks: true` (default `false`, bounded by
  `limits.max_tasks`, default `64`, max `1024`). When enabled, `tools/call` accepts sanitized
  `params.task` (only optional `ttl`), server task ids are hidden behind opaque firewall-minted
  `task:<16 hex>:<n>` handles, and `tasks/get`, `tasks/result`, `tasks/cancel`, local
  `tasks/list`, and `notifications/tasks/status` enforce full spoor propagation. Sealed-tool
  tasks preserve outcome indistinguishability (reporting only coarse `working` vs `completed`,
  suppressing status notifications and progress tokens, folding hidden metadata labels into the
  sealed entry, and tainting concurrent server-initiated `elicitation/create` and
  `sampling/createMessage` callbacks with active sealed emissions).
- **Bounded and live**: pending requests, sealed results, cursors, and progress tokens are
  bounded, and one line may copy out at most 16 stored items (a count, so a refusal never
  depends on a sealed size). A line that cannot be read still settles the requests it
  evidently answered, so neither side waits forever. A peer that accepts nothing for
  `--stall-timeout` (default 30 s) while output waits ends the session; a server that stops
  reading is stopped before its pending requests are answered, so none runs after its client
  hears it failed. The server runs in a process group of its own, and stopping it stops
  everything in that group (a launcher such as `npx` and the server it starts).
- **Shared ledger & isolated ledger daemon**: wrappers in one agent session share rises
  through an append-only, hash-chained ledger (`--ledger <dir>`), or through an isolated
  `wolfgang-mcp ledger-daemon --socket <path> [--ledger <dir>]` process over a `0600` Unix
  domain socket (`--ledger-socket <path>`). The daemon holds each session's raise-only trail in
  memory (never evicting sessions), serializes socket ownership with a sidecar lock, verifies
  backing-file inode and full hash-chain prefix on every operation (catching truncation, atomic
  swaps, and in-place rewrites), and pins a unique 128-bit daemon incarnation per wrapper so a
  restarted or unreachable daemon fails closed. Each wrapper publishes its floor when it starts,
  and a rise is written before the content it covers is released; a chain break raises the trail
  to the top label.
- **Human-release elicitation**: opt-in per tool or per server (`"release": "elicit"`, default
  `"deny"`). When a tool call is denied only by per-tool spoor clearance (never `beowulf`
  guardrails and never `RestrictedBeyondBoundary`) and the client advertises form elicitation,
  the firewall sends an `elicitation/create` prompt containing only redacted metadata (tool
  name, violation ids, call spoor, canonical SHA-256 argument digest, and a single-use
  `release:<32 hex>:<n>` token derived from an independent per-process secret). Approval
  requires `action: "accept"`, `approve: true`, exact token match, unchanged session label and
  roster epoch, and a fresh `beowulf` permit; the session trail is never lowered, and the
  receipt records `"human_release"` in `vouches`.
- **Receipts**: one JSON line per decision, hash-chained, with labels and reasons but never
  content.

## Usage

```sh
wolfgang-mcp pin -- npx -y @example/mail-server                    # review descriptions, copy pins into the policy
wolfgang-mcp pin --policy mail.json -- npx -y @example/mail-server # merge fresh pins onto stdout and show drift on stderr
wolfgang-mcp check --policy mail.json
wolfgang-mcp ledger-daemon --socket ~/.wolfgang/ledger.sock --ledger ~/.wolfgang/ledgers
wolfgang-mcp run --policy mail.json --ledger-socket ~/.wolfgang/ledger.sock --receipts mail.receipts.jsonl \
  -- npx -y @example/mail-server
```

`pin` shows everything the server declared, quoted and with control and bidirectional characters
escaped so server text cannot rewrite the review, and fails rather than print a partial pin set
if a page is refused or malformed or the survey outlives `--timeout` (default 60 s). Passing
`--policy <file>` validates the existing policy first, preserves all clearances and per-tool
profiles (reporting explicitly pinned tools that are absent as removed, or unobserved when
truncated, while retaining them and any absent unpinned profiles untouched), prints a drift
summary on stderr, and emits the re-validated merged policy JSON on stdout.

In an MCP client configuration, replace the server command with the `run` invocation. Wrappers
in the same agent session share a ledger when they share `--ledger` and session: the session is
`--session`, else `$WOLFGANG_SESSION`, else (on Unix) the parent process id.

## Policy

```json
{
  "server": {
    "name": "mail",
    "emits": {"confidentiality": "confidential", "integrity": "untrusted"},
    "accepts": {"max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local"}
  },
  "sources": ["mail", "web"],
  "floor": {"confidentiality": "internal", "integrity": "trusted", "sources": []},
  "grant": {
    "principal": "agent:me",
    "capabilities": ["tool_invoke", "data_egress"],
    "max_egress_classification": "internal",
    "tool_policy": {"mode": {"mode": "allow_list", "tools": ["search", "read", "send", "resources/read"]}, "max_arg_bytes": 65536},
    "budget": {"max_tool_calls": 200}
  },
  "inspection": {"mask_sensitive": true, "mask_responses": true, "prompt_injection": "audit", "exploit_scan": "block"},
  "pinning": "enforce",
  "tools": {
    "search": {"pin": "sha256:...", "emits": {"confidentiality": "internal", "integrity": "untrusted"}},
    "read": {"pin": "sha256:...", "results": "seal"},
    "send": {
      "pin": "sha256:...",
      "accepts": {"max_confidentiality": "internal", "min_integrity": "trusted", "reach": "external", "barred_sources": ["web"]}
    }
  }
}
```

- `server.emits` and `server.accepts` label and clear all server traffic not attributed to a
  listed tool; tool profiles override them. Nothing that decides a label has a default.
- `floor` is what the session holds before any wrapped source speaks: the user's prompt,
  unwrapped tools, other servers without a ledger. Soundness is relative to the floor.
- `sources` is the closed universe of provenance names; ids follow their sorted order.
- `grant` and `inspection` are the `wolves` `PolicyGrant` and `WolfgangConfig`. Protocol
  methods that carry data (`resources/read`, `prompts/get`, `completion/complete`, and answers
  to `sampling/createMessage`, `elicitation/create`, `roots/list`) are checked under their
  method names, so an allowlist must name them.
- `echoes_arguments: false` is an operator vouch that the server neither returns nor keeps
  what a tool receives. Otherwise, once sealed content is passed to a server, everything that
  server says afterwards carries that content's label (it may have stored it); receipts record
  each use of the vouch.
- `server.tasks: true` (optional, default `false`) enables provenance-tracked MCP Tasks for
  `tools/call` (`tasks/get`, `tasks/result`, `tasks/cancel`, local `tasks/list`, and
  `notifications/tasks/status`), bounded by `limits.max_tasks` (default `64`, range `1..=1024`).
- `release: "elicit"` (optional on `server` or per tool under `tools.<name>`, default `"deny"`)
  allows eligible clearance denials to request a single-use human-release token via MCP form
  elicitation when the client supports form elicitation. Hard `beowulf` rejections and
  `RestrictedBeyondBoundary` are never eligible.

## Limits

- The firewall labels what it sees. The model's other inputs belong in `floor` or behind
  their own wrapper on the same ledger.
- Implicit flows (which tool the model chooses after reading something) are bounded only by the
  trail, as in FIDES and CaMeL.
- Injection phrases split across separate strings are scanned per string and in each tool
  definition as a whole; content still carries its declared label regardless.
- For file-only `--ledger <dir>`, the chain catches appends that do not extend what a wrapper
  verified and files cut below what it read, but cannot catch a rewrite of lines already read
  or a whole file replaced by a shorter valid one before a wrapper opens it. Use
  `wolfgang-mcp ledger-daemon --socket <path>` (in a `0700` directory outside any wrapped
  server's writable area) to close that gap with monotonic in-memory trails and backing-file
  inode/chain tracking.
- A process the server starts that leaves its process group (by `setsid`, say) escapes the
  stop; contain servers that do that with a sandbox. Group stops are Unix-only.
- Sealed tools support opt-in MCP Tasks (`server.tasks: true`), but cannot use interactive
  multi round-trip input requests (`input_required` elicitation). If the wrapped server does not
  declare the `tools` capability, clients never list tools and never see the firewall's own.
- For `"release": "elicit"`, the MCP client host must be trusted to obtain genuine human approval
  and keep the single-use release token away from automated or model responders: the firewall
  verifies the returned form and token, but cannot independently attest physical human presence.

## Other Languages & Hosted Tools

The LUPUM gateway, policy kernels, and SDKs are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi), [`wolfgang-mcp`](https://github.com/LupumLabs/lupum/tree/main/engine/wolfgang-mcp)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`)
- **TypeScript / Node.js:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/ts) (`npm install lupum`)
- **Ruby:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/rb) (`gem install lupum`)
- **Hosted Console & Docs:** [lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)

## LUPUM Ecosystem Repositories

| Repository | License | Scope |
| --- | --- | --- |
| [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Core `#![no_std]` kernels (`loup`, `lupe`, `lupo`, `loopem`, `wolves`, `beowulf`, `lupum-plugin`), `lupum` gateway & CLI, `lupi` monitor, `wolfgang-mcp` firewall, and Python/TypeScript/Ruby SDKs |
| [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0` | Agentic harness and related AGPL-3.0 execution kernels |
| [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) | Repository license | RL environments, physics/audio/domain verifiers, and related work |
| [`LupumLabs/merci`](https://github.com/LupumLabs/merci) | Repository license | CI/CD pipelines, proof/safety auditing, and verification gates |

## License

Dual-licensed under either the MIT License or the Apache License, Version 2.0, at your option.
