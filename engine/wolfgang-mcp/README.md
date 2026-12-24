# wolfgang-mcp

`wolfgang-mcp` is the LUPUM information-flow firewall for Model Context Protocol (MCP) servers
(`MIT OR Apache-2.0`, `#![forbid(unsafe_code)]`). It wraps an MCP server over stdio, labels
everything the server emits, and blocks tool calls whose data cannot flow to their destination.
It builds on the [`wolves`](https://crates.io/crates/wolves) policy kernel (spoor labels,
clearances, grants) and the [`beowulf`](https://crates.io/crates/beowulf) enforcement engine
(masking, injection and exploit scanning, single-use permits).

## The problem

An agent that can read untrusted content, access private data, and send data out can be steered
into exfiltrating that private data: the lethal trifecta. A prompt injection hidden in a fetched
page, an issue, or an email only needs the agent to invoke one outbound tool with the right
arguments. Per-call allowlists cannot prevent this because the tool call itself is allowed; the
*data* flowing through it is not.

## The model: spoor

Every datum carries a **spoor**, a label with three axes:

- **Confidentiality**: `public < internal < confidential < restricted`.
- **Integrity**: `trusted` or `untrusted` (content an adversary may have authored).
- **Provenance**: the set of named sources the datum descends from.

Labels are monotonic and only rise. The session's **trail** is the join of everything revealed to
the agent; because the firewall cannot inspect the model's internal context, it assumes the model
may repeat anything it has read. Every outbound message inherits the session trail and is checked
against the sink's **clearance** (maximum confidentiality, minimum integrity, barred sources, and
local or external reach). Restricted data never crosses an external boundary. A call is admitted
whenever its label falls below the clearance ceiling, so checks compose regardless of order. The
only exception is an explicit per-tool or per-server `"release": "elicit"` opt-in, which can
approve one specific flow with a single-use operator token without lowering the trail and without
bypassing `beowulf` or the `restricted` boundary.

What raises the trail:

- Every result, error, prompt, resource, sampling request, and progress update from the server,
  labeled with the tool's or server's declared emission.
- Anything content inspection detects: injection or exploit payloads mark content untrusted;
  detected secrets, card numbers, SSNs, and email addresses raise confidentiality; and binary
  payloads or text beyond the scan limit are marked untrusted because they cannot be verified.

What does not raise the trail: tool definitions and server instructions whose exact digest an
operator has pinned.

## Sealing

When a tool is configured with `"results": "seal"`, the firewall never reveals its output to the
model. Instead, the agent receives an opaque reference such as `spoor:5f2c9a10d4e3b871:0` and can
pass it as a string argument to another tool. The firewall substitutes the content upstream and
labels that call (and, unless the operator explicitly vouches otherwise, its result) with the
sealed content's spoor. This lets an agent move an untrusted page into a file without the page
ever entering the model's context. `wolfgang_unseal` reveals a sealed result and raises the trail;
`wolfgang_spoor` reports the current trail and active sealed references.

## What else it enforces

- **Pinning**: Tool definitions are identified by a canonical SHA-256 digest. Under
  `"pinning": "enforce"`, only pinned definitions are exposed. Any definition that changes
  mid-session is quarantined for the remainder of the session (preventing rug pulls), along with
  names that shadow the firewall's built-in tools, definitions containing injection text under a
  blocking policy, and task-only tools unless `server.tasks: true` is enabled. On a cache-miss
  `tools/call` (before any `tools/list`) or whenever the server emits
  `notifications/tools/list_changed`, the firewall proactively fetches `tools/list` itself
  (following bounded pagination, carrying sanitized protocol metadata, and expiring unanswered
  refreshes after `--stall-timeout`) and queues calls within a bounded deferred byte budget until
  the refreshed roster is verified and the shared ledger is synced. Pinning and quarantine never
  depend on the client requesting a refresh.
- **Egress everywhere**: Tool arguments, resource reads, prompt and completion arguments, and
  responses to server-initiated requests all pass through clearance checks and `beowulf`
  (allow/deny lists, size limits, call budgets, scanning, and secret masking). Only the permit's
  sanitized arguments leave the firewall.
- **Closed protocol surface**: The firewall rewrites every request ID, drops unknown or late
  responses, relays only recognized notifications (stripping free-text messages from progress
  updates), refuses MCP Tasks unless `server.tasks: true` is set, rebuilds `initialize` and
  `server/discover` from verified state, and rejects unmodeled protocol versions.
- **Provenance-tracked MCP Tasks**: Opt-in via `server.tasks: true` (default `false`, bounded by
  `limits.max_tasks`, default `64`, max `1024`). When enabled, `tools/call` accepts a sanitized
  `params.task` (only optional `ttl`), server task IDs are hidden behind opaque firewall-minted
  `task:<16 hex>:<n>` handles, and `tasks/get`, `tasks/result`, `tasks/cancel`, local
  `tasks/list`, and `notifications/tasks/status` enforce full spoor propagation. Sealed-tool tasks
  preserve outcome indistinguishability by reporting only coarse `working` vs `completed` status,
  suppressing status notifications and progress tokens, folding hidden metadata labels into the
  sealed entry, and tainting concurrent server-initiated `elicitation/create` and
  `sampling/createMessage` callbacks with active sealed emissions.
- **Bounded and live**: Pending requests, sealed results, cursors, and progress tokens are all
  bounded, and a single line may expand at most 16 stored items (a count limit, so refusals never
  leak sealed payload sizes). An unreadable line still settles any requests it appears to answer,
  so neither side blocks indefinitely. If a peer stops accepting output for `--stall-timeout`
  (default 30 s), the session ends; if a server stops reading, it is terminated before its pending
  requests are settled so nothing runs after the client is notified of the failure. The server runs
  in its own process group, so stopping it terminates the entire group (for example, a launcher
  such as `npx` together with the server it spawns).
- **Shared ledger & isolated ledger daemon**: Wrappers in one agent session share trail increases
  through an append-only, hash-chained ledger (`--ledger <dir>`), or through an isolated
  `wolfgang-mcp ledger-daemon --socket <path> [--ledger <dir>]` process over a `0600` Unix domain
  socket (`--ledger-socket <path>`). The daemon holds each session's raise-only trail in memory
  (never evicting sessions), serializes socket ownership with a sidecar lock, verifies the backing
  file's inode and full hash-chain prefix on every operation (catching truncation, atomic swaps,
  and in-place rewrites), and pins a unique 128-bit daemon incarnation per wrapper so a restarted
  or unreachable daemon fails closed. Each wrapper publishes its floor on startup, and every rise
  is written before the content it covers is released; a chain break raises the trail to the top
  label.
- **Human-release elicitation**: Opt-in per tool or per server (`"release": "elicit"`, default
  `"deny"`). When a tool call is denied solely by per-tool spoor clearance (never `beowulf`
  guardrails and never `RestrictedBeyondBoundary`) and the client advertises form elicitation,
  the firewall sends an `elicitation/create` prompt containing only redacted metadata (tool name,
  violation IDs, call spoor, canonical SHA-256 argument digest, and a single-use
  `release:<32 hex>:<n>` token derived from an independent per-process secret). Approval requires
  `action: "accept"`, `approve: true`, an exact token match, an unchanged session label and roster
  epoch, and a fresh `beowulf` permit. The session trail is never lowered, and the receipt records
  `"human_release"` in `vouches`.
- **Receipts**: One hash-chained JSON line per decision, recording labels and reasons without ever
  logging raw content.

## Install

```sh
cargo install wolfgang-mcp
```

Prebuilt binaries are available in the release archives at
[lupum.io/downloads](https://lupum.io/downloads/).

## Usage

Save the [policy below](#policy) as `mail.json` and adapt it to your server. It starts without
pins: `pin` prints the discovered tools to stderr for review and writes the policy with their
computed pins to stdout. Running with that pinned policy accepts those tool definitions and server
instructions as trusted, so review the stderr output before proceeding. Replace
`npx -y @example/mail-server` with your server's command.

```sh
wolfgang-mcp check --policy mail.json
wolfgang-mcp pin --policy mail.json -- npx -y @example/mail-server > mail.pinned.json
# read the review on stderr before proceeding
wolfgang-mcp run --policy mail.pinned.json --receipts mail.receipts.jsonl -- npx -y @example/mail-server
```

To share one trail across multiple wrappers in an agent session, keep a ledger daemon running and
pass every wrapper the same `--ledger-socket` and `--session`. Different session names maintain
independent trails, so use a fresh name for each agent session.

```sh
# in its own terminal
mkdir -p -m 700 ~/.wolfgang
wolfgang-mcp ledger-daemon --socket ~/.wolfgang/ledger.sock --ledger ~/.wolfgang/ledgers

wolfgang-mcp run --policy mail.pinned.json --ledger-socket ~/.wolfgang/ledger.sock \
  --session agent-run-1 --receipts mail.receipts.jsonl -- npx -y @example/mail-server
```

After updating a server, re-run `pin --policy mail.pinned.json` and redirect stdout to a new file.
It reports which definitions drifted on stderr and writes the updated pins to stdout for the same
review workflow. Without `--policy`, `pin` outputs only the pin map.

`pin` displays everything the server declares, quoted with control and bidirectional characters
escaped so server text cannot spoof the review output. It fails instead of emitting a partial pin
set if any page is refused or malformed, or if the survey exceeds `--timeout` (default 60 s).
Passing `--policy <file>` validates the existing policy first, preserves all clearances and
per-tool profiles (reporting absent explicitly pinned tools as removed, or unobserved when
truncated, while retaining them and any absent unpinned profiles untouched), prints a drift summary
to stderr, and emits the re-validated merged policy JSON on stdout.

In an MCP client configuration, replace the server command with the `run` invocation. Wrappers in
the same agent session share a ledger when given the same directory or socket and session name.
Session resolution checks `--session`, then `$WOLFGANG_SESSION`, and finally the parent process ID
on Unix.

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
    "search": {"emits": {"confidentiality": "internal", "integrity": "untrusted"}},
    "read": {"results": "seal"},
    "send": {
      "accepts": {"max_confidentiality": "internal", "min_integrity": "trusted", "reach": "external", "barred_sources": ["web"]}
    }
  }
}
```

- `tools.<name>.pin` holds the digest populated by `pin --policy`. Under `"pinning": "enforce"`, a
  tool without a matching pin is neither listed nor callable.
- `server.emits` and `server.accepts` label and clear all server traffic not attributed to a listed
  tool; per-tool profiles override them. Nothing that determines a label has an implicit default.
- `floor` represents what the session already holds before any wrapped source speaks: the user's
  prompt, unwrapped tools, or other servers outside the ledger. Soundness is relative to this floor.
- `sources` is the closed universe of provenance names; IDs follow their sorted order.
- `grant` and `inspection` correspond to `wolves::PolicyGrant` and `wolves::WolfgangConfig`.
  Protocol methods that carry data (`resources/read`, `prompts/get`, `completion/complete`, and
  answers to `sampling/createMessage`, `elicitation/create`, `roots/list`) are evaluated under
  their method names, so an allowlist must include them.
- `echoes_arguments: false` is an operator assertion that the server neither returns nor retains
  what a tool receives. Without it, once sealed content is sent to a server, everything that server
  subsequently emits inherits that content's label because the server may have stored it; receipts
  record every use of this vouch.
- `server.tasks: true` (optional, default `false`) enables provenance-tracked MCP Tasks for
  `tools/call` (`tasks/get`, `tasks/result`, `tasks/cancel`, local `tasks/list`, and
  `notifications/tasks/status`), bounded by `limits.max_tasks` (default `64`, range `1..=1024`).
- `release: "elicit"` (optional on `server` or per tool under `tools.<name>`, default `"deny"`)
  allows eligible clearance denials to request a single-use human-release token via MCP form
  elicitation when the client supports it. Hard `beowulf` rejections and `RestrictedBeyondBoundary`
  are never eligible.

## Verifying receipts

Each line of a receipt log is `{"chain": "sha256:<hex>", "receipt": {...}}`, where `chain` is the
SHA-256 of the previous line's 32 digest bytes (all zeros for the first line) followed by `receipt`
serialized as compact JSON with sorted keys. Appending only checks the tail of the log, so edits
earlier in the file go unnoticed until you verify the whole file:

```python
import hashlib, json, sys

head = bytes(32)
with open(sys.argv[1], "rb") as log:
    for number, line in enumerate(log, 1):
        if not line.endswith(b"\n"):
            sys.exit(f"line {number} was cut off mid-write")
        record = json.loads(line)
        receipt = json.dumps(record["receipt"], sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        head = hashlib.sha256(head + receipt.encode()).digest()
        if record["chain"] != "sha256:" + head.hex():
            sys.exit(f"broken at line {number}")
print("ok, ends at sha256:" + head.hex())
```

The hash chain is unkeyed, so it cannot detect records truncated from the end or an entire log
rewritten from scratch. Record the final `chain` digest externally to catch those.

## Fuzzing

In the repository, `fuzz/` holds libFuzzer targets. Each asserts properties, not just the
absence of panics: agreement with serde_json, canonical round trips, exact refusal reasons, and
verdicts predicted by a model of the input. The crate is its own workspace, so `libfuzzer-sys`
never enters this crate's dependency graph. Targets reach private parsers through
`fuzz_harness`, which exists only under the `--cfg fuzzing` that cargo-fuzz sets, and in this
crate's tests. There, `cargo test` replays `fuzz/regressions/` through the same checks on stable
Rust: inputs that failed before a fix (`fixed-*`, `past-*`), that catch a planted bug
(`catch-*`), or that reach the most code (`cover-*`).

```sh
cd engine/wolfgang-mcp/fuzz
cargo +nightly fuzz run strict_bytes -- -max_len=4096
```

## Limits

- The firewall can only label traffic it observes. Other inputs to the model belong in `floor` or
  behind their own wrapper on the same ledger.
- Implicit flows (which tool the model chooses to call after reading sensitive content) are bounded
  only by the trail, as in FIDES and CaMeL.
- Injection phrases split across separate strings are scanned per string and across each tool
  definition as a whole; content still carries its declared label regardless.
- For file-only `--ledger <dir>`, the hash chain catches appends that do not extend what a wrapper
  verified and files truncated below what it already read, but it cannot detect an in-place rewrite
  of previously read lines or a whole file swapped for a shorter valid one before a wrapper opens
  it. Run `wolfgang-mcp ledger-daemon --socket <path>` (in a `0700` directory outside any wrapped
  server's writable area) to close that gap with monotonic in-memory trails and backing-file inode
  and chain tracking.
- A child process that leaves its process group (for example via `setsid`) escapes group
  termination; contain servers that do so inside a sandbox. Process-group termination is Unix-only.
- Sealed tools support opt-in MCP Tasks (`server.tasks: true`), but cannot use interactive
  multi-round-trip input requests (`input_required` elicitation). If the wrapped server does not
  declare the `tools` capability, clients never list tools and will not see the firewall's built-in
  tools.
- For `"release": "elicit"`, the MCP client host must be trusted to obtain genuine human approval
  and keep the single-use release token away from automated or model responders: the firewall
  verifies the returned form and token, but cannot independently attest physical human presence.

## Documentation & Ecosystem

Full documentation, the interactive console, and prebuilt binaries are hosted at
[lupum.io](https://lupum.io):

- **Docs & Console:** [lupum.io/docs](https://lupum.io/docs/) | [lupum.io/console](https://lupum.io/console/) | [lupum.io/downloads](https://lupum.io/downloads/)
- **Source & Issue Tracker:** [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum)
- **Related Crates:** [`wolfgang-mcp-http`](https://crates.io/crates/wolfgang-mcp-http) (Streamable HTTP/SSE proxy), [`wolves`](https://crates.io/crates/wolves), [`beowulf`](https://crates.io/crates/beowulf), [`lupum`](https://crates.io/crates/lupum)
- **SDKs:** Python (`pip install lupum`), TypeScript/Node.js (`npm install lupum`), Ruby (`gem install lupum`)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
