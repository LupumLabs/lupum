# Changelog

All notable changes to the LUPUM engine crates, CLIs, MCP firewalls, and language SDKs
are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this
project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html) (pre-1.0:
minor releases may refine unstable contracts when noted below).

## [Unreleased]

### Security

- **`beowulf`: secrets in shortened diagnostics.** `bound_redacted_diagnostic`, which the gateway
  uses for error messages, could show a card with a tab or a line break in place of a space, and the
  start of a key, token or card that its scan limit had cut short. Neither is shown now. Text beyond
  the scan limit is cut at the last character that no secret can go on after, so a long text without
  one, such as a page of digits, is not shown at all. A CRLF becomes one space and not two.

### Fixed

- **The `ethos` journal after a crash:** a gateway stopped while writing it refused to start until
  the file was trimmed by hand. It now moves the unfinished last record to a `.torn-1` file beside
  the journal, or the next free number, and logs where it is. It does so only if that is how a
  record begins that the gateway could have written next. It checks the number, holds every field to
  the rules it writes by, and computes the digests again. Any other end still stops the start and
  leaves the file alone. So does an unfinished record in a file that is read-only or may only be
  appended to, any in a folder that cannot be synced, any in a Windows build, and any in a `plethos`
  or `polis` journal, as before.
- A crash that cost the journal only its last newline no longer joins the next record to the last
  one.
- A write that fails partway, as on a full disk, is taken back instead of damaging the next record.
  If it cannot be taken back, the journal takes no more records until a restart.
- An `ethos` deed that could not be written no longer uses up a number.
- `lupum eval` logs warnings and errors to standard error when it evaluates locally. Before, nothing
  showed them.

### Changed

- Before it adds an `ethos` record, the gateway checks that the journal still has the length and the
  last 64 KiB it left there. If not, or if the file is gone or was replaced, it refuses the record
  and every later one until a restart. Before, it wrote on and the next start could fail. What comes
  before those 64 KiB is checked only at the next start, as before. A journal that is still empty
  may be removed or replaced.
- An `ethos` journal that is a link to a missing file stops the start, because the drive it leads to
  may not be connected. Before, the gateway started with an empty journal. To begin one there,
  create an empty file first.
- The folders that lead to an `ethos` journal are synced, so that a power cut cannot take the journal
  with them. The gateway cannot sync a folder that it may not list. If it may not create anything in
  that folder either, it only logs a warning. If it may, this stops the start when the folder holds the
  journal's folder, and leaves the journal readable but without new records when it is the journal's
  own. When it is further up, it only logs a warning. Windows and some file systems cannot sync
  folders at all. There, and after a warning, a power cut could still lose a journal that was made or
  moved shortly before.
- An `ethos` journal that is not a regular file, such as a pipe or `/dev/null`, stops the start.
- The gateway locks an `ethos` journal while it reads or writes it. If another process holds the
  lock, a start or a write fails at once. On a file system that has no locks, the journal does not
  work. Older versions do not lock, so stop any that use the same journal first. On Windows, nothing
  can rename, replace or remove a journal that has records while the gateway runs.
- An `ethos` journal takes a deed only with up to 64 findings, the gateway's own among them, each with
  up to 2,500 characters of detail. Longer deeds that are already in one still open, if none takes
  more than 32 MiB. No request to `lupum serve` could bring one that does, as its configuration
  limits a body to 16 MiB. A Rust program could, if it uses the ledger by itself or starts a gateway
  with a larger `max_http_body_bytes`.
- Every `ethos` record that the journal refuses is logged as an error, including automatic audits.

### Added

- [`anna`](https://crates.io/crates/anna), a `no_std` crate without dependencies that reads bounded
  lines and tells a log's crash-torn end from damage.
- **Lean proofs for `wolves::spoor`** in `proofs/MinervaExtract/WolvesSpoor`: 8 theorems about
  the model extracted from the Rust source. A trail records the least upper bound of its floor
  and everything it observed, a chain of attenuations admits only what every link admits, and
  `Restricted` data is refused by every external clearance. A test binds the source to the
  extraction.

## [0.1.3] - 2026-12-22

A security and governance patch release. It fixes masking, MCP firewall, and gateway faults
that fuzzing and review found, and adds an anti-spiral, campaign-governed auto mode to the
kernels. Upgrading is recommended for anyone who runs the gateway or either `wolfgang-mcp`
firewall, or relies on `beowulf` or Ruby gem masking. No published API was removed or changed.

### Security

- **`beowulf` and the Ruby gem: card numbers beside other digits.** A card next to other
  numbers, such as `4111 1111 1111 1111 2027`, could be left visible. A card written whole,
  in fours, or as 4-6-5 is now masked when spaces or hyphens separate it from the digits
  beside it. A card is 13 to 19 digits that pass the Luhn check and start as a card network's
  numbers do. The gem also masks any other number that passes the check when it stands alone.
- **`beowulf`: card numbers at the end of a sentence.** A card followed by a full stop was
  left visible. A point now counts as part of a number only between two digits. A card
  glued to a letter or digit, or followed by a decimal part, is still read as another token.
- **`beowulf`: newer Mastercard numbers.** Mastercards that start with 2221 to 2720 were never
  masked. They are now.
- **`beowulf`: tokens at the end of a sentence.** A full stop after a JWT no longer keeps it
  from being recognized. A JWT still needs three parts of at least 10 characters, the first two
  starting with `eyJ`.
- **`beowulf`: more keys.** Stripe secret and restricted keys (`sk_live_`, `sk_test_`,
  `rk_live_`, `rk_test_`) and GitHub refresh tokens (`ghr_`) are now recognized, from 20
  and 24 characters. A `~` no longer ends a bearer token, which still needs at least 16
  characters after `Bearer`.
- **`beowulf`: matches created by masking.** Masked text is scanned again until nothing
  more is found, so a key glued to a masked block no longer survives. Text that has not
  settled after eight rescans is masked whole. Overlapping matches are masked as one span of
  the most sensitive kind.
- **Ruby gem: overlapping matches.** Keys, SSNs, cards, and emails were masked one kind after
  another, so a key or an SSN could cut a card or an email short:
  `123-45-4111-1111-1111-1111` kept twelve digits of the card. Every kind is now found in the
  original text before any is masked, and overlapping matches share one mask.
- **Ruby gem: unfinished private keys.** A PEM private key with no end marker is now masked to
  the end of the text, as `beowulf` does.
- **Ruby gem: slow scans.** Text full of private key openings, or of JWT openings such as
  `-eyJ`, took time that grew with the square of its length. Both are now scanned in linear
  time.
- **`wolfgang-mcp`: number admission.** Numbers are bounded by their canonical exponent
  rather than their spelling, so equal values are admitted or refused alike, and a nonzero
  number whose exponent most readers cannot parse is refused.
- **`wolfgang-mcp`: cards inside numbers.** A card number in any digit run of a JSON
  number, including its fraction or exponent, now labels the value that carries it.
- **`wolfgang-mcp` and `wolfgang-mcp-http`: invisible text in tool reviews.** Every
  character that Unicode treats as ignorable, and every bidirectional control, is escaped
  when server text is printed for review, so a tool description cannot hide or reorder
  what the reviewer sees.
- **`wolfgang-mcp` and `wolfgang-mcp-http`: receipt repair.** An unterminated tail is cut
  from the end of a log only when a verified record precedes it and its bytes have the form
  of a receipt record cut off mid-write. The tail's own chain value is not checked. A log
  that ends in anything else is refused and left as it is.

### Fixed

- **`lupum`: a failed start no longer disables a running gateway.** `lupum` and `lupum proxy`
  opened the data folder before they took the port. A second start on a busy port failed, but
  had already taken the folder over, and the first gateway refused new turns until it was
  restarted. The port now comes first.
- **Ruby gem: loads under Bundler on Ruby 3.4 and later.** `require "lupum"` failed unless the
  Gemfile named `csv`. Only `Lupum::Tabular` needs it now, and says so when it is missing.
- **Ruby gem: `Client#inspect` hides the bearer token.** It shows the gateway's host alone.
- **Policy denials say why.** Plugin and `beowulf` denials list each violated rule, within
  1 KiB, and name missing capabilities instead of counting them. Error codes and types are
  unchanged.
- **READMEs.** The examples for `lupum` campaigns, `lupe`, `lupo`, `lupum-plugin`,
  `wolfgang-mcp`, and `wolfgang-mcp-http` work as written. The firewall READMEs explain how to
  verify a receipt log and when to mark a remote server `external`. The Python and npm READMEs
  say which platforms have prebuilt packages.

### Added

- **`loup::campaign`** (feature `campaign`): a `#![no_std]` governance state machine for
  long-running producer campaigns. It bounds stalled turns, unreviewed work, and turn size,
  latches escalations until an owner acts, and separates producer, adjudicator, and owner
  roles. Its enums and the `CampaignLimits` and `CampaignState` structs are
  `#[non_exhaustive]`: match with a wildcard arm, and build the structs with `strict_research`
  or `new`, then assign fields.
- **`loopem::GovernedAutoKernel`**: an auto mode in which `loup::campaign` authorises
  every turn before dispatch. The next turn, completion, and release wait until its outcome
  is recorded. The existing `AutopilotKernel` is unchanged.
- **Lean proofs for `loup::campaign`** in `proofs/MinervaExtract/LoupCampaign`: 19 theorems
  about the model extracted from the Rust source, including a bound on consecutive
  non-advancing turns. A test binds the source to the extraction.
- **Governed auto mode in `lupum`.** A program that embeds the gateway can open a campaign for
  a session with `ServicePipeline::open_campaign`. Every auto mode run of that session is then
  held to its ceilings, `signal_campaign` can stop one early, and `run_governed_auto` reports
  on the run and the campaign together. A campaign also lowers each reply cap to
  `max_turn_loc` tokens. `POST /v1/autopilot/runs` accepts `campaign_limits`, which can only
  tighten them, and the run, resume, and reconcile responses gain an optional `campaign`. Its
  `phase`, `escalation`, and `refusal`, and a `halted:campaign:<tag>` status, are stable
  snake_case tags such as `stall_turns_exceeded`. Later releases may add tags, so accept ones
  you do not know. `halt_detail` has the numbers. Campaigns live in memory and are lost on
  restart. The stock `lupum` binary opens none, so there `campaign_limits` is refused with
  `400`.
- **`lupum`: open access warning.** `lupum` and `lupum proxy` warn on stderr when they listen
  beyond loopback with no token required. They still start.
- **`lupi --version`**, also `-V`. Its errors are readable text instead of debug output, and
  `--help` lists the environment variables and the default URL. Exit codes are unchanged.
- **`wolfgang-mcp --version`**, also `-V` and `version`. `--help` works after each command, and
  `pin` says when a server may have closed before answering.
- **`lupe` and `lupo` re-export `hce` and `loup`**, so either works as the only dependency.

### Behaviour to check when upgrading

- In the Ruby gem, `original_len` counts the masked token alone: no `Bearer ` before it and no
  separator after a card. `redactions` are listed in text order.
- An oddly grouped card (in pairs, fives, or 8-8) is masked when it stands alone, but may
  stay visible when other digit groups adjoin it. `0.1.2` masked some of these and missed
  others.
- Rows of four-digit numbers separated by single spaces can hold a chance match for a card and
  be masked in part.
- `beowulf` no longer reads a key prefix inside a name as a key when the name starts the text,
  so `ask_live_support_agent` stays as it is.
- Secrets that directly follow an escape such as `\n` in raw JSON text may stay visible, as in
  `0.1.2`. Decode the text first, as the tool-call and JSON checks of `beowulf` do.
- `wolfgang-mcp` and `wolfgang-mcp-http` refuse a few extreme numbers and foreign receipt
  tails that `0.1.2` accepted.

### Notes

- Prebuilt programs and native packages no longer contain folder paths from the machine that
  built them.
- The Ruby gem recognizes fewer secrets than `beowulf`. It does not mask Stripe or Google
  keys, GitHub tokens other than `ghp_` and `gho_`, Slack `xoxa-` tokens, or AWS `ASIA` key
  ids, and it reads a bearer token only after `Bearer` in that spelling.
- The plugin ABI stays `lupum:capability/plugin@0.1.2`, so existing plugins keep working.
- Governance roles are arguments that the kernels take at their word. A host must
  authenticate reviewers and owners before passing them.

## [0.1.2] - 2026-12-20

LUPUM `v0.1.2` establishes deterministic information-flow security (`wolves::spoor`),
standalone stdio and Streamable HTTP MCP firewalls (`wolfgang-mcp` and
`wolfgang-mcp-http`), a `#![no_std]` `MIT OR Apache-2.0` capability-gated plugin
boundary (`lupum-plugin`), zero-config `lupum proxy` and CI-grade `lupum eval` CLIs,
shared `wolves::spoor` and observability support across the Rust, Python, TypeScript,
and Ruby SDKs, and a prerendered Leptos 0.8 hosted console at
[lupum.io/console](https://lupum.io/console/).

### Highlights

#### 1. Deterministic Information-Flow Control (`wolves::spoor` and `beowulf`)

- Extracted the `#![no_std]` `wolves` policy kernel (`engine/wolves`) for capability
  grants, data classification egress rules, tool policies, and budgets.
- Added `wolves::spoor`: monotonic `Confidentiality x Integrity x SourceSet` labels,
  provider/tool `Clearance` ceilings, raise-only `Trail` tracking, fail-closed
  `check_egress`, and structured `FlowDenial` diagnostics.
- Extracted the `#![no_std]` `beowulf` enforcement engine (`engine/beowulf`) for
  policy evaluation, credential/PII masking, and prompt-injection and exploit scanning
  over `wolves`.
- Enforced `wolves::spoor` trust boundaries end-to-end across `/v1/messages`,
  `/v1/chat/completions`, `/v1/rollouts`, `/v1/autopilot/runs`, `/v1/agents/run`,
  `/v1/evals/run`, `/v1/mcp`, and `/v1/plugins/{plugin_id}/invoke`.
- Added suite-level and per-case `spoor_floor` enforcement with `O(cases + routes)`
  exact-target preflight and single-target pinned routing policies in `/v1/evals/run`,
  plus cryptographic binding of `spoor_trail` and `spoor_rises` into
  `EvalSuiteReport` SHA-256 digests.
- Persisted committed episode spoor provenance in `lupum.episode.v1` WAL records and
  added live `spoor_flow_denied` SSE telemetry on `GET /v1/stream`.

#### 2. MCP Security Firewalls (`wolfgang-mcp` and `wolfgang-mcp-http`)

- Added `wolfgang-mcp` (`engine/wolfgang-mcp`), a std-only, `#![forbid(unsafe_code)]`
  stdio firewall for MCP servers with strict JSON-RPC framing, canonical digests,
  spoor labeling, fail-closed egress checks, sealed-den opaque handles, and signed
  receipts.
- Added tool-definition pinning (`wolfgang-mcp pin --policy` merge and drift reports),
  proactive `tools/list` refresh on `notifications/tools/list_changed` and cache miss,
  provenance-tracked MCP Tasks and sealed-tool task support, and single-use
  human-release elicitation for flow denials.
- Added an isolated Unix-socket `ledger-daemon` and `--ledger-socket` client to share
  monotonic spoor labels across sibling MCP wrappers without trusting server
  processes with direct ledger file writes.
- Added `wolfgang-mcp-http` (`engine/wolfgang-mcp-http`), reusing the sans-I/O
  Streamable HTTP/SSE transport codec and session driver for remote MCP servers with
  redirect-free HTTPS, tool pinning, and write-before-reveal ledger commits.

#### 3. Capability-Gated Plugins, Zero-Config CLIs, and Multi-Language SDKs

- Added `lupum-plugin` (`engine/lupum-plugin`), a `#![no_std]` `MIT OR Apache-2.0`
  capability-gated plugin boundary with manifest validation, RAII settlement, and a
  two-phase registry wired into `ServicePipeline`, `LupumBuilder`, `GET /v1/plugins`,
  and `POST /v1/plugins/{plugin_id}/invoke`.
- Added `lupum proxy` (zero-config local multi-provider gateway auto-detecting
  `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, and `GEMINI_API_KEY`, with Wolfgang enabled
  by default; `--local` adds deterministic local routes alongside any detected
  providers, and starts with local routes alone when none of those three keys are set)
  and `lupum eval` (CI-grade multi-route RLVR benchmark runner with
  `--spoor-confidentiality`, `--spoor-integrity`, `--spoor-source`,
  `--min-pass-rate-bps`, and table, Markdown, or JSON output).
- Modularized provider adapters, verifier crates, `FilePartitionStorage` WAL codecs,
  and `ServicePipeline` (`autopilot`, `policy`, `agent`, `telemetry`) across
  `engine/host`.
- Expanded the gateway OpenAPI 3.1 surface to **111 unique paths / 116 operations**
  and **20 baseline live checks** (21 when inactive targets are present) on
  `GET /v1/diagnostics/network`, with `If-Match` /
  `X-Lupum-Policy-Etag` optimistic concurrency and autopilot billing reconciliation
  (`/v1/autopilot/runs/{session}/{cancel,reconcile,resume}`).
- Extended all four language SDKs with shared `wolves::spoor` flow control, structured
  flow-denial errors, and live observability:
  - **Rust (`lupum`, `lupi`)**: `EvalBuilder::{spoor_floor, case_with_spoor}`,
    `ServicePipeline::{get,list,query}_episodes_with_spoor`, and `lupi` terminal
    monitor spoor columns and live flow-denial alerts.
  - **Python (`pip install lupum`)**: in-process `Gateway` with `spoor_floor` across
    chat, rollouts, autopilot, agents, and evals, structured `SpoorFlowDeniedError`,
    committed episode provenance, plugin listing/invocation, and `mypy --strict`
    typing stubs.
  - **TypeScript / Node.js (`npm install lupum`)**: native N-API bindings with
    `isSpoorFlowDeniedError`, in-process plugin registration and lifecycle management
    (`registerPlugin`, `unregisterPlugin`, `clearPlugins`, `invokePlugin`), mutation
    receipts, and eval/episode spoor provenance.
  - **Ruby (`gem install lupum`)**: zero-dependency HTTP client with `Client#metrics`,
    `Client#log`, bounded stdlib `Client#stream_events` (`SseParser` with strict
    byte bounds and `max_retries = 0`), `SpoorFlowDeniedError`, gateway plugin
    listing/invocation (`plugins`, `invoke_plugin`), and offline
    cybersecurity/SBOM/ETL/BM25/SLO tools.

#### 4. Prerendered Lazy-Hydrated Hosted Console (`lupum.io/console/`)

- Replaced the legacy single-file JS console with a prerendered, deferred
  intent/idle-hydrated Leptos 0.8 WASM islands application (`lupum-landing/console-app`)
  shipping zero render-blocking scripts, interactive `wolves::spoor` floor controls,
  live flow-denial banners, atomic hashed asset deployment, and real headless Chrome
  E2E verification.

### Quickstart: Stop the "Lethal Trifecta" in 15 Seconds

```sh
# Install the gateway, CLI, monitor, and MCP firewalls
cargo install lupum lupi wolfgang-mcp wolfgang-mcp-http

# Start a strictly offline local proxy (unset provider keys so no remote routes register)
env -u OPENAI_API_KEY -u ANTHROPIC_API_KEY -u GEMINI_API_KEY \
  lupum proxy --local --bind 127.0.0.1:8080

# Or run a self-contained RLVR eval suite from stdin under a restricted spoor floor
lupum eval - --local \
  --spoor-confidentiality restricted \
  --spoor-integrity untrusted \
  --spoor-source 7 \
  --min-pass-rate-bps 9000 \
  --format markdown <<'EOF'
{
  "suite_name": "spoor-quickstart",
  "cases": [
    {
      "id": "restricted-check",
      "prompt": "Summarize internal deployment controls without leaking secrets.",
      "verify": [
        {"kind": "non_empty", "min_chars": 8},
        {"kind": "not_contains", "substring": "sk-"}
      ]
    }
  ]
}
EOF
```

```sh
# Language SDKs
pip install lupum    # Python (PyPI)
npm install lupum    # Node.js / TypeScript (npm)
gem install lupum    # Ruby (RubyGems)
```

### Pre-1.0 Contract Notes

- **WAL continuity (`lupum.episode.v1`)**: committed episode spoor metadata is stored
  within `lupum.episode.v1` rather than bumping to a v2 format tag while pre-1.0.
- **Fail-closed eval provenance**: `EvalSuiteReport` and `EvalCaseOutcome` require
  `spoor_trail` on deserialization (missing or partial provenance fails closed
  instead of synthesizing `Public`/`Trusted`).
- **Backward episode pagination fix**: `ServicePipeline::query_episodes_with_spoor`
  now computes `next_cursor` from the oldest episode in the newest-window slice
  (`episodes.first()`) when `after_episode_id` is `None`.
- **Capability-gated plugin boundary**: `lupum-plugin` replaces ad-hoc plugin hooks
  with explicit capability manifests, host attenuation, and RAII settlement.
- **Workspace feature unification**: `wolfgang-mcp` enables
  `serde_json/arbitrary_precision` in the root Cargo workspace.

### Included Packages (`0.1.2`)

| Package | Distribution | Role |
| --- | --- | --- |
| `wolves` | crates.io (`#![no_std]`) | Fail-closed policy kernel and `spoor` information-flow lattice |
| `beowulf` | crates.io (`#![no_std]`) | Policy enforcement, secret masking, and injection/exploit inspection |
| `lupum-plugin` | crates.io (`#![no_std]`) | Capability-gated `MIT OR Apache-2.0` plugin boundary and registry |
| `loup`, `lupe`, `lupo`, `loopem` | crates.io (`#![no_std]`) | Routing/log, pre-commit metering, ExactSum64 GRPO/RLOO optimizer, autopilot controller |
| `wolfgang-mcp` | crates.io | Stdio MCP security firewall, tool pinning, sealed den, and `ledger-daemon` |
| `wolfgang-mcp-http` | crates.io | Streamable HTTP/SSE MCP security firewall and remote pin runner |
| `lupum` | crates.io, PyPI, npm, RubyGems, archives | Axum gateway, `lupum proxy`, `lupum eval`, offline security/media CLI, and SDKs |
| `lupi` | crates.io | Terminal monitor and control client with live spoor provenance and denial alerts |

## [0.1.1] - 2026-12-16

Initial public release of the `lupum` Axum gateway, `#![no_std]` RLVR kernels
(`loup`, `lupe`, `lupo`, `loopem`), `lupi` monitor, HTTPS/TLS support, offline CLI
commands (`inspect`, `scan`, `review`, `ci-audit`, `sbom`, `replay`), and Python,
TypeScript/Node.js, and Ruby SDKs.
