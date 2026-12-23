# wolfgang-mcp-http

`wolfgang-mcp-http` is the Streamable HTTP transport runner for [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp) (`MIT OR Apache-2.0`, `#![forbid(unsafe_code)]`). It bridges any stdio MCP client to a remote Streamable HTTP MCP server over HTTPS/SSE while enforcing the same `wolves::spoor` information-flow lattice, `beowulf` content inspection, tool pinning, sealed results, and shared `ledger-daemon` isolation.

It ships as a separate binary crate from `wolfgang-mcp` so stdio-only deployments do not pull in async HTTP or TLS dependencies (`tokio`, `reqwest`, `rustls`).

## Install

```sh
cargo install wolfgang-mcp-http
```

Prebuilt binaries are also available in the release archives at [lupum.io/downloads](https://lupum.io/downloads/).

## Security Invariants

- **No redirects:** `3xx` redirects are disabled at both `reqwest` (`Policy::none()`) and `StreamableHttpSession`, preventing bearer tokens or payloads from crossing origins.
- **HTTPS by default:** Plaintext `http://` is allowed only for loopback hosts (`localhost`, `127.0.0.0/8`, `[::1]`) unless `--allow-insecure-http` is passed explicitly.
- **No secrets in argv:** Custom headers are read from environment variables via `--header-env NAME=ENV_VAR` and redacted in debug diagnostics.
- **Write-before-reveal ledger commits (opt-in):** Ledger persistence is disabled by default; when `--ledger <dir>` or `--ledger-socket <path>` is configured, trail rises are persisted before any client frame is written to stdout.
- **Pinned sessions and exchange correlation:** `MCP-Session-Id` is committed only after `initialize` succeeds and fails closed if mutated; concurrent `POST` requests cannot settle each other's pending replies.

## Usage

`mail.json` follows the [`wolfgang-mcp` policy format](https://github.com/LupumLabs/lupum/tree/main/engine/wolfgang-mcp#policy). The example policy there sets `reach` to `local`. For any server outside your trust boundary, change `server.accepts.reach` to `external` before pinning (and review any per-tool `accepts` overrides): the firewall reads reach from the policy rather than inferring it from the URL, and only `external` calls are bounded by the grant's `max_egress_classification`.

`--header-env` sends the environment variable's value verbatim as the header value, so a bearer token must include its `Bearer ` prefix. `--ledger-socket` requires a running `wolfgang-mcp ledger-daemon` from the `wolfgang-mcp` crate. Wrappers share a session trail only when they use the same ledger and `--session` name, so give each agent session a distinct name.

```sh
# Survey a remote Streamable HTTP MCP server and write merged pins to stdout (leaves mail.json unchanged)
export MCP_TOKEN="Bearer <token>"
wolfgang-mcp-http pin \
  --url https://mcp.example.com/v1/mcp \
  --header-env Authorization=MCP_TOKEN \
  --policy mail.json > mail.pinned.json

# Review the tool definitions, server instructions, and pin diff printed to stderr before proceeding.
# Running with mail.pinned.json vouches for everything pinned in it.

# Start the shared ledger daemon in another terminal
mkdir -p -m 700 ~/.wolfgang
wolfgang-mcp ledger-daemon --socket ~/.wolfgang/ledger.sock --ledger ~/.wolfgang/ledgers

# Proxy the remote server behind wolfgang-mcp and the shared ledger
wolfgang-mcp-http proxy \
  --url https://mcp.example.com/v1/mcp \
  --policy mail.pinned.json \
  --header-env Authorization=MCP_TOKEN \
  --ledger-socket ~/.wolfgang/ledger.sock \
  --session agent-run-1 \
  --receipts ~/.wolfgang/receipts.jsonl
```

## Documentation & Ecosystem

- Policy model and spoor rules: [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp)
- Repository and LUPUM ecosystem: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
