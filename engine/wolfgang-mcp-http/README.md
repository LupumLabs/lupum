# wolfgang-mcp-http

`wolfgang-mcp-http` is the LUPUM Streamable HTTP transport runner for [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp): it bridges any stdio MCP client to a remote Streamable HTTP MCP server over HTTPS/SSE while enforcing the exact same `wolves::Spoor` information-flow lattice, `beowulf` content inspection, tool pinning, sealed den, and shared `ledger-daemon` isolation.

For documentation, SDKs in other languages, and the broader LUPUM ecosystem, see [https://lupum.io](https://lupum.io) and the [LUPUM repository](https://github.com/LupumLabs/lupum).

## Why a separate workspace crate?

- Keeps async, HTTP, and TLS dependencies (`tokio`, `reqwest`, `rustls`) strictly out of the lean root workspace `Cargo.lock`.
- Keeps `wolfgang-mcp`'s `serde_json/arbitrary_precision` feature isolated from `engine/host` (`lupum`), avoiding `serde_json` feature-unification conflicts with internally tagged gateway DTOs.

## Security invariants

- **No redirects**: redirects (`3xx`) are disabled at both `reqwest` (`Policy::none()`) and `StreamableHttpSession`, preventing bearer tokens or payloads from crossing origins.
- **HTTPS by default**: plaintext `http://` is permitted only for strict loopback hosts (`localhost`, `127.0.0.0/8`, `[::1]`) unless `--allow-insecure-http` is explicitly passed.
- **No secrets in argv**: custom headers are loaded via `--header-env NAME=ENV_VAR` and redacted in debug diagnostics.
- **Write-before-reveal ledger commits**: trail rises (`Effects::commit`) are persisted to `--ledger <dir>` or `--ledger-socket <path>` before any client frame is written to stdout.
- **Pinned sessions and exchange correlation**: `MCP-Session-Id` is committed only after `initialize` succeeds and fails closed if mutated; concurrent `POST`s cannot settle each other's pending requests.

## Usage

```sh
# Survey a remote Streamable HTTP MCP server and merge pins onto stdout (leaves mail.json unchanged)
export MCP_TOKEN="..."
wolfgang-mcp-http pin --url https://mcp.example.com/v1/mcp --header-env Authorization=MCP_TOKEN --policy mail.json > mail.pinned.json

# Run a remote Streamable HTTP MCP server behind wolfgang-mcp and a shared ledger-daemon
wolfgang-mcp-http proxy \
  --url https://mcp.example.com/v1/mcp \
  --policy mail.json \
  --header-env Authorization=MCP_TOKEN \
  --ledger-socket ~/.wolfgang/ledger.sock \
  --session agent-run-1 \
  --receipts ~/.wolfgang/receipts.jsonl
```
