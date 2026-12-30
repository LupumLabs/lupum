import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";

// Inherit Cargo's configured target directory (.cargo/config.toml or CARGO_TARGET_DIR)
// and locate the built .wasm artifact from Cargo's JSON compiler-artifact stream.
const result = spawnSync(
  "cargo",
  [
    "build",
    "--locked",
    "--target",
    "wasm32-unknown-unknown",
    "--release",
    "--message-format=json-render-diagnostics",
  ],
  {
    encoding: "utf8",
    stdio: ["inherit", "pipe", "inherit"],
    maxBuffer: 16 * 1024 * 1024,
  },
);

if (result.error) throw result.error;
if (result.status !== 0) {
  process.exit(result.status ?? 1);
}

let wasmSrc = null;
for (const line of result.stdout.split("\n")) {
  if (!line.startsWith("{")) continue;
  let msg;
  try {
    msg = JSON.parse(line);
  } catch {
    continue;
  }
  if (msg.reason === "compiler-artifact" && Array.isArray(msg.filenames)) {
    const found = msg.filenames.find(name => name.endsWith("rhapsode_wasm.wasm"));
    if (found) wasmSrc = found;
  }
}

if (!wasmSrc) {
  throw new Error("cargo build succeeded without producing rhapsode_wasm.wasm");
}

mkdirSync("dist", { recursive: true });
copyFileSync(wasmSrc, join("dist", "rhapsode_wasm.wasm"));
for (const name of ["LICENSE-MIT", "LICENSE-APACHE"]) {
  copyFileSync(join("..", name), join("dist", name));
}
