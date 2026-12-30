import { execFileSync } from "node:child_process";
import {
  copyFileSync, mkdirSync, readFileSync, readdirSync, renameSync, writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { delimiter, dirname, join, resolve } from "node:path";

const rust = "1.98.0";
const host = `${process.platform}-${process.arch}`;
const distribution = process.argv.includes("--distribution");
const packing = distribution || process.argv.includes("--pack");

function output(tool, ...args) {
  return execFileSync(tool, args, {
    stdio: ["ignore", "pipe", "inherit"], encoding: "utf8", maxBuffer: 16 * 1024 ** 2,
  }).trimEnd();
}

if (packing) {
  // Use the compiler whose standard-library notices we ship, even with Homebrew first on PATH.
  process.env.RUSTC = output("rustup", "which", "--toolchain", rust, "rustc");
  process.env.CARGO = output("rustup", "which", "--toolchain", rust, "cargo");
  process.env.PATH = dirname(process.env.RUSTC) + delimiter + process.env.PATH;
}

function compile(file, target) {
  const args = [
    "--lib", "--locked", "--release", "--message-format=json-render-diagnostics",
    "--target-dir", process.env.CARGO_TARGET_DIR || "target",
  ];
  let command = "build";
  if (target) {
    args.push("--target", target);
    if (target.endsWith("-darwin")) {
      command = "rustc";
      // Avoid embedding the temporary build directory in LC_ID_DYLIB.
      args.push("--", "-C", `link-arg=-Wl,-install_name,@rpath/${file}`);
    } else {
      command = "zigbuild";
    }
  }
  const log = output("cargo", command, ...args);
  for (const line of log.split("\n")) {
    const { reason, target, filenames } = JSON.parse(line);
    if (reason !== "compiler-artifact" || target.name !== "rhapsode_node") continue;
    const library = filenames.find(name => /\.(so|dll|dylib)$/.test(name));
    if (library && target.kind.includes("cdylib")) {
      // A previous addon can still be mapped into another Node process.
      const temporary = join("dist", `${file}.${process.pid}.tmp`);
      copyFileSync(library, temporary);
      renameSync(temporary, join("dist", file));
      return file;
    }
  }
  throw new Error(`Missing rhapsode_node cdylib for ${target || host}`);
}

function notices() {
  const docs = join(output("rustc", "--print", "sysroot"), "share/doc/rust");
  for (const name of ["LICENSE-MIT", "LICENSE-APACHE"]) {
    copyFileSync(join("..", name), join("dist", name));
  }
  copyFileSync(join(docs, "COPYRIGHT-library.html"), "dist/COPYRIGHT-library.html");

  const sections = [`Rust ${rust} standard library (see COPYRIGHT-library.html)`];
  const { packages } = JSON.parse(output("cargo", "metadata", "--locked", "--format-version=1"));
  for (const pkg of packages) {
    if (pkg.name === "rhapsode-node" || pkg.name === "rhapsode") continue;
    const dir = dirname(pkg.manifest_path);
    const texts = readdirSync(dir)
      .filter(name => /^(LICENSE($|-MIT|-UNICODE)|NOTICE)/.test(name))
      .sort().map(name => readFileSync(join(dir, name), "utf8"));
    if (!texts.length) {
      // Both crates offer Apache-2.0 but omit the license text in the registry archive.
      if (!["neon", "windows-link"].includes(pkg.name) || !pkg.license.includes("Apache-2.0")) {
        throw new Error(`Review missing notices for ${pkg.name} ${pkg.version}`);
      }
      texts.push(readFileSync(join(docs, "licenses/Apache-2.0.txt"), "utf8"));
    }
    sections.push([`${pkg.name} ${pkg.version} (${pkg.license})`, ...pkg.authors, ...texts].join("\n"));
  }
  if (distribution) {
    const zig = JSON.parse(output("zig", "env"));
    sections.push(`MinGW runtime from Zig ${zig.version}`,
      readFileSync(join(zig.lib_dir, "libc/mingw/COPYING"), "utf8"));
  }
  writeFileSync("dist/THIRD-PARTY-NOTICES.txt", sections.join("\n\n"));
}

function buildWasm() {
  const log = output(
    "cargo",
    "build",
    "--manifest-path",
    "../wasm/Cargo.toml",
    "--locked",
    "--target",
    "wasm32-unknown-unknown",
    "--release",
    "--message-format=json-render-diagnostics",
    "--target-dir",
    process.env.CARGO_TARGET_DIR || "target",
  );
  let wasmSrc = null;
  for (const line of log.split("\n")) {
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
    throw new Error("Missing rhapsode_wasm.wasm artifact from ../wasm/Cargo.toml");
  }

  mkdirSync("dist/wasm", { recursive: true });
  const temporary = join("dist/wasm", `rhapsode_wasm.wasm.${process.pid}.tmp`);
  copyFileSync(wasmSrc, temporary);
  renameSync(temporary, join("dist/wasm", "rhapsode_wasm.wasm"));

  execFileSync(
    process.execPath,
    [resolve("node_modules/typescript/bin/tsc"), "-p", "../wasm/tsconfig.json", "--outDir", resolve("dist/wasm")],
    { stdio: "inherit" },
  );
  writeFileSync("dist/wasm/package.json", JSON.stringify({ type: "module" }, null, 2) + "\n");
}

mkdirSync("dist", { recursive: true });
const addons = distribution ? {
  "darwin-arm64": compile("darwin-arm64.node", "aarch64-apple-darwin"),
  "darwin-x64": compile("darwin-x64.node", "x86_64-apple-darwin"),
  "linux-arm64": compile("linux-arm64.node", "aarch64-unknown-linux-gnu.2.28"),
  "linux-x64": compile("linux-x64.node", "x86_64-unknown-linux-gnu.2.28"),
  "win32-x64": compile("win32-x64.node", "x86_64-pc-windows-gnu"),
} : { [host]: compile("rhapsode.node") };
buildWasm();
createRequire(import.meta.url)(`./dist/${addons[host]}`);
if (packing) notices();
writeFileSync("dist/target.json", JSON.stringify(addons, null, 2) + "\n");
