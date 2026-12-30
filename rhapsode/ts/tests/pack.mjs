// No argument builds the local package. A path tests those exact release bytes.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  copyFileSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";

const npm = process.env.npm_execpath;
const host = `${process.platform}-${process.arch}`;
const platforms = ["darwin-arm64", "darwin-x64", "linux-arm64", "linux-x64", "win32-x64"];
const release = process.argv[2];
const addons = release
  ? Object.fromEntries(platforms.map(platform => [platform, platform + ".node"]))
  : { [host]: "rhapsode.node" };
const consumer = mkdtempSync(join(tmpdir(), "rhapsode-consumer-"));
const root = join(consumer, "node_modules", "rhapsode");
const dist = join(root, "dist");

function run(...args) {
  execFileSync(process.execPath, args, { cwd: consumer, stdio: "inherit", timeout: 180_000 });
}

function pack() {
  const result = execFileSync(process.execPath, [npm, "pack", "--json", "--pack-destination", consumer],
    { encoding: "utf8", stdio: ["ignore", "pipe", "inherit"] });
  const [archive] = JSON.parse(result);
  return join(consumer, archive.filename);
}

function checkAddon(platform, file) {
  const bytes = readFileSync(join(dist, file));
  assert.ok(bytes.includes("napi_register_module_v1"), file);
  const [os, cpu] = platform.split("-");
  if (os === "darwin") {
    assert.equal(bytes.readUInt32LE(0), 0xfeedfacf, file);
    assert.equal(bytes.readUInt32LE(4), cpu === "arm64" ? 0x100000c : 0x1000007, file);
    assert.equal(bytes.readUInt32LE(12), 6, file); // MH_DYLIB
  } else if (os === "linux" && ["arm64", "x64"].includes(cpu)) {
    assert.equal(bytes.subarray(0, 6).toString("hex"), "7f454c460201", file);
    assert.equal(bytes.readUInt16LE(16), 3, file); // ET_DYN
    assert.equal(bytes.readUInt16LE(18), cpu === "arm64" ? 183 : 62, file);
    if (release) {
      const versions = [...bytes.toString("latin1").matchAll(/GLIBC_(\d+)\.(\d+)/g)];
      assert.ok(versions.length && versions.every(([, major, minor]) => major === "2" && +minor <= 28),
        `${file} must target glibc <= 2.28`);
    }
  } else if (platform === "win32-x64") {
    assert.equal(bytes.readUInt16LE(0), 0x5a4d, file);
    const header = bytes.readUInt32LE(0x3c);
    assert.equal(bytes.readUInt32LE(header), 0x4550, file);
    assert.equal(bytes.readUInt16LE(header + 4), 0x8664, file);
    assert.ok(bytes.readUInt16LE(header + 22) & 0x2000, file); // IMAGE_FILE_DLL
  }
}

function inspect() {
  const topFiles = [
    "index.js", "index.d.ts", "target.json", "LICENSE-APACHE", "LICENSE-MIT",
    "THIRD-PARTY-NOTICES.txt", "COPYRIGHT-library.html", ...Object.values(addons),
  ];
  const wasmFiles = ["index.d.ts", "index.js", "package.json", "rhapsode_wasm.wasm"];
  assert.deepEqual(readdirSync(root).sort(), ["README.md", "dist", "package.json"]);
  assert.deepEqual(readdirSync(dist).sort(), [...topFiles, "wasm"].sort());
  assert.deepEqual(readdirSync(join(dist, "wasm")).sort(), wasmFiles);
  const manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8"));
  assert.equal(manifest.name, "rhapsode");
  assert.equal(manifest.version, JSON.parse(readFileSync("package.json", "utf8")).version);
  assert.equal(manifest.license, "(MIT OR Apache-2.0)");
  assert.deepEqual(
    manifest.files.sort(),
    [...topFiles.map(file => "dist/" + file), ...wasmFiles.map(file => "dist/wasm/" + file)].sort(),
  );
  assert.deepEqual(manifest.exports["./wasm"], {
    types: "./dist/wasm/index.d.ts",
    import: "./dist/wasm/index.js",
  });
  assert.equal(manifest.exports["./wasm/rhapsode_wasm.wasm"], "./dist/wasm/rhapsode_wasm.wasm");
  assert.equal(manifest.dependencies, undefined);
  if (release) {
    for (const key of ["private", "scripts", "devDependencies"]) assert.equal(manifest[key], undefined);
    assert.deepEqual(manifest.os, ["darwin", "linux", "win32"]);
    assert.deepEqual(manifest.cpu, ["arm64", "x64"]);
  } else {
    assert.equal(manifest.private, true);
    for (const hook of ["preinstall", "install", "postinstall"]) assert.equal(manifest.scripts[hook], undefined);
  }
  assert.deepEqual(JSON.parse(readFileSync(join(dist, "target.json"), "utf8")), addons);
  for (const [platform, file] of Object.entries(addons)) checkAddon(platform, file);

  const text = path => readFileSync(path, "utf8").replaceAll("\r\n", "\n");
  for (const file of ["LICENSE-MIT", "LICENSE-APACHE"]) {
    assert.equal(text(join(dist, file)), text(join("..", file)));
  }
  const notices = text(join(dist, "THIRD-PARTY-NOTICES.txt"));
  for (const name of ["minerva", "issy", "affectus", "potentia", "neon", "libloading", "unicode-ident"]) {
    assert.match(notices, new RegExp(`^${name} [0-9]`, "m"));
  }
  assert.match(notices, /UNICODE LICENSE V3/);
  if (release) assert.match(notices, /mingw-w64 project/);
  assert.match(text(join(dist, "COPYRIGHT-library.html")), /The Rust Standard Library/);
}

try {
  const tarball = release ? resolve(release) : pack();
  writeFileSync(join(consumer, "package.json"), '{"private":true}\n');
  run(npm, "install", "--ignore-scripts", "--offline", "--no-audit", "--no-fund", tarball);
  inspect();
  // Keep the repository layout, so the suites find their shared fixtures.
  const tests = name => join("ts/tests", name);
  const suites = ["conformance", "text", "durable", "collections"].map(name => tests(`${name}.test.mjs`));
  const types = ["consumer.cts", "consumer.mts"].map(tests);
  const fixtures = ["conformance", "frames"].map(name => `tests/fixtures/${name}.json`);
  for (const file of [...suites, ...types, ...fixtures]) {
    mkdirSync(join(consumer, dirname(file)), { recursive: true });
    copyFileSync(join("..", file), join(consumer, file));
  }
  run("--eval", `
    const { Text } = require("rhapsode");
    const doc = new Text(42n, { exclusiveStation: 1 });
    doc.insert(0, "café");
    require("node:assert/strict").equal(doc.text(), "café");
  `);
  run("--input-type=module", "--eval", `
    import assert from "node:assert/strict";
    import { readFileSync } from "node:fs";
    import { createRequire } from "node:module";
    import { Text as NativeText } from "rhapsode";
    import { initSync, Text as WasmText } from "rhapsode/wasm";

    const require = createRequire(import.meta.url);
    const wasmBytes = readFileSync(require.resolve("rhapsode/wasm/rhapsode_wasm.wasm"));
    initSync(wasmBytes);

    const nativeDoc = new NativeText(42n, { exclusiveStation: 1 });
    const change = nativeDoc.insert(0, "café");
    const wasmDoc = new WasmText(42n, { exclusiveStation: 2 });
    try {
      assert.equal(wasmDoc.receive(change), true);
      const reply = wasmDoc.insert(4, "!");
      assert.equal(nativeDoc.receive(reply), true);
      assert.equal(wasmDoc.text(), "café!");
      assert.equal(nativeDoc.text(), "café!");
    } finally {
      wasmDoc.close();
    }
  `);
  run("--test", ...suites);
  run(resolve("node_modules/typescript/bin/tsc"),
    "--noEmit", "--strict", "--module", "NodeNext", "--target", "ES2022", ...types);
  console.log(`Verified ${tarball} offline on ${host} with install scripts disabled.`);
} finally {
  rmSync(consumer, { recursive: true, force: true });
}
