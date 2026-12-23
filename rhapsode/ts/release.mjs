// Assemble and test a registry tarball without publishing or editing the checkout.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  copyFileSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join, resolve } from "node:path";

const npm = process.env.npm_execpath;
const git = (...args) => execFileSync("git", ["-C", "..", ...args], { encoding: "utf8" }).trim();
const revision = git("rev-parse", "--verify", "HEAD");
assert.equal(process.platform, "darwin", "Build releases on macOS with the Apple SDK");
assert.equal(execFileSync("cargo-zigbuild", ["--version"], { encoding: "utf8" }).trim(), "cargo-zigbuild 0.24.1");
assert.equal(execFileSync("zig", ["version"], { encoding: "utf8" }).trim(), "0.14.1");

const scratch = realpathSync(mkdtempSync(join(tmpdir(), "rhapsode-release-")));
const project = join(scratch, "rhapsode/ts");
const node = (...args) => execFileSync(process.execPath, args, { cwd: project, stdio: "inherit" });

function snapshot() {
  const archive = join(scratch, "inputs.tar");
  git("archive", "--prefix=rhapsode/", "--output", archive, revision);
  execFileSync("tar", ["-xf", archive, "-C", scratch]);
  assert.ok(readFileSync("release.mjs").equals(readFileSync(join(project, "release.mjs"))),
    "Run the release script committed at HEAD");
}

function build() {
  // rustc requests a target-prefixed dlltool for Windows raw-dylib imports.
  writeFileSync(join(scratch, "x86_64-w64-mingw32-dlltool"),
    '#!/bin/sh\nexec zig dlltool "$@"\n', { mode: 0o755 });
  process.env.PATH = scratch + ":" + process.env.PATH;
  process.env.CARGO_TARGET_DIR = join(scratch, "target");
  process.env.CARGO_ENCODED_RUSTFLAGS = [
    `--remap-path-prefix=${homedir()}=/home/builder`,
    `--remap-path-prefix=${resolve(process.env.CARGO_HOME || join(homedir(), ".cargo"))}=/cargo`,
    `--remap-path-prefix=${scratch}=/src`,
  ].join("\x1f");
  // Zig writes the link time into the Windows DLL unless given an epoch.
  process.env.SOURCE_DATE_EPOCH = git("show", "-s", "--format=%ct", revision);
  node(npm, "ci", "--ignore-scripts", "--no-audit", "--no-fund");
  node("node_modules/typescript/bin/tsc");
  node("build.mjs", "--distribution");
}

function assemble() {
  const path = join(project, "package.json");
  const { private: local, scripts, devDependencies, ...manifest } = JSON.parse(readFileSync(path, "utf8"));
  assert.equal(local, true, "The development package must remain private");
  const addons = JSON.parse(readFileSync(join(project, "dist/target.json"), "utf8"));
  manifest.files = manifest.files.flatMap(file => file === "dist/rhapsode.node"
    ? Object.values(addons).map(name => "dist/" + name)
    : [file]);
  manifest.os = ["darwin", "linux", "win32"];
  manifest.cpu = ["arm64", "x64"];
  writeFileSync(path, JSON.stringify(manifest, null, 2) + "\n");
  node(npm, "pack", "--ignore-scripts", "--pack-destination", scratch);
  const name = `${manifest.name}-${manifest.version}.tgz`;
  const tarball = join(scratch, name);
  node("tests/pack.mjs", tarball);

  // Keep the previous verified archive intact if a build or check fails.
  mkdirSync("release", { recursive: true });
  const destination = resolve("release", name);
  const temporary = destination + "." + process.pid + ".tmp";
  try {
    copyFileSync(tarball, temporary);
    renameSync(temporary, destination);
  } finally {
    rmSync(temporary, { force: true });
  }
  console.log(`Verified ${destination} from ${revision}`);
  console.log("SHA-256", createHash("sha256").update(readFileSync(destination)).digest("hex"));
}

try {
  console.log(`Building rhapsode from Git HEAD ${revision}`);
  snapshot();
  build();
  assemble();
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
