// Verifies zero-argument init(), package export resolution, HTTP application/wasm streaming,
// and full in-browser execution of every in-memory conformance.json + frames.json scenario.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import http from "node:http";
import { createRequire } from "node:module";
import os from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import {
  MultiValueRegister,
  ObservedMap,
  ObservedSet,
  Text,
  init,
  peek,
} from "@rhapsode/wasm";

const DIST_DIR = new URL("../dist/", import.meta.url);
const FIXTURES_DIR = new URL("../../tests/fixtures/", import.meta.url);

// Full in-browser conformance runner mirroring wasm/tests/conformance.test.mjs (verifying exact
// return values, exact frame hex, `same`, `each`, full refusal fields, unchanged state on refusal,
// and negative `mistakes` scenarios inside the browser's native WebAssembly engine).
const BROWSER_HARNESS_HTML = `<!doctype html>
<meta charset="utf-8">
<pre id="result">RUNNING</pre>
<script type="module">
import * as rhapsode from "/dist/index.js";

const out = document.getElementById("result");
const { Text } = rhapsode;
const KEYS = ["on", "do", "args", "with", "is", "frame", "refused"];
const RECORDS = {
  Scope: { object: "bigint", domain: "bigint", generation: "bigint" },
  Header: { family: "string", kind: "string", scope: "Scope" },
  ElementId: { scope: "Scope", station: "number", counter: "bigint" },
  CollectionLimits: {
    maxLive: "number", maxStations: "number", maxRuns: "number", maxKeys: "number", maxVersions: "number",
  },
  Version: { element: "ElementId", value: "bytes" },
  empty: { kind: "name", versions: 0 },
  one: { kind: "name", versions: 1, element: "ElementId", value: "bytes" },
  concurrent: { kind: "name", versions: "number" },
  Applied: { events: "ElementId[]", change: "frame" },
};
const ERROR = {
  code: "string", resource: "name", limit: "number", required: "bigint", station: "number",
  counter: "bigint", held: "bigint", incoming: "bigint", start: "number", end: "number",
  length: "number", expected: "Scope", received: "Scope", element: "ElementId",
};
const SHARED = { snapshot: "frame", claim: "frame", receive: "boolean", changes_since: "frame" };
const COLLECTION = {
  ...SHARED, scope: "Scope", station: "number", limits: "CollectionLimits", set_limits: "undefined",
  apply_batch: "Applied",
};
const RETURNS = {
  Text: {
    ...SHARED, text: "string", document: "bigint", station: "number", length: "number",
    max_retained: "number", insert: "frame", delete: "frame", replace: "frame",
  },
  MultiValueRegister: { ...COLLECTION, read: "Read", versions: "Version[]", assign: "Applied", clear: "Applied" },
  ObservedSet: {
    ...COLLECTION, size: "number", has: "boolean", keys: "bytes[]", additions: "ElementId[]",
    insert: "Applied", remove: "Applied",
  },
  ObservedMap: {
    ...COLLECTION, size: "number", has: "boolean", keys: "bytes[]", get: "Read", versions: "Version[]",
    put: "Applied", remove: "Applied",
  },
};

class Mismatch extends Error {}

const hexToBytes = hex => {
  const bytes = new Uint8Array(hex.length / 2);
  for (let i = 0; i < bytes.length; i += 1) bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return bytes;
};
const bytesToHex = bytes => Array.from(bytes, b => b.toString(16).padStart(2, "0")).join("");
const bytesToLatin = bytes => Array.from(bytes, b => String.fromCharCode(b)).join("");
const latinToBytes = s => Uint8Array.from(s, c => c.charCodeAt(0));
const camel = s => s.replace(/_(.)/g, (_, ch) => ch.toUpperCase());
const snake = s => s.replace(/[A-Z]/g, ch => \`_\${ch.toLowerCase()}\`);

function deepEq(a, b) {
  if (Object.is(a, b)) return true;
  if (typeof a !== typeof b || a === null || b === null) return false;
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    return a.every((v, i) => deepEq(v, b[i]));
  }
  if (typeof a === "object") {
    const ka = Object.keys(a).sort();
    const kb = Object.keys(b).sort();
    if (!deepEq(ka, kb)) return false;
    return ka.every(k => deepEq(a[k], b[k]));
  }
  return false;
}

function agree(shown, stated, why = \`\${JSON.stringify(shown)} != \${JSON.stringify(stated)}\`) {
  if (!deepEq(shown, stated)) throw new Mismatch(why);
}

function plain(value, type, owner) {
  if (type.endsWith("?")) return value === null ? null : plain(value, type.slice(0, -1), owner);
  if (type === "Entry") return [plain(value[0], "bytes", owner), plain(value[1], "Read", owner)];
  if (type.endsWith("[]")) {
    if (!Array.isArray(value)) throw new Error(\`expected array for \${type}\`);
    return value.map(item => plain(item, type.slice(0, -2), owner));
  }
  if (type === "frame" || type === "bytes") {
    if (!(value instanceof Uint8Array)) throw new Error(\`expected Uint8Array for \${type}\`);
    return type === "frame" ? bytesToHex(value) : bytesToLatin(value);
  }
  const record = RECORDS[type === "Read" ? value.kind : type];
  if (record) {
    if (Object.getPrototypeOf(value) !== Object.prototype) throw new Error(\`bad proto for \${type}\`);
    agree(Object.keys(value).sort(), Object.keys(record).sort(), type);
    const { scope, ...fields } = record;
    if (type === "ElementId") agree(value.scope, owner.scope, "element scope");
    return Object.entries(type === "ElementId" ? fields : record).flatMap(([name, fieldType]) => {
      if (typeof fieldType === "string") return [plain(value[name], fieldType, owner)];
      agree(value[name], fieldType, \`\${type}.\${name}\`);
      return [];
    });
  }
  if (typeof value !== (type === "name" ? "string" : type)) throw new Error(\`type mismatch for \${type}\`);
  if (type === "name") return snake(value);
  if (type !== "number" && type !== "bigint") return value;
  return value > Number.MAX_SAFE_INTEGER ? \`0x\${value.toString(16)}\` : Number(value);
}

function call(owner, name, ...args) {
  const member = owner[camel(name)];
  const type = RETURNS[owner.constructor.name][name];
  const shown = plain(typeof member === "function" ? member.apply(owner, args) : member, type, owner);
  if (type === "frame") return [undefined, shown];
  return type === "Applied" ? shown : [shown];
}

try {
  // Zero-argument browser init(): resolves ./rhapsode_wasm.wasm relative to /dist/index.js.
  await rhapsode.init();

  const [script, frames] = await Promise.all([
    fetch("/fixtures/conformance.json").then(r => r.json()),
    fetch("/fixtures/frames.json").then(r => r.json()),
  ]);

  let scenariosRun = 0;
  let mistakesRun = 0;
  const all = [...script.scenarios, ...script.mistakes];
  for (const { scenario, steps } of all) {
    const [group] = scenario.split(":");
    if (script.groups[group] === "DurableText") continue;
    const isMistake = script.mistakes.some(m => m.scenario === scenario);
    const wrong = isMistake ? steps.at(-1) : null;
    const replicas = new Map();
    const made = new Set();
    const vecs = frames[scenario];
    const toOpts = obj => Object.fromEntries(Object.entries(obj || {}).map(([k, v]) => [
      camel(k),
      k === "document" ? BigInt(v) : k === "limits" ? toOpts(v) : v,
    ]));
    const state = () => Array.from(replicas.values(), owner =>
      ["snapshot", "claim", owner instanceof Text ? "text" : "limits"].map(n => call(owner, n)));
    const checkStep = step => {
      agree(Object.keys(step).filter(key => !KEYS.includes(key)), [], \`unknown step key in \${scenario}\`);
      const before = step.refused && state();
      const owner = replicas.get(step.on);
      const args = step.args || [];
      const given = toOpts(step.with);
      let value, frame, refused;
      try {
        const perform = () => {
          const [first, ...rest] = args;
          switch (step.do) {
            case "new": {
              const [id, exclusiveStation] = rest;
              const [object, domain, generation] = [id].flat().map(BigInt);
              const scope = Array.isArray(id) ? { object, domain, generation } : object;
              replicas.set(step.on, new rhapsode[first](scope, { exclusiveStation, ...given }));
              return;
            }
            case "restore": {
              const [saved, exclusiveStation] = rest;
              replicas.set(step.on, rhapsode[first].restore(hexToBytes(vecs[saved]), { exclusiveStation, ...given }));
              return;
            }
            case "same": {
              const [one, other] = args.map(n => ["snapshot", "claim"].map(h => call(replicas.get(n), h)));
              return [deepEq(one, other)];
            }
            case "borrow": return [undefined, frames[first][rest[0]]];
            case "peek": return [plain(rhapsode.peek(hexToBytes(vecs[first])), "Header")];
            case "each": return [plain([...owner], owner instanceof rhapsode.ObservedMap ? "Entry[]" : "bytes[]", owner)];
            case "forge": return [undefined, vecs[step.frame]];
            case "receive":
            case "changes_since": return call(owner, step.do, hexToBytes(vecs[first]));
            case "set_limits": return call(owner, step.do, given);
            case "apply_batch": {
              const fields = owner instanceof rhapsode.MultiValueRegister ? ["value"] : ["key", "value"];
              const edits = first.map(([kind, ...ops]) =>
                Object.fromEntries([["kind", kind], ...ops.map((item, i) => [fields[i], latinToBytes(item)])]));
              return call(owner, step.do, edits);
            }
            default:
              if (owner instanceof Text) return call(owner, step.do, ...args);
              return call(owner, step.do, ...args.map(latinToBytes));
          }
        };
        [value, frame] = perform() ?? [];
      } catch (err) {
        if (!(err instanceof rhapsode.RhapsodeError)) throw err;
        const fields = Object.entries(err).map(([name, val]) => [snake(name), plain(val, ERROR[name], owner)]);
        refused = { ...Object.fromEntries(fields), code: err.code };
      }
      agree([value, refused], [step.is, step.refused], \`\${scenario} \${step.do}\`);
      agree(frame, step.frame === undefined ? undefined : vecs[step.frame], \`\${scenario} frame \${step.frame}\`);
      if (step.frame !== undefined) made.add(step.frame);
      if (before) agree(state(), before, \`refusal mutated state in \${scenario}\`);
    };

    try {
      for (const step of steps) {
        if (step === wrong) {
          let threw = false;
          try { checkStep(step); } catch (err) {
            if (!(err instanceof Mismatch)) throw err;
            threw = true;
          }
          if (!threw) throw new Error(\`mistake did not mismatch in \${scenario}\`);
        } else {
          checkStep(step);
        }
      }
      if (!isMistake) {
        agree([...made].sort(), Object.keys(vecs).sort(), \`frames coverage in \${scenario}\`);
        scenariosRun += 1;
      } else {
        mistakesRun += 1;
      }
    } finally {
      for (const r of replicas.values()) r.close();
    }
  }

  // Exercise S1-S4a usability surface in-browser too.
  const a = new rhapsode.Text(42n, { exclusiveStation: 1 });
  const b = new rhapsode.Text(42n, { exclusiveStation: 2 });
  const c = a.insert(0, "a🚀\\nb");
  const deltas = b.receiveDelta(c);
  if (deltas.length !== 1 || b.slice(1, 3) !== "🚀\\n" || b.utf16Length !== 5) {
    throw new Error("browser S1-S3 check failed");
  }
  const anchor = b.anchorAt(1, "right");
  b.receiveDelta(a.insert(1, "Z"));
  if (b.resolveAnchor(anchor) !== 2) throw new Error("browser anchor check failed");
  const compacted = b.compactSnapshot(43n, { seedStation: 0 });
  const g2 = rhapsode.Text.restore(compacted, { exclusiveStation: 1 });
  if (g2.text() !== "aZ🚀\\nb") throw new Error("browser compactSnapshot check failed");
  g2.close();
  a.close();
  b.close();

  out.textContent = \`PASS: \${scenariosRun} scenarios, \${mistakesRun} mistakes\`;
} catch (err) {
  out.textContent = \`FAIL: \${err && err.stack ? err.stack : String(err)}\`;
} finally {
  await fetch("/result", { method: "POST", body: out.textContent }).catch(() => {});
}
</script>
`;

function startServer(onResult) {
  const server = http.createServer((req, res) => {
    const url = req.url ?? "/";
    if (url === "/result" && req.method === "POST") {
      let body = "";
      req.setEncoding("utf8");
      req.on("data", chunk => {
        if (body.length < 4096) body += chunk.slice(0, 4096 - body.length);
      });
      req.on("end", () => {
        res.writeHead(204);
        res.end();
        onResult?.(body);
      });
      return;
    }
    if (url === "/test.html") {
      res.writeHead(200, { "content-type": "text/html; charset=utf-8" });
      res.end(BROWSER_HARNESS_HTML);
      return;
    }
    if (url === "/dist/index.js" || url === "/dist/rhapsode_wasm.wasm") {
      const name = url.slice("/dist/".length);
      const body = readFileSync(new URL(name, DIST_DIR));
      res.writeHead(200, {
        "content-type": name.endsWith(".wasm") ? "application/wasm" : "text/javascript; charset=utf-8",
      });
      res.end(body);
      return;
    }
    if (url === "/fixtures/conformance.json" || url === "/fixtures/frames.json") {
      const name = url.slice("/fixtures/".length);
      const body = readFileSync(new URL(name, FIXTURES_DIR));
      res.writeHead(200, { "content-type": "application/json; charset=utf-8" });
      res.end(body);
      return;
    }
    res.writeHead(404);
    res.end("not found");
  });
  return new Promise(resolve => {
    server.listen(0, "127.0.0.1", () => {
      const addr = server.address();
      resolve({ server, port: addr.port });
    });
  });
}

function findBrowser() {
  const candidates = [
    process.env.RHAPSODE_BROWSER,
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/usr/bin/google-chrome",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
    "/opt/homebrew/bin/chromium",
  ].filter(Boolean);
  return candidates.find(bin => existsSync(bin)) ?? null;
}

test("package subpath resolution and zero-arg init() over HTTP application/wasm", async () => {
  const require = createRequire(import.meta.url);
  const resolvedWasmPath = require.resolve("@rhapsode/wasm/rhapsode_wasm.wasm");
  assert.equal(resolvedWasmPath, fileURLToPath(new URL("rhapsode_wasm.wasm", DIST_DIR)));

  const { server, port } = await startServer();
  try {
    const origFetch = globalThis.fetch;
    let requestedRelativeWasm = false;
    globalThis.fetch = (input, opts) => {
      const href = input instanceof URL ? input.href : String(input);
      if (href.endsWith("/dist/rhapsode_wasm.wasm")) {
        requestedRelativeWasm = true;
        return origFetch(`http://127.0.0.1:${port}/dist/rhapsode_wasm.wasm`, opts);
      }
      return origFetch(input, opts);
    };
    try {
      await init();
    } finally {
      globalThis.fetch = origFetch;
    }
    assert.equal(requestedRelativeWasm, true);

    // Idempotent re-entry with a structural WasmUrlLike `{ href }` is accepted cleanly
    // (cold `{ href }` initialization is verified in faults.test.mjs).
    await init({ href: `http://127.0.0.1:${port}/dist/rhapsode_wasm.wasm` });

    const doc = new Text(901n, { exclusiveStation: 1 });
    const reg = new MultiValueRegister(902n, { exclusiveStation: 1 });
    const set = new ObservedSet(903n, { exclusiveStation: 1 });
    const map = new ObservedMap(904n, { exclusiveStation: 1 });
    try {
      const change = doc.insert(0, "streamed");
      assert.equal(peek(change).family, "text");
      assert.equal(doc.text(), "streamed");
      reg.assign(new Uint8Array([1]));
      set.insert(new Uint8Array([2]));
      map.put(new Uint8Array([3]), new Uint8Array([4]));
      assert.equal(reg.read().kind, "one");
      assert.equal(set.size, 1);
      assert.equal(map.size, 1);
    } finally {
      doc.close();
      reg.close();
      set.close();
      map.close();
    }
  } finally {
    server.closeAllConnections();
    await new Promise(resolve => server.close(resolve));
  }
});

test("headless browser zero-arg init() and full in-memory conformance.json + frames.json", async t => {
  const browser = findBrowser();
  if (!browser) {
    if (process.env.RHAPSODE_REQUIRE_BROWSER === "1") {
      assert.fail("RHAPSODE_REQUIRE_BROWSER=1 set, but no Chrome/Chromium executable was found");
    }
    t.skip("no Chrome/Chromium executable found in this environment");
    return;
  }

  let resolveResult;
  const resultPromise = new Promise(resolve => { resolveResult = resolve; });
  const { server, port } = await startServer(resolveResult);
  try {
    const profileDir = mkdtempSync(join(os.tmpdir(), "rhapsode-wasm-chrome-"));
    let child;
    try {
      const browserArgs = [
        "--headless=new",
        "--disable-gpu",
        "--no-first-run",
        "--disable-background-networking",
        `--user-data-dir=${profileDir}`,
      ];
      if (process.env.RHAPSODE_BROWSER_NO_SANDBOX === "1") {
        browserArgs.push("--no-sandbox");
      }
      browserArgs.push(`http://127.0.0.1:${port}/test.html`);
      child = spawn(browser, browserArgs, {
        stdio: ["ignore", "ignore", "pipe"],
        detached: process.platform !== "win32",
      });
      let stderr = "";
      child.stderr.setEncoding("utf8");
      child.stderr.on("data", chunk => {
        if (stderr.length < 4096) stderr += chunk.slice(0, 4096 - stderr.length);
      });

      const exitPromise = new Promise((_, reject) => {
        child.once("error", reject);
        child.once("exit", (code, sig) => {
          reject(new Error(`headless browser exited early (${code ?? sig}): ${stderr.slice(0, 400)}`));
        });
      });
      const timeoutPromise = new Promise((_, reject) => {
        const timer = setTimeout(() => reject(new Error(`headless browser timed out: ${stderr.slice(0, 400)}`)), 20_000);
        timer.unref();
      });

      const result = await Promise.race([resultPromise, exitPromise, timeoutPromise]);
      assert.match(
        result,
        /^PASS: [1-9]\d* scenarios, [1-9]\d* mistakes$/,
        `browser conformance failed: ${result}`,
      );
    } finally {
      if (child) {
        try {
          if (process.platform !== "win32" && typeof child.pid === "number") {
            process.kill(-child.pid, "SIGKILL");
          } else {
            child.kill("SIGKILL");
          }
        } catch {
          // Process or process group already exited.
        }
        await new Promise(resolve => {
          if (child.exitCode !== null || child.signalCode !== null) {
            child.stderr?.destroy();
            resolve();
            return;
          }
          let done = false;
          const finish = () => {
            if (done) return;
            done = true;
            clearTimeout(killTimer);
            child.stderr?.destroy();
            resolve();
          };
          const killTimer = setTimeout(finish, 2_000);
          killTimer.unref();
          child.once("close", finish);
          child.once("exit", finish);
        });
      }
      try {
        rmSync(profileDir, { recursive: true, force: true });
      } catch {
        // Best-effort profile cleanup after bounded browser shutdown.
      }
    }
  } finally {
    server.closeAllConnections();
    await new Promise(resolve => server.close(resolve));
  }
});
