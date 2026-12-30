// Runs tests/fixtures/conformance.json, as Rust, Python and Ruby do.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, unlinkSync, writeFileSync }
  from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import test from "node:test";
import { inspect, isDeepStrictEqual } from "node:util";
import * as rhapsode from "rhapsode";

const { DurableText, Text } = rhapsode;
const fixture = name => readFileSync(new URL(`../../tests/fixtures/${name}`, import.meta.url), "utf8");
const SCRIPT = fixture("conformance.json");
const FRAMES = JSON.parse(fixture("frames.json"));
// The declarations of the package under test, which is the installed archive in tests/pack.mjs.
const DECLARED = join(dirname(createRequire(import.meta.url).resolve("rhapsode")), "index.d.ts");
const [ERROR_CODE] = readFileSync(DECLARED, "utf8").match(/^export type ErrorCode =[^;]+;/m);
const CODES = Array.from(ERROR_CODE.matchAll(/"(\w+)"/g), ([, code]) => code);
const KEYS = ["on", "do", "args", "with", "is", "frame", "refused"];

/** The fields of each record and the types they have, as index.ts declares them. A frame
 * and other bytes are both a Uint8Array, and a name is a string in camel case. A number that
 * index.ts states is not for the script to say again. */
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
  ViewVersion: { document: "bigint", station: "number", revision: "bigint" },
  Receipt: { operation: "number", station: "number", debit: "number", firstCounter: "bigint?" },
  // What a call shows, and the frame that it made.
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
  DurableText: {
    ...SHARED, text: "string", document: "bigint", station: "number", length: "number",
    next_operation: "number?", view_version: "ViewVersion", reload: "undefined", close: "undefined",
    insert: "Receipt", delete: "Receipt", replace: "Receipt", receipt: "Receipt?",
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
const MAKES = { create: "DurableText", open: "DurableText", files: "DurableText", store: "DurableText" };

/** A step did not show what it states. No other error passes for a noticed mistake. */
class Mismatch extends Error {}

function agree(shown, stated, why = `${inspect(shown)}, not ${inspect(stated)}`) {
  if (!isDeepStrictEqual(shown, stated)) throw new Mismatch(why);
}

const camel = name => name.replace(/_(.)/g, (_, letter) => letter.toUpperCase());
const snake = name => name.replace(/[A-Z]/g, letter => `_${letter.toLowerCase()}`);
const latin = text => Buffer.from(text, "latin1");

/** What the script would say of a value, which must have the type first. Integers that a
 * number would round are hexadecimal. */
function plain(value, type, owner) {
  if (type.endsWith("?")) return value === null ? null : plain(value, type.slice(0, -1), owner);
  if (type === "Entry") return [plain(value[0], "bytes", owner), plain(value[1], "Read", owner)];
  if (type.endsWith("[]")) {
    assert.ok(Array.isArray(value), type);
    return value.map(item => plain(item, type.slice(0, -2), owner));
  }
  if (type === "frame" || type === "bytes") {
    assert.ok(value instanceof Uint8Array, type);
    return Buffer.from(value).toString(type === "frame" ? "hex" : "latin1");
  }
  const record = RECORDS[type === "Read" ? value.kind : type];
  if (record) {
    assert.equal(Object.getPrototypeOf(value), Object.prototype, type);
    assert.deepEqual(Object.keys(value).sort(), Object.keys(record).sort(), type);
    const { scope, ...fields } = record;
    if (type === "ElementId") assert.deepEqual(value.scope, owner.scope);
    return Object.entries(type === "ElementId" ? fields : record).flatMap(([name, type]) => {
      if (typeof type === "string") return [plain(value[name], type, owner)];
      assert.equal(value[name], type);
      return [];
    });
  }
  assert.equal(typeof value, type === "name" ? "string" : type);
  if (type === "name") {
    assert.equal(value, camel(snake(value))); // The script has the other spelling.
    return snake(value);
  }
  if (type !== "number" && type !== "bigint") return value;
  return value > Number.MAX_SAFE_INTEGER ? `0x${value.toString(16)}` : Number(value);
}

/** The value and the frame that a call returned. A call that returns nothing shows undefined. */
function call(owner, name, ...args) {
  const member = owner[camel(name)], type = RETURNS[owner.constructor.name][name];
  const shown = plain(typeof member === "function" ? member.apply(owner, args) : member, type, owner);
  if (type === "frame") return [undefined, shown];
  return type === "Applied" ? shown : [shown];
}

/** What a call shows of an owner. Only a closed writer shows nothing. */
function held(owner, name) {
  try {
    return call(owner, name);
  } catch (error) {
    if (error.code !== "Closed") throw error;
    return error.code;
  }
}

/** The checkpoint of a store, if it has one. */
function saved(store) {
  try {
    return [[store, readFileSync(join(store, "checkpoint"), "hex")]];
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
    return [];
  }
}

class Stage {
  replicas = new Map();
  opened = [];
  made = new Set();

  constructor(directory, defaults, frames) {
    Object.assign(this, { directory, defaults, frames });
  }

  /** A step shows what it states: no more, no less. */
  check(step) {
    agree(Object.keys(step).filter(key => !KEYS.includes(key)), []);
    const before = step.refused && this.state();
    const owner = this.replicas.get(step.on);
    let value, frame, refused;
    try {
      [value, frame] = this.perform(owner, step) ?? [];
    } catch (error) {
      if (!(error instanceof rhapsode.RhapsodeError)) throw error;
      const { code } = error;
      assert.ok(CODES.includes(code), `ErrorCode lacks ${code}`);
      // The store's own error names its path.
      assert.ok(error.cause === undefined && !error.message.includes(this.directory), error.message);
      const fields = Object.entries(error).map(([name, field]) => [snake(name), plain(field, ERROR[name], owner)]);
      refused = { ...Object.fromEntries(fields), code };
    }
    agree([value, refused], [step.is, step.refused]);
    agree(frame, step.frame === undefined ? undefined : this.hex(step.frame));
    if (step.frame !== undefined) this.made.add(step.frame);
    if (before) agree(this.state(), before, "a refusal changed something");
  }

  /** What a refusal must leave alone, here and on disk. */
  state() {
    const own = { Text: "text", DurableText: "view_version" };
    return [
      Array.from(this.replicas.values(), owner =>
        ["snapshot", "claim", own[owner.constructor.name] ?? "limits"].map(name => held(owner, name))),
      readdirSync(this.directory).flatMap(store => saved(join(this.directory, store))),
    ];
  }

  /** Closes every writer that was opened, displaced ones too, before their directory goes. */
  close() {
    for (const writer of this.opened) writer.close();
    rmSync(this.directory, { recursive: true });
  }

  perform(owner, { on, do: method, args = [], with: options = {}, frame }) {
    const [first, ...rest] = args;
    const given = this.options(options, args);
    switch (method) {
      case "new": {
        const [id, exclusiveStation] = rest;
        const [object, domain, generation] = [id].flat().map(BigInt);
        const scope = Array.isArray(id) ? { object, domain, generation } : object;
        this.replicas.set(on, new rhapsode[first](scope, { exclusiveStation, ...given }));
        return;
      }
      case "restore": {
        const [saved, exclusiveStation] = rest;
        this.replicas.set(on, rhapsode[first].restore(this.frame(saved), { exclusiveStation, ...given }));
        return;
      }
      case "create":
      case "open": {
        const [exclusiveStation] = rest, directory = this.store(first);
        const { maxCheckpointBytes, ...manifest } = { ...this.options(this.defaults), ...given };
        manifest.quotas = new Map(manifest.quotas);
        const writer = DurableText[method](directory, manifest, { exclusiveStation, maxCheckpointBytes });
        this.opened.push(writer);
        this.replicas.set(on, writer);
        return;
      }
      case "same": {
        // Both must show their history. Two like refusals would prove nothing.
        const [one, other] = args.map(name =>
          ["snapshot", "claim"].map(history => call(this.replicas.get(name), history)));
        return [isDeepStrictEqual(one, other)];
      }
      case "borrow": return [undefined, FRAMES[first][rest[0]]];
      case "peek": return [plain(rhapsode.peek(this.frame(first)), "Header")];
      case "each": return [plain([...owner], owner instanceof rhapsode.ObservedMap ? "Entry[]" : "bytes[]", owner)];
      case "forge": return [undefined, this.hex(frame)]; // The Rust runner forges it.
      case "files": return [readdirSync(this.store(first)).sort()];
      case "store": {
        const path = join(this.store(first), "checkpoint");
        if (rest.length === 0) return [undefined, readFileSync(path, "hex")];
        if (rest[0] === null) unlinkSync(path);
        else writeFileSync(path, this.frame(rest[0]));
        return;
      }
      case "receive":
      case "changes_since": return call(owner, method, this.frame(first));
      case "set_limits": return call(owner, method, given);
      case "apply_batch": {
        const fields = owner instanceof rhapsode.MultiValueRegister ? ["value"] : ["key", "value"];
        const edits = first.map(([kind, ...operands]) =>
          Object.fromEntries([["kind", kind], ...operands.map((item, i) => [fields[i], latin(item)])]));
        return call(owner, method, edits);
      }
    }
    if (owner instanceof Text) return call(owner, method, ...args);
    if (!(owner instanceof DurableText)) return call(owner, method, ...args.map(latin));
    if (args.length === 0) return call(owner, method);
    const [[document, station, revision], ...edit] = rest;
    return call(owner, method, first, { document: BigInt(document), station, revision: BigInt(revision) }, ...edit);
  }

  options(stated, [store] = []) {
    const special = {
      document: BigInt,
      base: name => this.frame(name),
      max_checkpoint_bytes: max => max === "stored" ? statSync(join(this.store(store), "checkpoint")).size : max,
      limits: limits => this.options(limits),
    };
    return Object.fromEntries(Object.entries(stated).map(([name, value]) =>
      [camel(name), special[name] ? special[name](value) : value]));
  }

  hex(name) {
    assert.ok(Object.hasOwn(this.frames, name), name);
    return this.frames[name];
  }

  frame(name) { return new Uint8Array(Buffer.from(this.hex(name), "hex")); }

  store(name) {
    const path = join(this.directory, name);
    mkdirSync(path, { recursive: true, mode: 0o700 });
    return path;
  }
}

/** Whether this library lacks the type, as it does on Windows, which has no checkpoint store. */
function lacks(type) {
  try {
    if (type === "DurableText") DurableText.open({});
  } catch (error) {
    return error instanceof rhapsode.RhapsodeError && error.code === "UnsupportedPlatform";
  }
  return false;
}

/** What each group holds. Counted in the text, so that no loop can pass over a step. */
function written() {
  let group;
  return Array.from(SCRIPT.matchAll(/"(scenario|do)": "(\w+)/g), ([, key, name]) => {
    if (key === "scenario") group = name;
    return [group, key === "scenario" ? key : name];
  });
}

test("every scenario shows what it states", () => {
  const { defaults, groups, scenarios, mistakes } = JSON.parse(SCRIPT);
  const ran = [], passedOver = [], failures = [];
  for (const { scenario, steps } of [...scenarios, ...mistakes]) {
    const [group] = scenario.split(":");
    for (const { do: method, args } of steps) {
      const made = ["new", "restore"].includes(method) ? args[0] : MAKES[method];
      assert.ok([undefined, groups[group]].includes(made), `${scenario}: ${method}`);
    }
    if (lacks(groups[group])) {
      passedOver.push([group, "scenario"], ...steps.map(step => [group, step.do]));
      continue;
    }
    ran.push([group, "scenario"]);
    const directory = mkdtempSync(join(tmpdir(), "rhapsode-conformance-"));
    const stage = new Stage(directory, defaults, FRAMES[scenario]);
    const wrong = mistakes.some(mistake => mistake.scenario === scenario) ? steps.at(-1) : null;
    try {
      for (const step of steps) {
        const check = () => stage.check(step);
        ran.push([group, step.do]);
        if (step === wrong) assert.throws(check, Mismatch);
        else check();
      }
      assert.deepEqual([...stage.made].sort(), Object.keys(FRAMES[scenario]).sort());
    } catch (error) {
      failures.push(`${scenario}: ${error.message}`);
    } finally {
      stage.close();
    }
  }
  assert.deepEqual(failures, []);
  const here = ([group]) => group !== "durable" || process.platform !== "win32";
  assert.deepEqual([ran.sort(), passedOver.sort()],
    [written().filter(here).sort(), written().filter(step => !here(step)).sort()]);
});
