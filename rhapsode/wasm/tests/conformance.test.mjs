// Runs the in-memory subset of tests/fixtures/conformance.json and all frames.json vectors
// against @rhapsode/wasm, verifying byte-for-byte parity with Rust, Python, Node N-API, and Ruby.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { inspect, isDeepStrictEqual } from "node:util";
import * as rhapsode from "../dist/index.js";

const WASM_BYTES = readFileSync(new URL("../dist/rhapsode_wasm.wasm", import.meta.url));
rhapsode.initSync(WASM_BYTES);

const { Text } = rhapsode;
const fixture = name => readFileSync(new URL(`../../tests/fixtures/${name}`, import.meta.url), "utf8");
const SCRIPT = fixture("conformance.json");
const FRAMES = JSON.parse(fixture("frames.json"));
const DECLARED = readFileSync(new URL("../dist/index.d.ts", import.meta.url), "utf8");
const [ERROR_CODE] = DECLARED.match(/^export type ErrorCode =[^;]+;/m);
const CODES = Array.from(ERROR_CODE.matchAll(/"(\w+)"/g), ([, code]) => code);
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
const MAKES = { create: "DurableText", open: "DurableText", files: "DurableText", store: "DurableText" };

class Mismatch extends Error {}

function agree(shown, stated, why = `${inspect(shown)}, not ${inspect(stated)}`) {
  if (!isDeepStrictEqual(shown, stated)) throw new Mismatch(why);
}

const camel = name => name.replace(/_(.)/g, (_, letter) => letter.toUpperCase());
const snake = name => name.replace(/[A-Z]/g, letter => `_${letter.toLowerCase()}`);
const latin = text => new Uint8Array(Buffer.from(text, "latin1"));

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
    return Object.entries(type === "ElementId" ? fields : record).flatMap(([name, fieldType]) => {
      if (typeof fieldType === "string") return [plain(value[name], fieldType, owner)];
      assert.equal(value[name], fieldType);
      return [];
    });
  }
  assert.equal(typeof value, type === "name" ? "string" : type);
  if (type === "name") {
    assert.equal(value, camel(snake(value)));
    return snake(value);
  }
  if (type !== "number" && type !== "bigint") return value;
  return value > Number.MAX_SAFE_INTEGER ? `0x${value.toString(16)}` : Number(value);
}

function call(owner, name, ...args) {
  const member = owner[camel(name)];
  const type = RETURNS[owner.constructor.name][name];
  const shown = plain(typeof member === "function" ? member.apply(owner, args) : member, type, owner);
  if (type === "frame") return [undefined, shown];
  return type === "Applied" ? shown : [shown];
}

class Stage {
  replicas = new Map();
  made = new Set();

  constructor(frames) {
    this.frames = frames;
  }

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
      const fields = Object.entries(error).map(([name, field]) => [snake(name), plain(field, ERROR[name], owner)]);
      refused = { ...Object.fromEntries(fields), code };
    }
    agree([value, refused], [step.is, step.refused]);
    agree(frame, step.frame === undefined ? undefined : this.hex(step.frame));
    if (step.frame !== undefined) this.made.add(step.frame);
    if (before) agree(this.state(), before, "a refusal changed something");
  }

  state() {
    return Array.from(this.replicas.values(), owner =>
      ["snapshot", "claim", owner instanceof Text ? "text" : "limits"].map(name => call(owner, name)));
  }

  close() {
    for (const owner of this.replicas.values()) owner.close();
  }

  perform(owner, { on, do: method, args = [], with: options = {}, frame }) {
    const [first, ...rest] = args;
    const given = this.options(options);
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
      case "same": {
        const [one, other] = args.map(name =>
          ["snapshot", "claim"].map(history => call(this.replicas.get(name), history)));
        return [isDeepStrictEqual(one, other)];
      }
      case "borrow": return [undefined, FRAMES[first][rest[0]]];
      case "peek": return [plain(rhapsode.peek(this.frame(first)), "Header")];
      case "each": return [plain([...owner], owner instanceof rhapsode.ObservedMap ? "Entry[]" : "bytes[]", owner)];
      case "forge": return [undefined, this.hex(frame)];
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
    return call(owner, method, ...args.map(latin));
  }

  options(stated) {
    const special = {
      document: BigInt,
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
}

function written() {
  let group;
  return Array.from(SCRIPT.matchAll(/"(scenario|do)": "(\w+)/g), ([, key, name]) => {
    if (key === "scenario") group = name;
    return [group, key === "scenario" ? key : name];
  });
}

test("every in-memory conformance scenario and frames.json vector matches @rhapsode/wasm byte-for-byte", () => {
  const { groups, scenarios, mistakes } = JSON.parse(SCRIPT);
  const ran = [], passedOver = [], failures = [];
  for (const { scenario, steps } of [...scenarios, ...mistakes]) {
    const [group] = scenario.split(":");
    for (const { do: method, args } of steps) {
      const made = ["new", "restore"].includes(method) ? args[0] : MAKES[method];
      assert.ok([undefined, groups[group]].includes(made), `${scenario}: ${method}`);
    }
    if (groups[group] === "DurableText") {
      passedOver.push([group, "scenario"], ...steps.map(step => [group, step.do]));
      continue;
    }
    ran.push([group, "scenario"]);
    const stage = new Stage(FRAMES[scenario]);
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
  const inMemory = ([group]) => group !== "durable";
  assert.deepEqual(
    [ran.sort(), passedOver.sort()],
    [written().filter(inMemory).sort(), written().filter(step => !inMemory(step)).sort()],
  );
  assert.ok(ran.length > 0);
});
