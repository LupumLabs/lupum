"use strict";

const native = require("./binding.js");

const ERR_PREFIX = "POLISD_ERR:";

const SCHEMA = "polis.local.v2";
const MAX_REQUEST_BYTES = 1 << 20;
const MAX_ANSWER_BYTES = 4 << 20;
const MAX_PRINCIPAL_BYTES = 64;
const MAX_TOPIC_BYTES = 59;
const MAX_KEY_BYTES = 128;
const MAX_HANDLE_BYTES = 128;
const MAX_PRINCIPALS = 256;
const MAX_MESSAGE_BODY_BYTES = 16 * 1024;

class PolisdError extends Error {
  constructor(message) {
    super(message);
    this.name = new.target.name;
  }
}

class ProtocolError extends PolisdError {
  constructor(message, code) {
    super(message);
    this.code = code;
  }
}

class DeliveryError extends PolisdError {
  constructor(message, fault, protocolCode, ioKind, notTaken) {
    super(message);
    this.fault = fault;
    this.protocolCode = protocolCode ?? null;
    this.ioKind = ioKind ?? null;
    this.notTaken = Boolean(notTaken);
    this.unanswered = !this.notTaken;
  }
}

class NotTakenError extends DeliveryError {
  constructor(message, fault, protocolCode, ioKind) {
    super(message, fault, protocolCode, ioKind, true);
  }
}

class UnansweredError extends DeliveryError {
  constructor(message, fault, protocolCode, ioKind) {
    super(message, fault, protocolCode, ioKind, false);
  }
}

class RefusalError extends PolisdError {
  constructor(message, refusal) {
    super(message);
    this.refusal = refusal;
    this.code = refusal.code;
    this.text = refusal.text;
    this.first = refusal.first;
    this.state = refusal.state;
  }
}

function mapError(err) {
  if (err instanceof PolisdError) {
    return err;
  }
  if (err && typeof err.message === "string" && err.message.startsWith(ERR_PREFIX)) {
    let info;
    try {
      info = JSON.parse(err.message.slice(ERR_PREFIX.length));
    } catch {
      return err;
    }
    if (info.kind === "protocol") {
      return new ProtocolError(info.message || "protocol error", info.code || "unknown");
    }
    if (info.kind === "not_taken") {
      return new NotTakenError(
        info.message || "request not taken",
        info.fault || "unknown",
        info.protocolCode ?? null,
        info.ioKind ?? null,
      );
    }
    if (info.kind === "unanswered") {
      return new UnansweredError(
        info.message || "outcome unknown",
        info.fault || "unknown",
        info.protocolCode ?? null,
        info.ioKind ?? null,
      );
    }
    if (info.kind === "refused" && info.refusal) {
      const refusal = Refusal._fromObject(info.refusal);
      return new RefusalError(info.message || `${refusal.code}: ${refusal.text}`, refusal);
    }
    return new PolisdError(info.message || "polisd error");
  }
  return err;
}

function callSync(fn) {
  try {
    return fn();
  } catch (err) {
    throw mapError(err);
  }
}

async function callAsync(fn) {
  try {
    return await fn();
  } catch (err) {
    throw mapError(err);
  }
}

function toBuffer(data, label) {
  if (Buffer.isBuffer(data)) {
    return data;
  }
  if (data instanceof Uint8Array) {
    return Buffer.from(data.buffer, data.byteOffset, data.byteLength);
  }
  if (typeof data === "string") {
    return Buffer.from(data, "utf8");
  }
  throw new TypeError(`${label} must be a Buffer, Uint8Array, or string`);
}

function principalStr(value) {
  if (value instanceof Principal) {
    return value.value;
  }
  if (typeof value === "string") {
    return value;
  }
  throw new TypeError("principal must be a Principal or string");
}

function topicStr(value) {
  if (value instanceof Topic) {
    return value.value;
  }
  if (typeof value === "string") {
    return value;
  }
  throw new TypeError("topic must be a Topic or string");
}

function keyStr(value) {
  if (value instanceof Idempotency) {
    return value.value;
  }
  if (typeof value === "string") {
    return value;
  }
  throw new TypeError("key must be an Idempotency or string");
}

function threadStr(value) {
  if (value instanceof ThreadRef) {
    return value.value;
  }
  if (typeof value === "string") {
    return value;
  }
  throw new TypeError("thread must be a ThreadRef or string");
}

function cursorStr(value) {
  if (value instanceof Cursor) {
    return value.value;
  }
  if (typeof value === "string") {
    return value;
  }
  throw new TypeError("cursor must be a Cursor or string");
}

function niceNum(value) {
  if (value === undefined || value === null) {
    return undefined;
  }
  if (value instanceof Nice) {
    return value.value;
  }
  if (typeof value === "number") {
    return value;
  }
  throw new TypeError("nice must be a Nice or number");
}

function normalizeSelectors(list) {
  if (list === undefined || list === null) {
    return undefined;
  }
  if (!Array.isArray(list)) {
    throw new TypeError("selectors must be an array");
  }
  return list.map((item) => {
    if (item instanceof Principal) {
      return { agent: item.value };
    }
    if (item instanceof ThreadRef) {
      return item.value;
    }
    if (typeof item === "string") {
      return item;
    }
    if (item && typeof item === "object") {
      if ("agent" in item) {
        return { agent: principalStr(item.agent) };
      }
      if ("thread" in item) {
        return { thread: threadStr(item.thread) };
      }
    }
    return item;
  });
}

class Principal {
  constructor(name) {
    if (typeof name !== "string") {
      throw new TypeError("name must be a string");
    }
    this.value = callSync(() => native.validatePrincipal(name));
    Object.freeze(this);
  }

  toString() {
    return this.value;
  }
}

class Topic {
  constructor(topic) {
    if (typeof topic !== "string") {
      throw new TypeError("topic must be a string");
    }
    this.value = callSync(() => native.validateTopic(topic));
    Object.freeze(this);
  }

  toString() {
    return this.value;
  }
}

class Idempotency {
  constructor(key) {
    if (typeof key !== "string") {
      throw new TypeError("key must be a string");
    }
    this.value = callSync(() => native.validateIdempotency(key));
    Object.freeze(this);
  }

  toString() {
    return this.value;
  }
}

class ThreadRef {
  constructor(value) {
    if (typeof value !== "string") {
      throw new TypeError("value must be a string");
    }
    this.value = callSync(() => native.validateThreadRef(value));
    Object.freeze(this);
  }

  toString() {
    return this.value;
  }
}

class Cursor {
  constructor(value) {
    if (typeof value !== "string") {
      throw new TypeError("value must be a string");
    }
    this.value = callSync(() => native.validateCursor(value));
    Object.freeze(this);
  }

  toString() {
    return this.value;
  }
}

class Nice {
  constructor(value) {
    if (typeof value !== "number") {
      throw new TypeError("value must be a number");
    }
    this.value = callSync(() => native.validateNice(value));
    Object.freeze(this);
  }

  static parse(text) {
    if (typeof text !== "string") {
      throw new TypeError("text must be a string");
    }
    const parsed = callSync(() => native.parseNice(text));
    return new Nice(parsed);
  }

  toString() {
    return String(this.value);
  }
}
Nice.MIN = -20;
Nice.MAX = 19;

class Audience {
  constructor(isAll, recipients) {
    this.isAll = isAll;
    this.recipients = recipients ? Object.freeze(recipients.map((n) => new Principal(n))) : null;
    Object.freeze(this);
  }

  static all() {
    return new Audience(true, null);
  }

  static scoped(names) {
    if (!Array.isArray(names)) {
      throw new TypeError("names must be an array");
    }
    const raw = names.map(principalStr);
    const normalized = callSync(() => native.normalizeRecipients(raw));
    return new Audience(false, normalized);
  }

  static fromCsv(text) {
    if (typeof text !== "string") {
      throw new TypeError("text must be a string");
    }
    const normalized = callSync(() => native.parseRecipientsCsv(text));
    return new Audience(false, normalized);
  }

  includes(who) {
    const p = new Principal(principalStr(who));
    if (this.isAll) {
      return true;
    }
    return this.recipients.some((r) => r.value === p.value);
  }

  _toWire() {
    return this.isAll ? "all" : this.recipients.map((r) => r.value);
  }
}

class Retry {
  constructor(kind, keyValue, requestHex) {
    this.kind = kind;
    this.keyValue = keyValue;
    this.requestHex = requestHex;
    Object.freeze(this);
  }

  static key(key) {
    const spec = JSON.stringify({ kind: "key", value: keyStr(key) });
    const parsed = JSON.parse(callSync(() => native.validateRetry(spec)));
    return new Retry("key", parsed.value, null);
  }

  static request(token) {
    let hex;
    if (typeof token === "string") {
      hex = token;
    } else if (token instanceof Uint8Array || Buffer.isBuffer(token)) {
      if (token.byteLength !== 16) {
        throw new ProtocolError("invalid request identity", "identity");
      }
      hex = Buffer.from(token.buffer, token.byteOffset, token.byteLength).toString("hex");
    } else {
      throw new TypeError("token must be a 16-byte Buffer/Uint8Array or 32-char lowercase hex string");
    }
    const spec = JSON.stringify({ kind: "request", hex });
    const parsed = JSON.parse(callSync(() => native.validateRetry(spec)));
    return new Retry("request", null, parsed.hex);
  }

  _toSpec() {
    return this.kind === "key"
      ? { kind: "key", value: this.keyValue }
      : { kind: "request", hex: this.requestHex };
  }
}

class Capabilities {
  constructor(names = []) {
    if (!Array.isArray(names)) {
      throw new TypeError("names must be an array of capability strings");
    }
    const validated = callSync(() => native.validateCapabilities(names));
    this.names = Object.freeze(validated);
    Object.freeze(this);
  }

  static discover(answer) {
    const buf = toBuffer(answer, "answer");
    const names = callSync(() => native.discoverCapabilities(buf));
    return new Capabilities(names);
  }

  has(name) {
    return this.names.includes(name);
  }

  supports(envelope) {
    if (!(envelope instanceof Envelope)) {
      throw new TypeError("envelope must be an Envelope");
    }
    return envelope.requires.every((req) => this.names.includes(req));
  }
}

class Extension {
  constructor(name, effect, _internal) {
    const spec = _internal ?? { verb: name, name, effect, extraRequires: [] };
    const validated = JSON.parse(
      callSync(() => native.validateExtension(JSON.stringify(spec))),
    );
    this.verb = validated.verb;
    this.name = validated.name;
    this.requires = Object.freeze(validated.requires);
    this.effect = validated.effect;
    this._extraRequires = Object.freeze([...(spec.extraRequires ?? [])]);
    Object.freeze(this);
  }

  static forVerb(verb, name, effect) {
    return new Extension(name, effect, { verb, name, effect, extraRequires: [] });
  }

  withRequirement(extra) {
    if (typeof extra !== "string") {
      throw new TypeError("extra must be a string");
    }
    return new Extension(this.name, this.effect, {
      verb: this.verb,
      name: this.name,
      effect: this.effect,
      extraRequires: [...this._extraRequires, extra],
    });
  }

  _toSpec() {
    return {
      verb: this.verb,
      name: this.name,
      effect: this.effect,
      extraRequires: [...this._extraRequires],
    };
  }
}

class Envelope {
  constructor(bytes, meta, slots = []) {
    this._bytes = Buffer.from(bytes);
    this._slots = Object.freeze([...slots]);
    this.caller = new Principal(meta.caller);
    this.verb = meta.verb;
    this.effect = meta.effect;
    this.identity = meta.identity
      ? meta.identity.kind === "key"
        ? Retry.key(meta.identity.value)
        : Retry.request(meta.identity.hex)
      : null;
    this.requires = Object.freeze([...meta.requires]);
    this.payload = meta.payload;
    Object.freeze(this);
  }

  static decode(data, slots = []) {
    const buf = toBuffer(data, "data");
    const slotSpecs = slots.map((s) => {
      if (!(s instanceof Extension)) {
        throw new TypeError("slots entries must be Extension instances");
      }
      return s._toSpec();
    });
    const meta = JSON.parse(
      callSync(() => native.decodeEnvelope(buf, JSON.stringify(slotSpecs))),
    );
    return new Envelope(buf, meta, slots);
  }

  static forExtension(caller, extension, payload, identity = null) {
    if (!(extension instanceof Extension)) {
      throw new TypeError("extension must be an Extension");
    }
    if (identity !== null && identity !== undefined && !(identity instanceof Retry)) {
      throw new TypeError("identity must be a Retry or null");
    }
    const bytes = callSync(() =>
      native.prepareExtensionEnvelope(
        principalStr(caller),
        JSON.stringify(extension._toSpec()),
        JSON.stringify(payload),
        identity ? JSON.stringify(identity._toSpec()) : null,
      ),
    );
    return Envelope.decode(bytes, [extension]);
  }

  encode() {
    return Buffer.from(this._bytes);
  }

  toJson() {
    return this._bytes.toString("utf8");
  }
}

class Write {
  constructor(spec, summary) {
    this._spec = spec;
    this._summary = summary;
    this.kind = summary.kind;
    Object.freeze(this);
  }

  static _fromSpec(spec) {
    const summary = JSON.parse(
      callSync(() => native.validateWrite(JSON.stringify(spec))),
    );
    return new Write(spec, summary);
  }

  static note(opts) {
    return Write._fromSpec({
      kind: "note",
      to: principalStr(opts.to),
      topic: topicStr(opts.topic),
      body: opts.body,
      nice: niceNum(opts.nice),
      decision: opts.decision ?? false,
      reuse: opts.reuse ?? false,
    });
  }

  static post(opts) {
    return Write._fromSpec({
      kind: "post",
      thread: threadStr(opts.thread),
      body: opts.body,
      nice: niceNum(opts.nice),
      decision: opts.decision ?? false,
      reply: opts.reply ?? null,
      to: opts.to ? opts.to.map(principalStr) : null,
    });
  }

  static ack(opts) {
    return Write._fromSpec({
      kind: "ack",
      thread: threadStr(opts.thread),
      reply: opts.reply,
      body: opts.body,
      to: opts.to ? opts.to.map(principalStr) : null,
    });
  }

  static heartbeat(opts) {
    return Write._fromSpec({
      kind: "heartbeat",
      body: opts.body,
      thread: opts.thread !== undefined ? threadStr(opts.thread) : null,
      reply: opts.reply ?? null,
      to: opts.to ? opts.to.map(principalStr) : null,
      noteTo: opts.noteTo !== undefined ? principalStr(opts.noteTo) : null,
      topic: opts.topic !== undefined ? topicStr(opts.topic) : null,
      reuse: opts.reuse ?? false,
    });
  }

  static read(inbox) {
    return Write._fromSpec({ kind: "read", inbox });
  }

  static announce(opts) {
    const audience =
      opts.audience instanceof Audience
        ? opts.audience._toWire()
        : opts.audience === "all"
          ? "all"
          : Array.isArray(opts.audience)
            ? opts.audience.map(principalStr)
            : opts.audience;
    return Write._fromSpec({
      kind: "announce",
      topic: topicStr(opts.topic),
      audience,
      body: opts.body,
      nice: niceNum(opts.nice),
      forSeconds: opts.forSeconds ?? null,
    });
  }

  static clear(opts) {
    return Write._fromSpec({
      kind: "clear",
      topic: topicStr(opts.topic),
      thread: threadStr(opts.thread),
      source: opts.source,
    });
  }

  static decode(envelope) {
    if (!(envelope instanceof Envelope)) {
      throw new TypeError("envelope must be an Envelope");
    }
    const summary = JSON.parse(callSync(() => native.decodeWrite(envelope.encode())));
    const spec = Write._specFromSummary(summary);
    return new Write(spec, summary);
  }

  static _specFromSummary(summary) {
    if (summary.kind === "post" && summary.destination === "note") {
      return {
        kind: "note",
        to: summary.to,
        topic: summary.topic,
        body: summary.body,
        nice: summary.nice,
        decision: summary.decision,
        reuse: summary.reuse,
      };
    }
    if (summary.kind === "heartbeat" && summary.destination === "note") {
      return {
        kind: "heartbeat",
        body: summary.body,
        noteTo: summary.to,
        topic: summary.topic,
        reuse: summary.reuse,
      };
    }
    return summary;
  }

  prepare(caller, identity) {
    if (!(identity instanceof Retry)) {
      throw new TypeError("identity must be a Retry");
    }
    const bytes = callSync(() =>
      native.prepareWrite(
        JSON.stringify(this._spec),
        principalStr(caller),
        JSON.stringify(identity._toSpec()),
      ),
    );
    return Envelope.decode(bytes);
  }

  toObject() {
    return structuredClone(this._summary);
  }
}

class Query {
  constructor(spec, summary) {
    this._spec = spec;
    this._summary = summary;
    this.kind = summary.kind;
    Object.freeze(this);
  }

  static _fromSpec(spec) {
    const summary = JSON.parse(
      callSync(() => native.validateQuery(JSON.stringify(spec))),
    );
    return new Query(spec, summary);
  }

  static capabilities() {
    return Query._fromSpec({ kind: "capabilities" });
  }

  static resolveClear(opts) {
    return Query._fromSpec({
      kind: "resolve_clear",
      key: keyStr(opts.key),
      topic: topicStr(opts.topic),
    });
  }

  static board(opts = {}) {
    return Query._fromSpec({
      kind: "board",
      topic: opts.topic !== undefined ? topicStr(opts.topic) : null,
      expired: opts.expired ?? false,
      seals: opts.seals ?? false,
      before: opts.before !== undefined ? cursorStr(opts.before) : null,
    });
  }

  static inspect(opts) {
    return Query._fromSpec({
      kind: "inspect",
      thread: threadStr(opts.thread),
      start: opts.start !== undefined ? cursorStr(opts.start) : null,
      from: opts.from !== undefined ? cursorStr(opts.from) : null,
      tail: opts.tail ?? null,
      seals: opts.seals ?? false,
    });
  }

  static inbox(opts = {}) {
    return Query._fromSpec({
      kind: "inbox",
      start: opts.start !== undefined ? cursorStr(opts.start) : null,
      since: opts.since !== undefined ? cursorStr(opts.since) : null,
      skip: opts.skip ?? null,
      focus: opts.focus ?? false,
      only: normalizeSelectors(opts.only) ?? null,
      mute: normalizeSelectors(opts.mute) ?? null,
      min: opts.min ?? null,
      urgent: opts.urgent ?? false,
      all: opts.all ?? false,
      notices: opts.notices ?? false,
      seals: opts.seals ?? false,
      receipt: opts.receipt ?? false,
      delivery: opts.delivery ?? "mail",
    });
  }

  static watch(opts = {}) {
    return Query._fromSpec({
      kind: "watch",
      start: opts.start !== undefined ? cursorStr(opts.start) : null,
      since: opts.since !== undefined ? cursorStr(opts.since) : null,
      focus: opts.focus ?? false,
      only: normalizeSelectors(opts.only) ?? null,
      mute: normalizeSelectors(opts.mute) ?? null,
      min: opts.min ?? null,
      urgent: opts.urgent ?? false,
    });
  }

  static resume(opts) {
    return Query._fromSpec({
      kind: "resume",
      maxBytes: opts.maxBytes,
      thread: opts.thread !== undefined ? threadStr(opts.thread) : null,
      since: opts.since !== undefined ? cursorStr(opts.since) : null,
      at: opts.at !== undefined ? cursorStr(opts.at) : null,
    });
  }

  static decode(envelope) {
    if (!(envelope instanceof Envelope)) {
      throw new TypeError("envelope must be an Envelope");
    }
    const summary = JSON.parse(callSync(() => native.decodeQuery(envelope.encode())));
    const p = summary.payload || {};
    let spec;
    if (summary.kind === "inbox") {
      const delivery = p.delivery ?? "mail";
      const receipt = p.peek !== true;
      spec = {
        kind: "inbox",
        start: p.start ?? null,
        since: p.since ?? null,
        skip: p.skip ?? null,
        focus: p.view === "focus",
        only: p.view && typeof p.view === "object" ? (p.view.only ?? null) : null,
        mute: p.view && typeof p.view === "object" ? (p.view.mute ?? null) : null,
        min: p.view && typeof p.view === "object" ? (p.view.min ?? null) : null,
        urgent: p.urgent ?? false,
        all: p.all ?? false,
        notices: p.notices ?? false,
        seals: p.seals ?? false,
        receipt,
        delivery,
      };
    } else if (summary.kind === "watch") {
      spec = {
        kind: "watch",
        start: p.start ?? null,
        since: p.since ?? null,
        focus: p.view === "focus",
        only: p.view && typeof p.view === "object" ? (p.view.only ?? null) : null,
        mute: p.view && typeof p.view === "object" ? (p.view.mute ?? null) : null,
        min: p.view && typeof p.view === "object" ? (p.view.min ?? null) : null,
        urgent: p.urgent ?? false,
      };
    } else if (summary.kind === "resume") {
      spec = {
        kind: "resume",
        maxBytes: p.max_bytes,
        thread: p.thread ?? null,
        since: p.since ?? null,
        at: p.at ?? null,
      };
    } else {
      spec = { kind: summary.kind, ...p };
    }
    return new Query(spec, summary);
  }

  prepare(caller) {
    const bytes = callSync(() =>
      native.prepareQuery(JSON.stringify(this._spec), principalStr(caller)),
    );
    return Envelope.decode(bytes);
  }

  toObject() {
    return structuredClone(this._summary);
  }
}

class Receipt {
  constructor(obj) {
    this.thread = obj.thread;
    this.entry = obj.entry;
    this.duplicate = Boolean(obj.duplicate);
    this.reused = Boolean(obj.reused);
    this.sealed = Boolean(obj.sealed);
    this.state = obj.state;
    this.faults = Object.freeze([...(obj.faults ?? [])]);
    Object.freeze(this);
  }

  toObject() {
    return {
      thread: this.thread,
      entry: this.entry,
      duplicate: this.duplicate,
      reused: this.reused,
      sealed: this.sealed,
      state: structuredClone(this.state),
      faults: [...this.faults],
    };
  }
}

class Refusal {
  constructor(code, text, _internal) {
    if (_internal) {
      this.code = _internal.code;
      this.text = _internal.text;
      this.first = _internal.first ?? null;
      this.state = _internal.state ?? null;
      this._encoded = null;
      Object.freeze(this);
      return;
    }
    if (typeof code !== "string" || typeof text !== "string") {
      throw new TypeError("code and text must be strings");
    }
    const encoded = callSync(() => native.encodeRefusal(code, text));
    this.code = code;
    this.text = text;
    this.first = null;
    this.state = null;
    this._encoded = Buffer.from(encoded);
    Object.freeze(this);
  }

  static _fromObject(obj) {
    return new Refusal(obj.code, obj.text, obj);
  }

  encode() {
    if (this._encoded) {
      return Buffer.from(this._encoded);
    }
    return callSync(() => native.encodeRefusal(this.code, this.text));
  }

  toObject() {
    return {
      code: this.code,
      text: this.text,
      first: this.first ? { ...this.first } : null,
      state: structuredClone(this.state),
    };
  }
}

class Reply {
  constructor(obj) {
    this.kind = obj.kind;
    this.capabilities = obj.capabilities ? new Capabilities(obj.capabilities) : null;
    this.receipt = obj.receipt ? new Receipt(obj.receipt) : null;
    this.clearTarget = obj.clearTarget ? Object.freeze({ ...obj.clearTarget }) : null;
    this.data = obj.kind === "data" ? obj.data : null;
    this.refusal = obj.refusal ? Refusal._fromObject(obj.refusal) : null;
    Object.freeze(this);
  }

  static decode(request, data) {
    if (!(request instanceof Envelope)) {
      throw new TypeError("request must be an Envelope");
    }
    const buf = toBuffer(data, "data");
    const slotSpecs = request._slots.map((s) => s._toSpec());
    const parsed = JSON.parse(
      callSync(() => native.decodeReply(request.encode(), buf, JSON.stringify(slotSpecs))),
    );
    return new Reply(parsed);
  }

  toObject() {
    return {
      kind: this.kind,
      capabilities: this.capabilities ? [...this.capabilities.names] : null,
      receipt: this.receipt ? this.receipt.toObject() : null,
      clearTarget: this.clearTarget ? { ...this.clearTarget } : null,
      data: this.kind === "data" ? structuredClone(this.data) : null,
      refusal: this.refusal ? this.refusal.toObject() : null,
    };
  }
}

class UnixDoor {
  constructor(handle) {
    this._handle = handle;
  }

  static open(stateDir) {
    if (typeof stateDir !== "string") {
      throw new TypeError("stateDir must be a string path");
    }
    const handle = callSync(() => native.NativeUnixDoor.open(stateDir));
    return new UnixDoor(handle);
  }

  async listens(timeoutMs = 5000) {
    await callAsync(() => this._handle.listens(timeoutMs));
  }

  async exchange(frame, timeoutMs = 5000) {
    const buf = toBuffer(frame, "frame");
    return await callAsync(() => this._handle.exchange(buf, timeoutMs));
  }

  close() {
    callSync(() => this._handle.close());
  }
}

class Client {
  constructor(handle) {
    this._handle = handle;
    this.caller = new Principal(handle.caller);
  }

  static async connect(doorOrPath, caller, timeoutMs = 5000) {
    const who = principalStr(caller);
    const handle = await callAsync(() => {
      if (doorOrPath instanceof UnixDoor) {
        return native.NativeClient.connectDoor(doorOrPath._handle, who, timeoutMs);
      }
      if (typeof doorOrPath === "string") {
        return native.NativeClient.connectPath(doorOrPath, who, timeoutMs);
      }
      throw new TypeError("door must be a UnixDoor or string path");
    });
    return new Client(handle);
  }

  get capabilities() {
    const names = callSync(() => this._handle.capabilities());
    return new Capabilities(names);
  }

  async submit(envelope, timeoutMs = 5000) {
    if (!(envelope instanceof Envelope)) {
      throw new TypeError("envelope must be an Envelope");
    }
    const slotSpecs = envelope._slots.map((s) => s._toSpec());
    const raw = await callAsync(() =>
      this._handle.submit(envelope.encode(), JSON.stringify(slotSpecs), timeoutMs),
    );
    return new Reply(JSON.parse(raw));
  }

  async query(query, timeoutMs = 5000) {
    if (!(query instanceof Query)) {
      throw new TypeError("query must be a Query");
    }
    const envelope = query.prepare(this.caller);
    return await this.submit(envelope, timeoutMs);
  }

  async write(write, identity, timeoutMs = 5000) {
    if (!(write instanceof Write)) {
      throw new TypeError("write must be a Write");
    }
    if (!(identity instanceof Retry)) {
      throw new TypeError("identity must be a Retry");
    }
    const envelope = write.prepare(this.caller, identity);
    return await this.submit(envelope, timeoutMs);
  }

  close() {
    callSync(() => this._handle.close());
  }
}

module.exports = {
  SCHEMA,
  MAX_REQUEST_BYTES,
  MAX_ANSWER_BYTES,
  MAX_PRINCIPAL_BYTES,
  MAX_TOPIC_BYTES,
  MAX_KEY_BYTES,
  MAX_HANDLE_BYTES,
  MAX_PRINCIPALS,
  MAX_MESSAGE_BODY_BYTES,
  PolisdError,
  ProtocolError,
  DeliveryError,
  NotTakenError,
  UnansweredError,
  RefusalError,
  Principal,
  Topic,
  Idempotency,
  ThreadRef,
  Cursor,
  Nice,
  Audience,
  Retry,
  Capabilities,
  Extension,
  Envelope,
  Write,
  Query,
  Receipt,
  Refusal,
  Reply,
  UnixDoor,
  Client,
};
