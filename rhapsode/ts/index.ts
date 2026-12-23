import { types } from "node:util";

const targets: Record<string, string> = require("./target.json");
const host = `${process.platform}-${process.arch}`;
if (!Object.hasOwn(targets, host)) {
  throw new Error(`Rhapsode has no addon for ${host}. Available builds: ${Object.keys(targets).join(", ")}`);
}
const native = require(`./${targets[host]}`);

function fields<T extends object>(input: T, names: readonly string[]): T {
  if (typeof input !== "object" || input === null || Array.isArray(input)) {
    throw new TypeError("expected a record");
  }
  const prototype = Object.getPrototypeOf(input);
  if (types.isProxy(input) || (prototype !== Object.prototype && prototype !== null)) {
    throw new TypeError("expected a plain record");
  }
  for (const name of names) {
    if (name in input && !Object.hasOwn(input, name)) {
      throw new TypeError(`inherited field ${name}`);
    }
  }
  const result = Object.create(null);
  for (const name of Reflect.ownKeys(input)) {
    if (typeof name !== "string" || !names.includes(name)) {
      throw new TypeError(`expected only ${names.join(", ")}`);
    }
    const descriptor = Object.getOwnPropertyDescriptor(input, name);
    if (!descriptor || !Object.hasOwn(descriptor, "value")) {
      throw new TypeError("expected data properties");
    }
    result[name] = descriptor.value;
  }
  return result;
}

function bytes(value: Uint8Array): Uint8Array {
  if (!types.isUint8Array(value)) throw new TypeError("expected Uint8Array");
  // A detached or out-of-bounds view otherwise looks like a valid empty key.
  Uint8Array.prototype.values.call(value);
  return value;
}

/** @internal */
class Recovery {
  constructor(readonly frame: Uint8Array) {}
}

export interface WriterOptions {
  /** Assert exclusive assignment for this object, including across processes. */
  readonly exclusiveStation: number;
}

export interface TextOptions extends WriterOptions {
  /** Counts retained Unicode scalars, including tombstones. */
  readonly maxRetained?: number;
}

const MAX_RETAINED = 1_000_000;

/** Scalar offsets and half-open ranges. No Unicode normalization is applied. */
export class Text {
  readonly #handle: unknown;
  readonly document: bigint;
  readonly writerStation: number;
  readonly maxRetained: number;

  constructor(document: bigint, options: TextOptions);
  /** @internal */
  constructor(document: Recovery, options: TextOptions);
  constructor(document: bigint | Recovery, options: TextOptions) {
    const { exclusiveStation, maxRetained = MAX_RETAINED } =
      fields(options, ["exclusiveStation", "maxRetained"]);
    this.#handle = document instanceof Recovery
      ? native.openText(bytes(document.frame), exclusiveStation, maxRetained, true)
      : native.openText(document, exclusiveStation, maxRetained, false);
    this.document = native.document(this.#handle);
    this.writerStation = exclusiveStation;
    this.maxRetained = maxRetained;
    Object.freeze(this);
  }

  /** Use a fresh station or its latest durable state. */
  static restore(snapshot: Uint8Array, options: TextOptions): Text {
    return new Text(new Recovery(snapshot), options);
  }

  get length(): number { return native.length(this.#handle); }
  text(): string { return native.text(this.#handle); }
  insert(offset: number, text: string): Uint8Array { return this.replace(offset, offset, text); }
  delete(start: number, end: number): Uint8Array { return this.replace(start, end, ""); }
  /** Edit a range and return the change for peers. */
  replace(start: number, end: number, text: string): Uint8Array {
    return native.replace(this.#handle, start, end, text);
  }
  snapshot(): Uint8Array { return native.textSnapshot(this.#handle); }
  /** Describe the held history. Resend after losing contact or changes. */
  claim(): Uint8Array { return native.textClaim(this.#handle); }
  /** Answer a peer's claim with the history it lacks. */
  changesSince(claim: Uint8Array): Uint8Array {
    return native.textChangesSince(this.#handle, bytes(claim));
  }
  /** Merge a peer's change or snapshot. */
  receive(frame: Uint8Array): void { native.textReceive(this.#handle, bytes(frame)); }
}

export interface Identity {
  readonly object: bigint;
  readonly domain: bigint;
  readonly generation: bigint;
}

export interface ElementId {
  readonly identity: Identity;
  readonly station: number;
  readonly counter: bigint;
}

export interface Limits {
  readonly liveBindings: number;
  readonly contextStations: number;
  readonly contextExceptions: number;
}

export interface CollectionOptions extends WriterOptions {
  readonly limits?: Partial<Limits>;
}

export interface SyncOptions {
  readonly deltaDotVisits?: number;
  /** Ceilings on the response. Omitted ones are the owner's current limits. */
  readonly output?: Partial<Limits>;
}

export interface Applied {
  readonly change: Uint8Array;
  readonly events: readonly ElementId[];
}

export interface ReceiveReceipt {
  readonly identity: Identity;
  readonly changed: boolean;
}

export interface SyncResponse {
  readonly mode: "delta" | "fullState";
  readonly change: Uint8Array;
}

const defaults: Limits = { liveBindings: 16_384, contextStations: 1_024, contextExceptions: 65_536 };

function limits(value: Partial<Limits> = {}, base = defaults): Limits {
  const { liveBindings = base.liveBindings, contextStations = base.contextStations,
          contextExceptions = base.contextExceptions } =
    fields(value, ["liveBindings", "contextStations", "contextExceptions"]);
  return Object.freeze({ liveBindings, contextStations, contextExceptions });
}

function counts(l: Limits) {
  return [l.liveBindings, l.contextStations, l.contextExceptions] as const;
}

let handleOf: (owner: Collection) => unknown;

abstract class Collection {
  readonly #handle: unknown;
  static { handleOf = owner => owner.#handle; }
  #limits: Limits;
  readonly identity: Identity;
  readonly writerStation: number;

  /** @internal */
  protected constructor(family: "register" | "set", source: Identity | bigint | Recovery,
                        options: CollectionOptions) {
    const config = fields(options, ["exclusiveStation", "limits"]);
    this.writerStation = config.exclusiveStation;
    this.#limits = limits(config.limits);
    const args = [this.writerStation, ...counts(this.#limits)] as const;
    if (source instanceof Recovery) {
      const resume = family === "register" ? native.resumeRegister : native.resumeSet;
      this.#handle = resume(bytes(source.frame), ...args);
    } else {
      const id = typeof source === "bigint" ? { object: source, domain: 0n, generation: 0n }
        : fields(source, ["object", "domain", "generation"]);
      this.#handle = native[family](id.object, id.domain, id.generation, ...args);
    }
    this.identity = Object.freeze(native.identity(this.#handle));
    Object.freeze(this);
  }

  get limits(): Limits { return this.#limits; }

  /** Adjust selected ceilings. Rejected tightening leaves the old limits intact. */
  setLimits(update: Partial<Limits>): void {
    const next = limits(update, this.#limits);
    native.setLimits(this.#handle, ...counts(next));
    this.#limits = next;
  }

  snapshot(): Uint8Array { return native.snapshot(this.#handle); }
  claim(): Uint8Array { return native.claim(this.#handle); }

  changesSince(claim: Uint8Array, options: SyncOptions = {}): SyncResponse {
    const { deltaDotVisits = 65_536, output } = fields(options, ["deltaDotVisits", "output"]);
    const policy = limits(output, this.#limits);
    return native.changesSince(this.#handle, bytes(claim), deltaDotVisits, ...counts(policy));
  }

  /** Merge a peer's change or snapshot under the current admission policy. */
  receive(frame: Uint8Array): ReceiveReceipt {
    return { identity: this.identity, changed: native.receive(this.#handle, bytes(frame)) };
  }
}

export interface Version {
  readonly element: ElementId;
  readonly value: Uint8Array;
}

export type RegisterRead =
  | { readonly kind: "empty" }
  | ({ readonly kind: "one" } & Version)
  | { readonly kind: "concurrent"; readonly versions: number };

export type RegisterEdit =
  | { readonly kind: "assign"; readonly value: Uint8Array }
  | { readonly kind: "clear" };

export type SetEdit = { readonly kind: "insert" | "remove"; readonly key: Uint8Array };

const MAX_BATCH = 1_024;

// Allocate every JS receipt field before dispatch. Object literals define own
// properties even when application prototypes have setters for the same names.
function apply(owner: Collection, edits: readonly unknown[], max: number): Applied {
  const counters = new BigUint64Array(edits.length);
  const slots = { __proto__: null, length: edits.length };
  const events = Array.from(slots, () => ({
    identity: owner.identity, station: owner.writerStation, counter: 0n,
  }));
  const change: Uint8Array = native.batch(handleOf(owner), edits, max, counters);
  for (let i = 0; i < events.length; ++i) events[i].counter = counters[i];
  return { change, events };
}

function batch<E, T>(owner: Collection, edits: readonly E[], max: number,
                     parse: (edit: E) => T, validate: (entry: T) => void): Applied {
  if (!Array.isArray(edits)) throw new TypeError("expected an array of edits");
  if (typeof max !== "number") throw new TypeError("expected maxOperations");
  if (!Number.isInteger(max) || max < 0 || max > MAX_BATCH) {
    throw new RangeError("maxOperations must be an integer from 0 to 1024");
  }
  const length = edits.length;
  // A Proxy can report any length.
  if (!Number.isSafeInteger(length) || length < 0) throw new TypeError("expected an array of edits");
  if (length > max) {
    throw Object.assign(new Error(`BatchOperations requires ${length}, limit is ${max}`), {
      code: "ERR_RHAPSODE_LIMIT_EXCEEDED", resource: "batchOperations", limit: max,
      required: BigInt(length),
    });
  }
  const slots = { __proto__: null, length };
  const parsed = Array.from(slots, (_, i) => parse(edits[i]));
  // Validate views after all user-controlled property access has finished.
  for (const entry of parsed) validate(entry);
  return apply(owner, parsed, max);
}

export class MultiValueRegister extends Collection {
  constructor(identity: Identity | bigint, options: CollectionOptions);
  /** @internal */
  constructor(identity: Recovery, options: CollectionOptions);
  constructor(identity: Identity | bigint | Recovery, options: CollectionOptions) {
    super("register", identity, options);
  }

  static restore(snapshot: Uint8Array, options: CollectionOptions): MultiValueRegister {
    return new MultiValueRegister(new Recovery(snapshot), options);
  }

  read(): RegisterRead { return native.read(handleOf(this)); }
  versions(): readonly Version[] { return native.versions(handleOf(this)); }
  assign(value: Uint8Array): Applied { return apply(this, [bytes(value)], 1); }
  clear(): Applied { return apply(this, [null], 1); }

  applyBatch(edits: readonly RegisterEdit[], maxOperations = MAX_BATCH): Applied {
    return batch(this, edits, maxOperations, edit => {
      const op = fields(edit, ["kind", "value"]);
      if (op.kind === "clear" && !Object.hasOwn(op, "value")) return null;
      if (op.kind === "assign" && op.value !== null) return op.value;
      throw new TypeError("expected a register assignment or clear");
    }, value => { if (value !== null) bytes(value); });
  }
}

export class ObservedSet extends Collection {
  constructor(identity: Identity | bigint, options: CollectionOptions);
  /** @internal */
  constructor(identity: Recovery, options: CollectionOptions);
  constructor(identity: Identity | bigint | Recovery, options: CollectionOptions) {
    super("set", identity, options);
  }

  static restore(snapshot: Uint8Array, options: CollectionOptions): ObservedSet {
    return new ObservedSet(new Recovery(snapshot), options);
  }

  get size(): number { return native.size(handleOf(this)); }
  has(key: Uint8Array): boolean { return native.contains(handleOf(this), bytes(key)); }
  keys(): readonly Uint8Array[] { return native.keys(handleOf(this)); }
  additions(key: Uint8Array): readonly ElementId[] { return native.additions(handleOf(this), bytes(key)); }
  insert(key: Uint8Array): Applied { return apply(this, [[true, bytes(key)]], 1); }
  remove(key: Uint8Array): Applied { return apply(this, [[false, bytes(key)]], 1); }

  applyBatch(edits: readonly SetEdit[], maxOperations = MAX_BATCH): Applied {
    return batch(this, edits, maxOperations, edit => {
      const { kind, key } = fields(edit, ["kind", "key"]);
      if (kind !== "insert" && kind !== "remove") throw new TypeError("expected set insert or remove");
      return [kind === "insert", key] as const;
    }, pair => bytes(pair[1]));
  }
}

export interface DurableOptions extends TextOptions {
  readonly directory: string;
  readonly maxCheckpointBytes: number;
  readonly document: bigint;
  readonly operationLimit: number;
  readonly quotas: readonly (readonly [station: number, insertions: number])[];
  readonly base?: Uint8Array;
}

export interface ViewVersion {
  readonly document: bigint;
  readonly station: number;
  readonly revision: bigint;
}

export interface Receipt {
  readonly operation: number;
  readonly station: number;
  readonly debit: number;
  readonly firstCounter: bigint | null;
}

/** Synchronous Unix file store. Use a Node worker for blocking disk operations. */
export class DurableText {
  readonly #handle: unknown;

  private constructor(create: boolean, options: DurableOptions) {
    if (typeof native.durableStart !== "function") {
      throw Object.assign(new Error("DurableText requires a Unix file store"), {
        code: "ERR_RHAPSODE_UNSUPPORTED_PLATFORM",
      });
    }
    const { directory, maxCheckpointBytes, document, exclusiveStation, maxRetained = MAX_RETAINED,
            operationLimit, quotas, base } = fields(options, [
      "directory", "maxCheckpointBytes", "document", "exclusiveStation", "maxRetained",
      "operationLimit", "quotas", "base",
    ]);
    this.#handle = native.durableStart(create, directory, maxCheckpointBytes, document,
      exclusiveStation, maxRetained, operationLimit, quotas, base === undefined ? undefined : bytes(base));
    Object.freeze(this);
  }

  static create(options: DurableOptions): DurableText { return new DurableText(true, options); }
  static open(options: DurableOptions): DurableText { return new DurableText(false, options); }

  viewVersion(): ViewVersion { return native.durableView(this.#handle); }
  text(): string { return native.durableText(this.#handle); }
  snapshot(): Uint8Array { return native.durableSnapshot(this.#handle); }
  /** Describe the committed history. Resend after losing contact or changes. */
  claim(): Uint8Array { return native.durableClaim(this.#handle); }
  /** Answer a peer's claim with the committed history it lacks. */
  changesSince(claim: Uint8Array): Uint8Array {
    return native.durableChangesSince(this.#handle, bytes(claim));
  }
  /** Commit an authenticated peer's change or snapshot under the same manifest. */
  receive(frame: Uint8Array): void { native.durableReceive(this.#handle, bytes(frame)); }
  reload(): void { native.durableReload(this.#handle); }
  close(): void { native.durableClose(this.#handle); }

  insert(operation: number, view: ViewVersion, offset: number, text: string): Receipt {
    return this.replace(operation, view, offset, offset, text);
  }
  delete(operation: number, view: ViewVersion, start: number, end: number): Receipt {
    return this.replace(operation, view, start, end, "");
  }
  replace(operation: number, view: ViewVersion, start: number, end: number, text: string): Receipt {
    const { document, station, revision } = fields(view, ["document", "station", "revision"]);
    return native.durableEdit(this.#handle, false, operation, document, station, revision, start, end, text,
      { operation, station, debit: 0, firstCounter: null });
  }
  /** Resolve a request using its original view, range and exact replacement. */
  receipt(operation: number, view: ViewVersion, start: number, end: number, text: string): Receipt | null {
    const { document, station, revision } = fields(view, ["document", "station", "revision"]);
    return native.durableEdit(this.#handle, true, operation, document, station, revision, start, end, text,
      { operation, station, debit: 0, firstCounter: null });
  }
}
