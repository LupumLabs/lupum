/// <reference lib="esnext.disposable" preserve="true" />
import { types } from "node:util";

const targets: Record<string, string> = require("./target.json");
const host = `${process.platform}-${process.arch}`;
if (!Object.hasOwn(targets, host)) {
  throw new Error(`Rhapsode has no addon for ${host}. Available builds: ${Object.keys(targets).join(", ")}`);
}
const native = require(`./${targets[host]}`);
const { defineProperty } = Object;

/** Own fields, of a name and a value by turns, whatever setters an application gives prototypes. */
function define<T extends object>(out: T, fields: readonly unknown[]): T {
  for (let i = 0; i < fields.length; i += 2) {
    defineProperty(out, fields[i] as string,
      { __proto__: null, value: fields[i + 1], writable: true, enumerable: true, configurable: true } as PropertyDescriptor);
  }
  return out;
}

/** Why a call was refused. The packages for other languages use the same names. */
export type ErrorCode =
  // Of a frame.
  | "InvalidFormat" | "ChecksumMismatch" | "UnknownVersion" | "UnknownFamily" | "UnknownKind" | "Unexpected"
  | "BufferUnavailable"
  // Of a replica.
  | "InvalidRange" | "LimitExceeded" | "DocumentMismatch" | "ScopeMismatch" | "WriterBehind" | "Conflict"
  | "Premature" | "HistoryGap" | "InvalidRank" | "Unplaced" | "CounterExhausted" | "ChangeUnavailable"
  | "DeltaUnavailable" | "SameDocument"
  // Of coordinate conversions.
  | "ScalarOutOfBounds" | "Utf16OutOfBounds" | "InvalidUtf16Boundary"
  | "Utf8OutOfBounds" | "InvalidUtf8Boundary" | "LineOutOfBounds" | "ColumnOutOfBounds"
  // Of a manifest and the histories under it.
  | "RosterSize" | "OperationLimit" | "NotEnrolled" | "QuotaExceeded" | "BaseMismatch"
  // Of a durable text.
  | "AlreadyInitialized" | "MissingCheckpoint" | "ManifestMismatch" | "CheckpointBehind" | "InconsistentHistory"
  | "QuotaExhausted" | "JournalFull" | "RevisionExhausted" | "OperationReused" | "OutOfOrder"
  | "ViewMismatch" | "ViewChanged" | "OpenFailed" | "LoadFailed" | "OutcomeUnknown" | "Stale" | "Inactive"
  | "Closed" | "UnsupportedPlatform";

let refusal: (message: string, ...fields: unknown[]) => RhapsodeError;
// All refusals made. They are kept with the addon, which makes its own with the class that it was
// first given, while a test runner can load this file anew.
if (!Object.hasOwn(native, "refusals")) define(native, ["refusals", new WeakSet()]);
const refusals: WeakSet<object> = native.refusals;

/** A refusal of a replica or its store. Only the fields that describe its `code` are present. A wrong
 * argument is a `TypeError` or `RangeError` instead. */
export class RhapsodeError extends Error {
  static {
    refusal = (message, ...fields) => {
      const made = define(new RhapsodeError(message), fields);
      refusals.add(made);
      return made;
    };
    defineProperty(this.prototype, "name",
      { __proto__: null, value: "RhapsodeError", writable: true, configurable: true } as PropertyDescriptor);
  }

  /** Holds for every error that this package made, however often it was loaded, and for no other. */
  static [Symbol.hasInstance](value: unknown): value is RhapsodeError {
    return refusals.has(value as object);
  }

  /** Why the call was refused. */
  declare readonly code: ErrorCode;
  /** Which of the `CollectionLimits` of a register, set or map would be exceeded. */
  declare readonly resource?: "live" | "stations" | "runs" | "keys" | "versions";
  /** The limit that would be exceeded. */
  declare readonly limit?: number;
  /** What the refused call needs of it, or a lower bound of that. */
  declare readonly required?: bigint;
  /** The station that is behind, has a gap or has no event left, or that made the event of `counter`. */
  declare readonly station?: number;
  /** The last event of this station that the replica knows. */
  declare readonly held?: bigint;
  /** The last event of this station that the frame knows. */
  declare readonly incoming?: bigint;
  /** With `station`, the event at which a change builds on history that the replica lacks. */
  declare readonly counter?: bigint;
  /** The start of the invalid range. */
  declare readonly start?: number;
  /** The end of the invalid range. */
  declare readonly end?: number;
  /** The length of the text that the range is invalid for. */
  declare readonly length?: number;
  /** The scope of the replica. */
  declare readonly expected?: Scope;
  /** The scope of the frame. */
  declare readonly received?: Scope;
  /** The event that two histories disagree on. */
  declare readonly element?: ElementId;

  // No value has this field. It keeps the type from fitting other errors, which `instanceof` refuses.
  declare private readonly made: never;
  private constructor(message: string) { super(message); }
}

function concatChunks(chunks: readonly (readonly unknown[])[]): unknown[] {
  const out: unknown[] = [];
  let idx = 0;
  for (let c = 0; c < chunks.length; c++) {
    const chunk = chunks[c];
    for (let i = 0; i < chunk.length; i++) {
      defineProperty(out, idx++,
        { __proto__: null, value: chunk[i], writable: true, enumerable: true, configurable: true } as PropertyDescriptor);
    }
  }
  return out;
}

native.setMakers(
  (...fields: unknown[]) => define({}, fields),
  (...items: unknown[]) => items,
  refusal!,
  concatChunks,
);

const sourceOf = Function.prototype.toString;
const OBJECT = sourceOf.call(Object);

/** Whether this is the `Object.prototype` of any realm. A test runner can load this file in a realm for
 * each test, while the addon makes its records in that of the first. */
function isRoot(prototype: object): boolean {
  if (prototype === Object.prototype) return true;
  if (types.isProxy(prototype)) return false;
  const made = Object.getOwnPropertyDescriptor(prototype, "constructor")?.value;
  // No other function has this source, and nothing can change the prototype that it names.
  return typeof made === "function" && sourceOf.call(made) === OBJECT && made.prototype === prototype;
}

function fields<T extends object>(input: T, names: readonly string[]): T {
  if (typeof input !== "object" || input === null || Array.isArray(input)) {
    throw new TypeError("expected a record");
  }
  const prototype = types.isProxy(input) ? input : Object.getPrototypeOf(input);
  if (prototype !== null && !isRoot(prototype)) throw new TypeError("expected a plain record");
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

/** An unknown argument could be meant as a limit, so it is refused, as an unknown field is. */
function sole(given: IArguments): void {
  if (given.length > 1) throw new TypeError("expected one argument");
}

function bytes(value: Uint8Array): Uint8Array {
  if (!types.isUint8Array(value)) throw new TypeError("expected Uint8Array");
  // A detached or out-of-bounds view otherwise looks like a valid empty key.
  Uint8Array.prototype.values.call(value);
  return value;
}

const MAX_STATIONS = 65_536;
/** The size of a genuine Map, whatever a subclass says it is. */
const mapSize = Object.getOwnPropertyDescriptor(Map.prototype, "size")!.get!;

/** @internal */
class Recovery {
  constructor(readonly frame: Uint8Array) {}
}

/** What every replica that edits needs. */
export interface WriterOptions {
  /** Assert exclusive assignment for this object, including across processes. */
  readonly exclusiveStation: number;
}

/** One sequential visible edit returned by `Text.receiveDelta` or `DurableText.receiveDelta`. */
export type TextDelta =
  | { readonly kind: "delete"; readonly start: number; readonly end: number }
  | { readonly kind: "insert"; readonly offset: number; readonly text: string };

/** Which side of an insertion at a boundary a sticky anchor prefers. */
export type AnchorBias = "left" | "right";

/** A 0-based LF line and Unicode scalar column coordinate. */
export interface LineCol {
  readonly line: number;
  readonly column: number;
}

/** Options for `compactSnapshot` generation rollover. */
export interface CompactOptions {
  /** Shared seed station owning the compacted base snapshot. */
  readonly seedStation: number;
  /** Retained-character limit for the compacted snapshot. Defaults to the source replica's limit. */
  readonly maxRetained?: number;
}

/** Membership delta returned by `ObservedSet.receiveDelta`. */
export interface SetDelta {
  readonly added: readonly Uint8Array[];
  readonly removed: readonly Uint8Array[];
}

/** One changed key in `MapDelta`. */
export interface MapKeyDelta {
  readonly key: Uint8Array;
  readonly change: Read;
}

/** Per-key delta returned by `ObservedMap.receiveDelta`. */
export interface MapDelta {
  readonly changes: readonly MapKeyDelta[];
}

/** How to start or restore a `Text`. */
export interface TextOptions extends WriterOptions {
  /** Most characters to retain, deleted ones included. 100,000 by default, and at most `Text.MAX_RETAINED`. */
  readonly maxRetained?: number;
}

const DEFAULT_MAX_RETAINED = 100_000;

/** One replica of a text. Offsets count Unicode scalar values, and ranges are half-open. No Unicode
 * normalization is applied. */
export class Text {
  /** The highest `maxRetained` of any text. */
  static readonly MAX_RETAINED = 1_000_000;

  readonly #handle: unknown;
  /** Which text this is a replica of. */
  readonly document: bigint;
  /** The station that edits here. */
  readonly station: number;
  /** Most characters that this replica retains, deleted ones included. */
  readonly maxRetained: number;

  /** Start an empty replica. */
  constructor(document: bigint, options: TextOptions);
  /** @internal */
  constructor(document: Recovery, options: TextOptions);
  constructor(document: bigint | Recovery, options: TextOptions) {
    const { exclusiveStation, maxRetained = DEFAULT_MAX_RETAINED } =
      fields(options, ["exclusiveStation", "maxRetained"]);
    this.#handle = document instanceof Recovery
      ? native.openText(bytes(document.frame), exclusiveStation, maxRetained, true)
      : native.openText(document, exclusiveStation, maxRetained, false);
    this.document = native.document(this.#handle);
    this.station = exclusiveStation;
    this.maxRetained = maxRetained;
    Object.freeze(this);
  }

  /** Go on from a snapshot, under a fresh station or as one whose latest state it is. */
  static restore(snapshot: Uint8Array, options: TextOptions): Text {
    return new Text(new Recovery(snapshot), options);
  }

  /** The number of Unicode scalar values shown. */
  get length(): number { return native.length(this.#handle); }
  /** The text as it reads now. */
  text(): string { return native.text(this.#handle); }
  /** Read a half-open Unicode scalar slice of the visible text. */
  slice(start: number, end: number): string { return native.textSlice(this.#handle, start, end); }
  /** Capture a sticky, document-scoped anchor at a scalar offset. */
  anchorAt(offset: number, bias?: AnchorBias): Uint8Array {
    return native.textAnchorAt(this.#handle, offset, bias);
  }
  /** Resolve sticky anchor bytes to their current scalar offset, or null if unseen. */
  resolveAnchor(anchor: Uint8Array): number | null {
    return native.textResolveAnchor(this.#handle, bytes(anchor));
  }
  /** Build a zero-tombstone snapshot for a fresh generation ID and shared seed station.
   * Cutover preconditions: freeze writes on the old generation and drain all participating writers'
   * acknowledged frontiers via `claim()` / `changesSince()` (fencing or reconciling unreachable writers);
   * restore every peer from the same compacted base under a reserved non-writing `seedStation`, and
   * invalidate or re-anchor old-generation anchors. */
  compactSnapshot(nextDocument: bigint, options: CompactOptions): Uint8Array {
    const { seedStation, maxRetained } = fields(options, ["seedStation", "maxRetained"]);
    return native.textCompactSnapshot(this.#handle, nextDocument, seedStation, maxRetained);
  }
  /** Total UTF-16 code-unit length of the visible text. */
  get utf16Length(): number { return native.textUtf16Length(this.#handle); }
  /** Total UTF-8 byte length of the visible text. */
  get utf8Length(): number { return native.textUtf8Length(this.#handle); }
  /** Number of LF-delimited lines (always at least 1). */
  get lineCount(): number { return native.textLineCount(this.#handle); }
  /** Convert a Unicode scalar offset to a UTF-16 code-unit offset. */
  scalarToUtf16(offset: number): number { return native.textScalarToUtf16(this.#handle, offset); }
  /** Convert a UTF-16 code-unit offset to a Unicode scalar offset. */
  utf16ToScalar(offset: number): number { return native.textUtf16ToScalar(this.#handle, offset); }
  /** Convert a Unicode scalar offset to a UTF-8 byte offset. */
  scalarToUtf8(offset: number): number { return native.textScalarToUtf8(this.#handle, offset); }
  /** Convert a UTF-8 byte offset to a Unicode scalar offset. */
  utf8ToScalar(offset: number): number { return native.textUtf8ToScalar(this.#handle, offset); }
  /** Convert a Unicode scalar offset to a 0-based LF `(line, column)` pair. */
  offsetToLineCol(offset: number): LineCol { return native.textOffsetToLineCol(this.#handle, offset); }
  /** Convert a 0-based LF `(line, column)` pair to a Unicode scalar offset. */
  lineColToOffset(line: number, column: number): number {
    return native.textLineColToOffset(this.#handle, line, column);
  }
  /** Insert at an offset and return the change for peers. */
  insert(offset: number, text: string): Uint8Array { return this.replace(offset, offset, text); }
  /** Delete a range and return the change for peers. */
  delete(start: number, end: number): Uint8Array { return this.replace(start, end, ""); }
  /** Edit a range and return the change for peers. */
  replace(start: number, end: number, text: string): Uint8Array {
    return native.replace(this.#handle, start, end, text);
  }
  /** The whole state, which suits any replica. */
  snapshot(): Uint8Array { return native.textSnapshot(this.#handle); }
  /** Describe the held history. Resend after losing contact or changes. */
  claim(): Uint8Array { return native.textClaim(this.#handle); }
  /** Answer a peer's claim with the history it lacks. */
  changesSince(claim: Uint8Array): Uint8Array {
    return native.textChangesSince(this.#handle, bytes(claim));
  }
  /** Merge a peer's change or snapshot, and tell whether it had anything new. */
  receive(frame: Uint8Array): boolean { return native.textReceive(this.#handle, bytes(frame)); }
  /** Merge a peer's change or snapshot and return sequential visible text deltas.
   * If `RhapsodeError` with `code === "DeltaUnavailable"` is thrown, the merge already succeeded
   * and any external mirror must be rebuilt from `text()`. */
  receiveDelta(frame: Uint8Array): readonly TextDelta[] {
    return native.textReceiveDelta(this.#handle, bytes(frame));
  }
}

/** Which object a register, set or map is a replica of. */
export interface Scope {
  /** An unsigned number of 128 bits. */
  readonly object: bigint;
  /** An unsigned number of 128 bits, which keeps the objects of one application apart from others. */
  readonly domain: bigint;
  /** An unsigned number of 64 bits, to start an object anew. */
  readonly generation: bigint;
}

/** What a frame says it is, as `peek` reads it. */
export interface Header {
  /** The type of the replica. */
  readonly family: "register" | "set" | "map" | "text" | "records";
  /** What the frame holds. */
  readonly kind: "change" | "claim" | "snapshot" | "abridged_claim" | "checkpoint";
  /** A text has no domain or generation. It shows `0n` for both, so route by `family` first. */
  readonly scope: Scope;
}

/** Read what a frame says it is, to find the replica that it is for. Nothing is verified. */
export function peek(frame: Uint8Array): Header { return native.peek(bytes(frame)); }

/** The event that gave a version or an addition, or ended some. No two events have the same. */
export interface ElementId {
  /** The object that it belongs to. */
  readonly scope: Scope;
  /** The station that made it. */
  readonly station: number;
  /** Counts the events of that station, from 1. */
  readonly counter: bigint;
}

/** Ceilings on the state that a change or a whole batch leaves. */
export interface CollectionLimits {
  /** Surviving versions or additions, of all keys. */
  readonly maxLive: number;
  /** Stations with any known event. */
  readonly maxStations: number;
  /** Unbroken runs of known events. Each gap costs one. */
  readonly maxRuns: number;
  /** Keys that are present. A register has none. */
  readonly maxKeys: number;
  /** Surviving versions of a register or of one key, or additions of one key. */
  readonly maxVersions: number;
}

/** How to start or restore a register, set or map. */
export interface CollectionOptions extends WriterOptions {
  /** A ceiling left out has its default. */
  readonly limits?: Partial<CollectionLimits>;
}

/** An edit or batch, made in memory. */
export interface Applied {
  /** What peers must receive. */
  readonly change: Uint8Array;
  /** The events of all edits, in order. An edit makes none, one or two. */
  readonly events: readonly ElementId[];
}

/** The addon keeps the ceilings that are undefined. */
function ceilings(given: Partial<CollectionLimits> = {}) {
  const { maxLive, maxStations, maxRuns, maxKeys, maxVersions } =
    fields(given, ["maxLive", "maxStations", "maxRuns", "maxKeys", "maxVersions"]);
  return [maxLive, maxStations, maxRuns, maxKeys, maxVersions] as const;
}

let handleOf: (owner: Collection) => unknown;

/** What a register, a set and a map offer alike. */
abstract class Collection {
  readonly #handle: unknown;
  static { handleOf = owner => owner.#handle; }
  /** Which object this is a replica of. */
  readonly scope: Scope;
  /** The station that edits here. */
  readonly station: number;

  /** @internal */
  protected constructor(family: "register" | "set" | "map", source: Scope | bigint | Recovery,
                        options: CollectionOptions) {
    const config = fields(options, ["exclusiveStation", "limits"]);
    this.station = config.exclusiveStation;
    const args = [this.station, ...ceilings(config.limits)] as const;
    if (source instanceof Recovery) {
      this.#handle = native[family](true, ...args, bytes(source.frame));
    } else {
      const id = typeof source === "bigint" ? { object: source, domain: 0n, generation: 0n }
        : fields(source, ["object", "domain", "generation"]);
      this.#handle = native[family](false, ...args, id.object, id.domain, id.generation);
    }
    this.scope = Object.freeze(native.scope(this.#handle));
    Object.freeze(this);
  }

  /** The ceilings in force. */
  get limits(): CollectionLimits {
    const held: Float64Array = native.limits(this.#handle);
    // A literal defines own properties, whatever setters the application's prototypes have.
    return Object.freeze({
      maxLive: held[0], maxStations: held[1], maxRuns: held[2], maxKeys: held[3], maxVersions: held[4],
    });
  }

  /** Adjust selected ceilings. Rejected tightening leaves the old limits intact. */
  setLimits(update: Partial<CollectionLimits>): void { native.setLimits(this.#handle, ...ceilings(update)); }

  /** The whole state, which suits any replica. */
  snapshot(): Uint8Array { return native.snapshot(this.#handle); }
  /** Describe the held history. Send it regularly, since only an answer makes up for a lost change. */
  claim(): Uint8Array { return native.claim(this.#handle); }
  /** Answer a peer's claim with all that it lacks. The answer suits that peer alone. */
  changesSince(claim: Uint8Array): Uint8Array {
    sole(arguments);
    return native.changesSince(this.#handle, bytes(claim));
  }
  /** Merge a peer's change or snapshot. Returns whether that changed anything. */
  receive(frame: Uint8Array): boolean { return native.receive(this.#handle, bytes(frame)); }
}

/** A value that survives, and the event that gave it. */
export interface Version {
  /** The event. */
  readonly element: ElementId;
  /** The value, as a copy of its own. */
  readonly value: Uint8Array;
}

/** What a register, or a key of a map, reads as. `versions` is how many survive. `kind` tells whether
 * there is one `value`. */
export type Read =
  | { readonly kind: "empty"; readonly versions: 0 }
  | { readonly kind: "one"; readonly versions: 1; readonly element: ElementId; readonly value: Uint8Array }
  | { readonly kind: "concurrent"; readonly versions: number };

/** One edit in a batch of a register. */
export type RegisterEdit =
  | { readonly kind: "assign"; readonly value: Uint8Array }
  | { readonly kind: "clear" };

/** One edit in a batch of a set. */
export type SetEdit = { readonly kind: "insert" | "remove"; readonly key: Uint8Array };

/** One edit in a batch of a map. */
export type MapEdit =
  | { readonly kind: "put"; readonly key: Uint8Array; readonly value: Uint8Array }
  | { readonly kind: "remove"; readonly key: Uint8Array };

type NativeEdit = readonly [kind: string, ...operands: Uint8Array[]];

// Allocate the receipt before dispatch, with two events for each edit, the most that one makes.
// Nothing after it calls a function, so an edit that is made is also reported. Object literals define
// own properties even when application prototypes have setters for the same names.
function apply(owner: Collection, edits: readonly NativeEdit[]): Applied {
  const slots = { __proto__: null, length: 2 * edits.length };
  const events = Array.from(slots, () => ({
    scope: owner.scope, station: owner.station, counter: 0n,
  }));
  const made = new BigUint64Array(2);
  const change: Uint8Array = native.batch(handleOf(owner), edits, made);
  let counter = made[0], count = 0;
  while (count < made[1]) events[count++].counter = counter++;
  events.length = count;
  return { change, events };
}

function batch<E>(owner: Collection, edits: readonly E[], parse: (edit: E) => NativeEdit): Applied {
  if (!Array.isArray(edits)) throw new TypeError("expected an array of edits");
  const length = edits.length;
  // A Proxy can report any length.
  if (!Number.isSafeInteger(length) || length < 0) throw new TypeError("expected an array of edits");
  const slots = { __proto__: null, length };
  const parsed = Array.from(slots, (_, i) => parse(edits[i]));
  // Validate views after all user-controlled property access has finished.
  for (const [, ...operands] of parsed) operands.forEach(bytes);
  return apply(owner, parsed);
}

/** Keeps values that were assigned concurrently side by side, until an edit observes them. */
export class MultiValueRegister extends Collection {
  /** Start an empty replica. A bigint is the object of that number in domain and generation `0n`. */
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super("register", scope, options);
  }

  /** Go on from a snapshot, under a fresh station or as one whose latest state it is. */
  static restore(snapshot: Uint8Array, options: CollectionOptions): MultiValueRegister {
    return new MultiValueRegister(new Recovery(snapshot), options);
  }

  /** The value, unless there is none or several. Never chooses among concurrent ones. */
  read(): Read { return native.read(handleOf(this)); }
  /** Every version that survives. */
  versions(): readonly Version[] { return native.versions(handleOf(this)); }
  /** Replace every version present. */
  assign(value: Uint8Array): Applied { return apply(this, [["assign", bytes(value)]]); }
  /** Remove every version present. */
  clear(): Applied { return apply(this, [["clear"]]); }

  /** Make all of the edits in order, or none. */
  applyBatch(edits: readonly RegisterEdit[]): Applied {
    sole(arguments);
    return batch(this, edits, edit => {
      const op = fields(edit, ["kind", "value"]);
      if (op.kind === "clear" && !Object.hasOwn(op, "value")) return ["clear"];
      if (op.kind === "assign") return ["assign", op.value];
      throw new TypeError("expected a register assignment or clear");
    });
  }
}

/** What a set and a map offer alike. */
abstract class Keyed extends Collection {
  /** The number of keys present. */
  get size(): number { return native.size(handleOf(this)); }
  /** Whether a key is present. */
  has(key: Uint8Array): boolean { return native.contains(handleOf(this), bytes(key)); }
  /** The keys present, in byte order. */
  keys(): readonly Uint8Array[] { return native.keys(handleOf(this)); }
}

/** Keeps a key that was inserted concurrently with its removal. */
export class ObservedSet extends Keyed {
  /** Start an empty replica. A bigint is the object of that number in domain and generation `0n`. */
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super("set", scope, options);
  }

  /** Go on from a snapshot, under a fresh station or as one whose latest state it is. */
  static restore(snapshot: Uint8Array, options: CollectionOptions): ObservedSet {
    return new ObservedSet(new Recovery(snapshot), options);
  }

  /** Goes over the keys that are present now, in byte order. */
  [Symbol.iterator](): IterableIterator<Uint8Array> { return this.keys()[Symbol.iterator](); }
  /** Every addition of a key that survives. */
  additions(key: Uint8Array): readonly ElementId[] { return native.additions(handleOf(this), bytes(key)); }
  /** Add a key, in place of its additions that are present. */
  insert(key: Uint8Array): Applied { return apply(this, [["insert", bytes(key)]]); }
  /** Remove the additions of a key that are present. */
  remove(key: Uint8Array): Applied { return apply(this, [["remove", bytes(key)]]); }
  /** Merge a peer's change or snapshot and return membership deltas.
   * On `DeltaUnavailable`, the merge already succeeded and any external mirror must be rebuilt. */
  receiveDelta(this: ObservedSet, frame: Uint8Array): SetDelta {
    return native.setReceiveDelta(handleOf(this), bytes(frame));
  }

  /** Make all of the edits in order, or none. */
  applyBatch(edits: readonly SetEdit[]): Applied {
    sole(arguments);
    return batch(this, edits, edit => {
      const { kind, key } = fields(edit, ["kind", "key"]);
      if (kind !== "insert" && kind !== "remove") throw new TypeError("expected set insert or remove");
      return [kind, key];
    });
  }
}

/** Keeps concurrent values of a key side by side. A key and its value take at most 4,092 bytes. */
export class ObservedMap extends Keyed {
  /** Start an empty replica. A bigint is the object of that number in domain and generation `0n`. */
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super("map", scope, options);
  }

  /** Go on from a snapshot, under a fresh station or as one whose latest state it is. */
  static restore(snapshot: Uint8Array, options: CollectionOptions): ObservedMap {
    return new ObservedMap(new Recovery(snapshot), options);
  }

  /** Goes over the keys that are present now, in byte order, each with what `get` reads for it. */
  [Symbol.iterator](): IterableIterator<readonly [key: Uint8Array, read: Read]> {
    const entries: (readonly [Uint8Array, Read])[] = native.entries(handleOf(this));
    return entries[Symbol.iterator]();
  }
  /** The value of a key, unless there is none or several. Never chooses among concurrent ones. */
  get(key: Uint8Array): Read { return native.read(handleOf(this), bytes(key)); }
  /** Every version of a key that survives. */
  versions(key: Uint8Array): readonly Version[] { return native.versions(handleOf(this), bytes(key)); }
  /** Give a key this value, in place of its versions that are present. */
  put(key: Uint8Array, value: Uint8Array): Applied { return apply(this, [["put", bytes(key), bytes(value)]]); }
  /** Remove the versions of a key that are present. */
  remove(key: Uint8Array): Applied { return apply(this, [["remove", bytes(key)]]); }
  /** Merge a peer's change or snapshot and return per-key observable deltas.
   * On `DeltaUnavailable`, the merge already succeeded and any external mirror must be rebuilt. */
  receiveDelta(this: ObservedMap, frame: Uint8Array): MapDelta {
    return native.mapReceiveDelta(handleOf(this), bytes(frame));
  }

  /** Make all of the edits in order, or none. */
  applyBatch(edits: readonly MapEdit[]): Applied {
    sole(arguments);
    return batch(this, edits, edit => {
      const op = fields(edit, ["kind", "key", "value"]);
      if (op.kind === "put") return ["put", op.key, op.value];
      if (op.kind === "remove" && !Object.hasOwn(op, "value")) return ["remove", op.key];
      throw new TypeError("expected map put or remove");
    });
  }
}

/** What every station of a durable text agrees on before its first edit. Create and open each
 * checkpoint of the text with equal manifests. */
export interface Manifest {
  /** Which text this is, an unsigned number of 128 bits. */
  readonly document: bigint;
  /** How many characters each station may insert, in a genuine `Map`. No other station can write. */
  readonly quotas: ReadonlyMap<number, number>;
  /** How many edits each station may make. */
  readonly operationLimit: number;
  /** Most characters to retain, deleted ones included. The base and all quotas must fit in it. */
  readonly maxRetained?: number;
  /** A snapshot of a `Text` that every station starts from. */
  readonly base?: Uint8Array;
}

/** How one station keeps its checkpoint. */
export interface DurableOptions extends WriterOptions {
  /** Most bytes that the checkpoint may take, up to 256 MiB. */
  readonly maxCheckpointBytes: number;
}

/** Which state of a durable text an edit was made for. */
export interface ViewVersion {
  /** The document that was viewed. */
  readonly document: bigint;
  /** The station that viewed it. */
  readonly station: number;
  /** Counts the commits of that station. */
  readonly revision: bigint;
}

/** What a committed edit was. The same request always gets the same receipt. */
export interface Receipt {
  /** The number that the edit was made under. */
  readonly operation: number;
  /** The station that made it. */
  readonly station: number;
  /** How many characters it took from the quota of the station. */
  readonly debit: number;
  /** The counter of the first character that it inserted, or null if it inserted none. */
  readonly firstCounter: bigint | null;
}

// Node.js 20 defines it in the first realm alone, under this name.
const dispose: typeof Symbol.dispose = Symbol.dispose ?? Symbol.for("nodejs.dispose");

/** A replica of a text in a synchronous Unix file store. Every edit is stored before it returns. Use a
 * Node worker for blocking disk operations. */
export class DurableText {
  readonly #handle: unknown;
  /** Which text this is a replica of. */
  readonly document: bigint;
  /** The station that edits here. */
  readonly station: number;

  private constructor(create: boolean, directory: string, manifest: Manifest, options: DurableOptions) {
    if (typeof native.durableStart !== "function") {
      throw refusal("DurableText requires a Unix file store", "code", "UnsupportedPlatform");
    }
    const { document, quotas, operationLimit, maxRetained = DEFAULT_MAX_RETAINED, base } =
      fields(manifest, ["document", "quotas", "operationLimit", "maxRetained", "base"]);
    const { exclusiveStation, maxCheckpointBytes } =
      fields(options, ["exclusiveStation", "maxCheckpointBytes"]);
    // The addon refuses an empty roster as it does one that is too large, which is not copied first.
    const entries = mapSize.call(quotas) > MAX_STATIONS ? [] : Array.from(Map.prototype.entries.call(quotas));
    this.#handle = native.durableStart(create, directory, maxCheckpointBytes, document,
      exclusiveStation, maxRetained, operationLimit, entries, base === undefined ? undefined : bytes(base));
    this.document = document;
    this.station = exclusiveStation;
    Object.freeze(this);
  }

  /** Start a station in a fresh, private directory that exists. */
  static create(directory: string, manifest: Manifest, options: DurableOptions): DurableText {
    return new DurableText(true, directory, manifest, options);
  }
  /** Go on with a station that `create` started. */
  static open(directory: string, manifest: Manifest, options: DurableOptions): DurableText {
    return new DurableText(false, directory, manifest, options);
  }

  /** The number of Unicode scalar values shown. */
  get length(): number { return native.durableLength(this.#handle); }
  /** The number that the next new edit takes, or null once all are used. After `Stale` or
   * `OutcomeUnknown`, reload first. */
  nextOperation(): number | null { return native.durableNextOperation(this.#handle); }
  /** Names the state that `text` shows, for the edits made from it. */
  viewVersion(): ViewVersion { return native.durableView(this.#handle); }
  /** The committed text. */
  text(): string { return native.durableText(this.#handle); }
  /** Read a half-open Unicode scalar slice of the last confirmed snapshot. */
  slice(start: number, end: number): string { return native.durableSlice(this.#handle, start, end); }
  /** Capture a sticky, document-scoped anchor against the last confirmed snapshot. */
  anchorAt(offset: number, bias?: AnchorBias): Uint8Array {
    return native.durableAnchorAt(this.#handle, offset, bias);
  }
  /** Resolve sticky anchor bytes against the last confirmed snapshot. */
  resolveAnchor(anchor: Uint8Array): number | null {
    return native.durableResolveAnchor(this.#handle, bytes(anchor));
  }
  /** Build a zero-tombstone snapshot of the last confirmed state for a fresh generation ID.
   * Cutover preconditions: resolve any pending recovery via `reload()`, freeze writes on the old
   * generation, and drain every participating writer's acknowledged frontier via `claim()` /
   * `changesSince()` before using this snapshot as an authoritative cutover base. */
  compactSnapshot(nextDocument: bigint, options: CompactOptions): Uint8Array {
    const { seedStation, maxRetained } = fields(options, ["seedStation", "maxRetained"]);
    return native.durableCompactSnapshot(this.#handle, nextDocument, seedStation, maxRetained);
  }
  /** Total UTF-16 code-unit length of the last confirmed snapshot. */
  get utf16Length(): number { return native.durableUtf16Length(this.#handle); }
  /** Total UTF-8 byte length of the last confirmed snapshot. */
  get utf8Length(): number { return native.durableUtf8Length(this.#handle); }
  /** Number of LF-delimited lines in the last confirmed snapshot. */
  get lineCount(): number { return native.durableLineCount(this.#handle); }
  /** Convert a Unicode scalar offset to a UTF-16 code-unit offset. */
  scalarToUtf16(offset: number): number { return native.durableScalarToUtf16(this.#handle, offset); }
  /** Convert a UTF-16 code-unit offset to a Unicode scalar offset. */
  utf16ToScalar(offset: number): number { return native.durableUtf16ToScalar(this.#handle, offset); }
  /** Convert a Unicode scalar offset to a UTF-8 byte offset. */
  scalarToUtf8(offset: number): number { return native.durableScalarToUtf8(this.#handle, offset); }
  /** Convert a UTF-8 byte offset to a Unicode scalar offset. */
  utf8ToScalar(offset: number): number { return native.durableUtf8ToScalar(this.#handle, offset); }
  /** Convert a Unicode scalar offset to a 0-based LF `(line, column)` pair. */
  offsetToLineCol(offset: number): LineCol {
    return native.durableOffsetToLineCol(this.#handle, offset);
  }
  /** Convert a 0-based LF `(line, column)` pair to a Unicode scalar offset. */
  lineColToOffset(line: number, column: number): number {
    return native.durableLineColToOffset(this.#handle, line, column);
  }
  /** The whole committed state, which suits any replica under the same manifest. */
  snapshot(): Uint8Array { return native.durableSnapshot(this.#handle); }
  /** Describe the committed history. Resend after losing contact or changes. */
  claim(): Uint8Array { return native.durableClaim(this.#handle); }
  /** Answer a peer's claim with the committed history it lacks. */
  changesSince(claim: Uint8Array): Uint8Array {
    return native.durableChangesSince(this.#handle, bytes(claim));
  }
  /** Commit an authenticated peer's change or snapshot under the same manifest, and tell whether it
   * had anything new. */
  receive(frame: Uint8Array): boolean { return native.durableReceive(this.#handle, bytes(frame)); }
  /** Commit an authenticated peer's change or snapshot and return sequential visible text deltas.
   * On `DeltaUnavailable`, the commit already succeeded and any external mirror must be rebuilt. */
  receiveDelta(frame: Uint8Array): readonly TextDelta[] {
    return native.durableReceiveDelta(this.#handle, bytes(frame));
  }
  /** Go on from what the store holds, as after `OutcomeUnknown` or `Stale`. */
  reload(): void { native.durableReload(this.#handle); }
  /** Release the store. Closing again does nothing, and any other call with valid arguments is refused
   * as `Closed`. */
  close(): void { native.durableClose(this.#handle); }
  /** Closes it at the end of a `using` declaration. */
  [dispose](): void { this.close(); }

  /** Insert at an offset of the view and commit. After `OutcomeUnknown`, `reload` and ask `receipt`
   * whether it was made. */
  insert(operation: number, view: ViewVersion, offset: number, text: string): Receipt {
    return this.replace(operation, view, offset, offset, text);
  }
  /** Delete a range of the view and commit. */
  delete(operation: number, view: ViewVersion, start: number, end: number): Receipt {
    return this.replace(operation, view, start, end, "");
  }
  /** Edit a range of the view and commit. */
  replace(operation: number, view: ViewVersion, start: number, end: number, text: string): Receipt {
    const { document, station, revision } = fields(view, ["document", "station", "revision"]);
    return native.durableEdit(this.#handle, false, operation, document, station, revision, start, end, text,
      { operation, station, debit: 0, firstCounter: null });
  }
  /** What became of an edit, by its original view, range and exact replacement. Null if the history that
   * was last loaded has none. If so right after `reload`, the edit was not made, so make it with offsets
   * for the current view. */
  receipt(operation: number, view: ViewVersion, start: number, end: number, text: string): Receipt | null {
    const { document, station, revision } = fields(view, ["document", "station", "revision"]);
    return native.durableEdit(this.#handle, true, operation, document, station, revision, start, end, text,
      { operation, station, debit: 0, firstCounter: null });
  }
}
