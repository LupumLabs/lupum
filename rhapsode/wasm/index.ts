/// <reference lib="esnext.disposable" preserve="true" />

const { defineProperty } = Object;
const utf8Encode = new TextEncoder();
const utf8Decode = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

const U32_MAX = 0xffff_ffff;
const U64_MAX = (1n << 64n) - 1n;
const U128_MAX = (1n << 128n) - 1n;
const MAX_RETAINED = 1_000_000;
const DEFAULT_MAX_RETAINED = 100_000;
const MAX_ITEM_BYTES = 4_096;
const TEXT_FRAMING_BYTES = 35;
const TEXT_EDIT_ELEMENT_BYTES = 42;
const TEXT_CLAIM_ELEMENT_BYTES = 28;
const MAX_TEXT_CLAIM_BYTES = TEXT_FRAMING_BYTES + TEXT_CLAIM_ELEMENT_BYTES * MAX_RETAINED;
const MAX_TEXT_FRAME_BYTES = TEXT_FRAMING_BYTES + TEXT_EDIT_ELEMENT_BYTES * MAX_RETAINED;
const MAX_COLLECTION_CLAIM_BYTES = 1_392_699;
const MAX_COLLECTION_FRAME_BYTES = 70_336_571;
const MAX_IN_BYTES = 72 << 20;
const MAX_BATCH_EDITS = 131_072;
const MAX_LIMITS = {
  maxLive: 16_384,
  maxStations: 4_096,
  maxRuns: 65_536,
  maxKeys: 16_384,
  maxVersions: 16_384,
} as const;
const DEFAULT_LIMITS = {
  maxLive: 16_384,
  maxStations: 1_024,
  maxRuns: 65_536,
  maxKeys: 16_384,
  maxVersions: 1_024,
} as const;

const FAMILIES = ["register", "set", "map", "text", "records"] as const;
const KINDS = ["change", "claim", "snapshot", "abridged_claim", "checkpoint"] as const;
const RESOURCES = ["live", "stations", "runs", "keys", "versions"] as const;

/**
 * Why a call was refused. Matches the native Node, Python, and Ruby packages.
 *
 * Most codes leave the replica unchanged. Two codes report post-commit
 * transport/encoding failures after the mutation has already succeeded:
 * - `"ChangeUnavailable"`: the local edit was applied, but its outbound change
 *   could not be encoded or copied; sync peers via `changesSince(peerClaim)`.
 * - `"DeltaUnavailable"`: the incoming change was admitted, but its boolean
 *   status or incremental delta could not be encoded or decoded; refresh any
 *   external mirror from `text()` (for `Text`), `read()` / `versions()` (for
 *   `MultiValueRegister`), `keys()` (for `ObservedSet`), or iteration / `get()`
 *   (for `ObservedMap`).
 */
export type ErrorCode =
  | "InvalidFormat" | "ChecksumMismatch" | "UnknownVersion" | "UnknownFamily" | "UnknownKind" | "Unexpected"
  | "BufferUnavailable"
  | "InvalidRange" | "LimitExceeded" | "DocumentMismatch" | "ScopeMismatch" | "WriterBehind" | "Conflict"
  | "Premature" | "HistoryGap" | "InvalidRank" | "Unplaced" | "CounterExhausted" | "ChangeUnavailable"
  | "DeltaUnavailable" | "SameDocument"
  | "ScalarOutOfBounds" | "Utf16OutOfBounds" | "InvalidUtf16Boundary"
  | "Utf8OutOfBounds" | "InvalidUtf8Boundary" | "LineOutOfBounds" | "ColumnOutOfBounds"
  | "Closed";

const CODE_TABLE: readonly (readonly [ErrorCode, string])[] = [
  ["InvalidFormat", "invalid frame format"],
  ["InvalidFormat", "invalid frame format"],
  ["ChecksumMismatch", "frame checksum mismatch"],
  ["UnknownVersion", "unknown frame version"],
  ["UnknownFamily", "unknown frame family"],
  ["UnknownKind", "unknown frame kind"],
  ["Unexpected", "unexpected frame kind or family"],
  ["BufferUnavailable", "frame buffer unavailable"],
  ["InvalidRange", "invalid text range"],
  ["LimitExceeded", "replica limit exceeded"],
  ["DocumentMismatch", "document id mismatch"],
  ["ScopeMismatch", "collection scope mismatch"],
  ["WriterBehind", "writer state is behind incoming frame"],
  ["Conflict", "conflicting event for dot"],
  ["Premature", "change depends on unseen history"],
  ["HistoryGap", "cannot satisfy claim due to history gap"],
  ["InvalidRank", "invalid causal rank"],
  ["Unplaced", "unplaced text element"],
  ["CounterExhausted", "station event counter exhausted"],
  ["SameDocument", "compacted snapshot requires a fresh document id"],
  ["ScalarOutOfBounds", "scalar offset out of bounds"],
  ["Utf16OutOfBounds", "UTF-16 offset out of bounds"],
  ["InvalidUtf16Boundary", "UTF-16 offset splits a surrogate pair"],
  ["Utf8OutOfBounds", "UTF-8 byte offset out of bounds"],
  ["InvalidUtf8Boundary", "UTF-8 byte offset is not a scalar boundary"],
  ["LineOutOfBounds", "line index out of bounds"],
  ["ColumnOutOfBounds", "column index out of bounds"],
  ["Closed", "replica is closed"],
  ["ChangeUnavailable", "edit applied, but its change could not be encoded; use changesSince"],
  ["DeltaUnavailable", "change applied, but its delta could not be built; rebuild mirror from replica"],
];

function define<T extends object>(out: T, fields: readonly unknown[]): T {
  for (let i = 0; i < fields.length; i += 2) {
    defineProperty(out, fields[i] as string, {
      __proto__: null,
      value: fields[i + 1],
      writable: true,
      enumerable: true,
      configurable: true,
    } as PropertyDescriptor);
  }
  return out;
}

function setIndex<T>(out: T[], index: number, value: T): void {
  defineProperty(out, index, {
    __proto__: null,
    value,
    writable: true,
    enumerable: true,
    configurable: true,
  } as PropertyDescriptor);
}

function makePair<A, B>(a: A, b: B): readonly [A, B] {
  const out = new Array(2) as unknown as [A, B];
  setIndex(out as unknown[], 0, a);
  setIndex(out as unknown[], 1, b);
  return out;
}

const refusals = new WeakSet<object>();
const weakSetAdd = WeakSet.prototype.add;
const weakSetHas = WeakSet.prototype.has;
let refusal!: (message: string, ...fields: unknown[]) => RhapsodeError;

/** A refusal of a replica. Only the fields that describe its `code` are present. */
export class RhapsodeError extends Error {
  static {
    refusal = (message, ...fields) => {
      const made = define(new RhapsodeError(message), fields);
      weakSetAdd.call(refusals, made);
      return made;
    };
    defineProperty(this.prototype, "name", {
      __proto__: null,
      value: "RhapsodeError",
      writable: true,
      configurable: true,
    } as PropertyDescriptor);
  }

  static [Symbol.hasInstance](value: unknown): value is RhapsodeError {
    return weakSetHas.call(refusals, value as object);
  }

  declare readonly code: ErrorCode;
  declare readonly resource?: "live" | "stations" | "runs" | "keys" | "versions";
  declare readonly limit?: number;
  declare readonly required?: bigint;
  declare readonly station?: number;
  declare readonly held?: bigint;
  declare readonly incoming?: bigint;
  declare readonly counter?: bigint;
  declare readonly start?: number;
  declare readonly end?: number;
  declare readonly length?: number;
  declare readonly expected?: Scope;
  declare readonly received?: Scope;
  declare readonly element?: ElementId;

  declare private readonly made: never;

  private constructor(message: string) {
    super(message);
  }
}

/** Which object a register, set or map is a replica of. */
export interface Scope {
  readonly object: bigint;
  readonly domain: bigint;
  readonly generation: bigint;
}

/** What a frame says it is, as `peek` reads it. */
export interface Header {
  readonly family: "register" | "set" | "map" | "text" | "records";
  readonly kind: "change" | "claim" | "snapshot" | "abridged_claim" | "checkpoint";
  readonly scope: Scope;
}

/** One committed event of a register, set or map. */
export interface ElementId {
  readonly scope: Scope;
  readonly station: number;
  readonly counter: bigint;
}

/** Ceilings on what a register, set or map retains. */
export interface CollectionLimits {
  readonly maxLive: number;
  readonly maxStations: number;
  readonly maxRuns: number;
  readonly maxKeys: number;
  readonly maxVersions: number;
}

/** One surviving value of a register, or of a key of a map. */
export interface Version {
  readonly element: ElementId;
  readonly value: Uint8Array<ArrayBuffer>;
}

/** What a register, or a key of a map, reads as. */
export type Read =
  | { readonly kind: "empty"; readonly versions: 0 }
  | { readonly kind: "one"; readonly versions: 1; readonly element: ElementId; readonly value: Uint8Array<ArrayBuffer> }
  | { readonly kind: "concurrent"; readonly versions: number };

/** A local change for peers, and the identity of each event in order. */
export interface Applied {
  readonly change: Uint8Array<ArrayBuffer>;
  readonly events: readonly ElementId[];
}

export type RegisterEdit =
  | { readonly kind: "assign"; readonly value: Uint8Array }
  | { readonly kind: "clear" };

export type SetEdit =
  | { readonly kind: "insert"; readonly key: Uint8Array }
  | { readonly kind: "remove"; readonly key: Uint8Array };

export type MapEdit =
  | { readonly kind: "put"; readonly key: Uint8Array; readonly value: Uint8Array }
  | { readonly kind: "remove"; readonly key: Uint8Array };

/** Writer identity options. No two simultaneous writers for the same document or collection
 * scope may share an `exclusiveStation`. Reuse a previous station on `restore` only from a
 * verified snapshot covering all prior writes of that station; allocate a fresh station when
 * restoring from unverified client caches such as IndexedDB or OPFS. */
export interface WriterOptions {
  /** Station ID unique to this active writer within the document or collection scope. */
  readonly exclusiveStation: number;
}

export interface TextOptions extends WriterOptions {
  readonly maxRetained?: number;
}

export interface CollectionOptions extends WriterOptions {
  readonly limits?: Partial<CollectionLimits>;
}

export type AnchorBias = "left" | "right";

export type TextDelta =
  | { readonly kind: "delete"; readonly start: number; readonly end: number }
  | { readonly kind: "insert"; readonly offset: number; readonly text: string };

export interface LineCol {
  readonly line: number;
  readonly column: number;
}

export interface CompactOptions {
  readonly seedStation: number;
  readonly maxRetained?: number;
}

export interface SetDelta {
  readonly added: readonly Uint8Array<ArrayBuffer>[];
  readonly removed: readonly Uint8Array<ArrayBuffer>[];
}

export interface MapKeyDelta {
  readonly key: Uint8Array<ArrayBuffer>;
  readonly change: Read;
}

export interface MapDelta {
  readonly changes: readonly MapKeyDelta[];
}

interface WasmExports {
  memory: WebAssembly.Memory;
  rhapsode_in_prepare(len: number): number;
  rhapsode_call(op: number, handle: number): number;
  rhapsode_out_ptr(): number;
  rhapsode_out_len(): number;
  rhapsode_close(handle: number): void;
}

interface WasmInstance {
  readonly id: number;
  readonly exports: WasmExports;
}

let current: WasmInstance | null = null;
let poisoned = false;
let nextInstanceId = 1;
let initEpoch = 0;
let initPromise: Promise<void> | null = null;
let cancelActiveInit: (() => void) | null = null;

function cancelPendingInit(): void {
  const cancel = cancelActiveInit;
  cancelActiveInit = null;
  if (cancel !== null) {
    try {
      cancel();
    } catch {
      // Isolate synchronous abort-listener faults.
    }
  }
}

function poisonInstance(): void {
  initEpoch += 1;
  poisoned = true;
  current = null;
  initPromise = null;
  cancelPendingInit();
}

const sourceOf = Function.prototype.toString;
const OBJECT_SOURCE = sourceOf.call(Object);
const typedArrayProto = Object.getPrototypeOf(Uint8Array.prototype);
const typedArrayTag = Object.getOwnPropertyDescriptor(typedArrayProto, Symbol.toStringTag)?.get;
const typedArrayBuffer = Object.getOwnPropertyDescriptor(typedArrayProto, "buffer")?.get;
const typedArrayByteOffset = Object.getOwnPropertyDescriptor(typedArrayProto, "byteOffset")?.get;
const typedArrayByteLength = Object.getOwnPropertyDescriptor(typedArrayProto, "byteLength")?.get;
const uint8Values = Uint8Array.prototype.values;
const abByteLength = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength")?.get;
const abDetached = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "detached")?.get;
const dvBuffer = Object.getOwnPropertyDescriptor(DataView.prototype, "buffer")?.get;
const dvByteOffset = Object.getOwnPropertyDescriptor(DataView.prototype, "byteOffset")?.get;
const dvByteLength = Object.getOwnPropertyDescriptor(DataView.prototype, "byteLength")?.get;
const urlHref = typeof URL === "function"
  ? Object.getOwnPropertyDescriptor(URL.prototype, "href")?.get
  : undefined;

function isWasmModule(value: unknown): value is WebAssembly.Module {
  if (typeof value !== "object" || value === null) return false;
  try {
    WebAssembly.Module.exports(value as WebAssembly.Module);
    return true;
  } catch {
    return false;
  }
}

function isArrayBuffer(value: unknown): value is ArrayBuffer {
  if (typeof value !== "object" || value === null) return false;
  if (abByteLength === undefined) return value instanceof ArrayBuffer;
  try {
    abByteLength.call(value);
    return true;
  } catch {
    return false;
  }
}

function isUrl(value: unknown): value is URL {
  if (typeof value !== "object" || value === null) return false;
  if (urlHref === undefined) return value instanceof URL;
  try {
    urlHref.call(value);
    return true;
  } catch {
    return false;
  }
}

function isUint8Array(value: unknown): value is Uint8Array {
  if (typedArrayTag === undefined) return value instanceof Uint8Array;
  try {
    return typedArrayTag.call(value) === "Uint8Array";
  } catch {
    return false;
  }
}

function isDetachedBuffer(buf: ArrayBuffer, viewByteLength: number): boolean {
  if (abDetached !== undefined) return Boolean(abDetached.call(buf));
  const bufLen = abByteLength !== undefined ? (abByteLength.call(buf) as number) : buf.byteLength;
  return bufLen === 0 && viewByteLength > 0;
}

function requireWasm(): WasmInstance {
  if (poisoned) {
    throw new Error(
      "Rhapsode Wasm instance is poisoned after a trap; re-initialize with init() or initSync()",
    );
  }
  if (current === null) {
    throw new Error("Rhapsode Wasm module is not initialized; call await init() or initSync() first");
  }
  return current;
}

const finalizer = typeof FinalizationRegistry === "function"
  ? new FinalizationRegistry<{ instanceId: number; handle: number }>(entry => {
      if (!poisoned && current !== null && current.id === entry.instanceId && entry.handle !== 0) {
        try {
          current.exports.rhapsode_close(entry.handle);
        } catch {
          // Import-free Wasm exports can only throw on traps or stack overflow (V8 RangeError).
          poisonInstance();
        }
      }
    })
  : null;

function validateExports(instance: WebAssembly.Instance): WasmExports {
  const exp = instance.exports as unknown as WasmExports;
  if (
    !(exp.memory instanceof WebAssembly.Memory) ||
    typeof exp.rhapsode_in_prepare !== "function" ||
    typeof exp.rhapsode_call !== "function" ||
    typeof exp.rhapsode_out_ptr !== "function" ||
    typeof exp.rhapsode_out_len !== "function" ||
    typeof exp.rhapsode_close !== "function"
  ) {
    throw new TypeError("invalid Rhapsode Wasm module exports");
  }
  return exp;
}

function bindInstance(instance: WebAssembly.Instance, epoch: number): void {
  if (epoch !== initEpoch || current !== null) return;
  const exp = validateExports(instance);
  current = { id: nextInstanceId++, exports: exp };
  poisoned = false;
}

/** Binary input accepted by `init` and `initSync` without requiring DOM ambient types. */
export type WasmBufferSource = ArrayBufferView | ArrayBuffer;

/** Structural type matching a compiled `WebAssembly.Module` without requiring DOM ambient types.
 * Excludes thenables, URLs, responses, and binary views; runtime initialization validates the
 * `WebAssembly.Module` brand and rejects arbitrary objects with `TypeError`. */
export type WasmModule = {
  readonly [Symbol.toStringTag]?: string;
  readonly then?: never;
  readonly href?: never;
  readonly ok?: never;
  readonly byteLength?: never;
};

/** Structural type matching a `URL` or plain `{ href }` object without requiring DOM ambient types. */
export interface WasmUrlLike {
  readonly href: string;
}

/** Input accepted by `initSync`. */
export type SyncInitInput = WasmBufferSource | WasmModule;

/** Input accepted by `init`. Pass `undefined` to fetch `./rhapsode_wasm.wasm` relative to this module,
 * a `URL` / `{ href }` to fetch from a custom location, or preloaded Wasm bytes / `WebAssembly.Module`. */
export type AsyncInitInput = WasmBufferSource | WasmModule | WasmUrlLike;

function cancelOwnedBody(response: unknown): void {
  try {
    const body = (response as { body?: { cancel?: () => unknown } }).body;
    if (body && typeof body.cancel === "function") {
      const result = Reflect.apply(body.cancel, body, []);
      if (
        (typeof result === "object" || typeof result === "function") &&
        result !== null &&
        typeof (result as { then?: unknown }).then === "function"
      ) {
        Reflect.apply((result as PromiseLike<unknown>).then, result, [() => {}, () => {}]);
      }
    }
  } catch {
    // Ignore cleanup faults so the original HTTP error or cancellation is preserved.
  }
}

function hasExactWasmMime(response: unknown): boolean {
  try {
    const headers = (response as { headers?: unknown }).headers;
    if (!headers || typeof headers !== "object") return false;
    let raw: unknown;
    if (typeof (headers as { get?: unknown }).get === "function") {
      raw = (headers as { get(name: string): unknown }).get("content-type");
    } else if (typeof Headers === "function") {
      raw = new Headers(headers as HeadersInit).get("content-type");
    }
    // Require exact `application/wasm` with no parameters or uppercase letters so runtimes
    // such as Node 20/22 never reject streaming with TypeError when buffered loading succeeds.
    return raw === "application/wasm";
  } catch {
    return false;
  }
}

function normalizeWasmBytes(input: unknown): BufferSource | null {
  if (isArrayBuffer(input)) return input;
  if (!ArrayBuffer.isView(input)) return null;
  let buf: ArrayBufferLike;
  let off: number;
  let len: number;
  if (typedArrayBuffer !== undefined) {
    try {
      buf = typedArrayBuffer.call(input) as ArrayBufferLike;
      off = typedArrayByteOffset!.call(input) as number;
      len = typedArrayByteLength!.call(input) as number;
    } catch {
      // Not a TypedArray; fall through to DataView.
      buf = (dvBuffer ? dvBuffer.call(input) : input.buffer) as ArrayBufferLike;
      off = (dvByteOffset ? dvByteOffset.call(input) : input.byteOffset) as number;
      len = (dvByteLength ? dvByteLength.call(input) : input.byteLength) as number;
    }
  } else {
    buf = input.buffer;
    off = input.byteOffset;
    len = input.byteLength;
  }
  if (!isArrayBuffer(buf)) {
    throw new TypeError("shared buffers are unsupported");
  }
  return new Uint8Array(buf, off, len);
}

/** Synchronously initialize the Wasm module from a compiled `WebAssembly.Module` or raw bytes. */
export function initSync(input: SyncInitInput): void {
  if (current !== null) return;
  let mod: WebAssembly.Module;
  if (isWasmModule(input)) {
    mod = input;
  } else {
    const bytes = normalizeWasmBytes(input);
    if (bytes === null) {
      throw new TypeError("expected WebAssembly.Module or BufferSource");
    }
    mod = new WebAssembly.Module(bytes);
  }
  const exp = validateExports(new WebAssembly.Instance(mod, {}));
  // Publish the replacement instance and epoch state atomically BEFORE cancelling listeners
  // (such as AbortController.abort()) so a synchronous abort listener cannot re-enter initSync()
  // while `current` is still null and have its instance overwritten.
  const previousCancel = cancelActiveInit;
  cancelActiveInit = null;
  const epoch = ++initEpoch;
  const instanceId = nextInstanceId++;
  current = { id: instanceId, exports: exp };
  poisoned = false;
  initPromise = Promise.resolve();
  if (previousCancel !== null) {
    try {
      previousCancel();
    } catch {
      // Isolate synchronous abort-listener faults.
    }
  }
  if (current === null || current.id !== instanceId || initEpoch !== epoch) {
    throw new Error("Rhapsode Wasm initialization was superseded before completing");
  }
}

/** Asynchronously initialize the Wasm module. Idempotent and safe under concurrent callers. */
export async function init(input?: AsyncInitInput): Promise<void> {
  if (current !== null) return;
  if (initPromise !== null) return initPromise;

  const epoch = ++initEpoch;
  const abortController = typeof AbortController === "function" ? new AbortController() : null;
  let ownedResponse: unknown = null;
  let cancelPending!: () => void;
  const superseded = new Promise<never>((_resolve, reject) => {
    cancelPending = () => {
      try {
        abortController?.abort();
      } catch {
        // Isolate synchronous abort-listener faults.
      }
      if (ownedResponse !== null) cancelOwnedBody(ownedResponse);
      reject(new Error("Rhapsode Wasm initialization was superseded before completing"));
    };
  });
  superseded.catch(() => {});
  cancelActiveInit = cancelPending;
  const stale = (): boolean => initEpoch !== epoch;

  let pending: Promise<void> | null = null;
  const clearFailedInit = () => {
    if (pending !== null && initPromise === pending) initPromise = null;
    if (cancelActiveInit === cancelPending) cancelActiveInit = null;
  };

  // Publish `initPromise` before touching any caller-controlled input or getter so re-entrant
  // `init()` calls join this attempt instead of racing and advancing `initEpoch`.
  const work = Promise.resolve().then(async () => {
    if (stale()) return;
    if (isWasmModule(input)) {
      const instance = await WebAssembly.instantiate(input, {});
      if (stale()) return;
      bindInstance(instance, epoch);
      return;
    }
    const rawBytes = normalizeWasmBytes(input);
    if (rawBytes !== null) {
      const res = await WebAssembly.instantiate(rawBytes, {});
      if (stale()) return;
      bindInstance(res.instance, epoch);
      return;
    }
    let url: URL;
    if (input === undefined) {
      url = new URL("./rhapsode_wasm.wasm", import.meta.url);
    } else if (isUrl(input)) {
      url = input;
    } else if (typeof input === "object" && input !== null && Object.hasOwn(input, "href")) {
      const urlObj = fields(input, ["href"]);
      if (typeof urlObj.href !== "string") {
        throw new TypeError("expected URL string href");
      }
      url = new URL(urlObj.href);
    } else {
      throw new TypeError("expected WebAssembly.Module, BufferSource, or URL");
    }
    if (stale()) return;
    const fetchInit = abortController !== null ? { signal: abortController.signal } : undefined;
    const response = await fetch(url, fetchInit);
    ownedResponse = response;
    const cleanupOwned = () => {
      try {
        abortController?.abort();
      } catch {
        // Isolate synchronous abort-listener faults.
      }
      cancelOwnedBody(response);
    };
    if (stale()) {
      cleanupOwned();
      return;
    }
    try {
      if (!response.ok) {
        throw new Error(`failed to fetch Rhapsode Wasm module: HTTP ${response.status}`);
      }
      if (typeof WebAssembly.instantiateStreaming === "function" && hasExactWasmMime(response)) {
        const res = await WebAssembly.instantiateStreaming(response, {});
        if (stale()) return;
        bindInstance(res.instance, epoch);
        return;
      }
      const bytes = await response.arrayBuffer();
      if (stale()) return;
      const res = await WebAssembly.instantiate(bytes, {});
      if (stale()) return;
      bindInstance(res.instance, epoch);
    } catch (err) {
      cleanupOwned();
      throw err;
    }
  }).then(() => {
    if (current === null || initEpoch !== epoch) {
      clearFailedInit();
      throw new Error("Rhapsode Wasm initialization was superseded before completing");
    }
  }, err => {
    // Clear matching failed state BEFORE pending rejects so any joiner retrying immediately from
    // its rejection handler starts a fresh initialization instead of re-joining the failed one.
    clearFailedInit();
    throw err;
  });
  // Keep observing `work` if supersession wins first so a late failure never becomes unhandled.
  work.catch(() => {});

  pending = Promise.race([work, superseded]);
  initPromise = pending;
  try {
    await pending;
  } catch (err) {
    clearFailedInit();
    throw err;
  } finally {
    if (cancelActiveInit === cancelPending) cancelActiveInit = null;
  }
}

// Pure ES2022 binary encoder/decoder over Wasm scratch buffers.
class ReqBuilder {
  private buf: Uint8Array;
  private view: DataView;
  private len = 0;

  constructor(initial = 64) {
    if (initial > MAX_IN_BYTES) {
      throw new RangeError(`request exceeds ${MAX_IN_BYTES} bytes`);
    }
    this.buf = new Uint8Array(initial);
    this.view = new DataView(this.buf.buffer);
  }

  private ensure(extra: number): void {
    const needed = this.len + extra;
    if (needed > MAX_IN_BYTES) {
      throw new RangeError(`request exceeds ${MAX_IN_BYTES} bytes`);
    }
    if (needed <= this.buf.length) return;
    let next = this.buf.length;
    while (next < needed) next = Math.min(next * 2, MAX_IN_BYTES);
    const grown = new Uint8Array(next);
    grown.set(this.buf.subarray(0, this.len));
    this.buf = grown;
    this.view = new DataView(grown.buffer);
  }

  u8(v: number): void {
    this.ensure(1);
    this.buf[this.len++] = v & 0xff;
  }

  u32(v: number): void {
    this.ensure(4);
    this.view.setUint32(this.len, v >>> 0, true);
    this.len += 4;
  }

  u64(v: bigint): void {
    this.ensure(8);
    this.view.setBigUint64(this.len, v, true);
    this.len += 8;
  }

  u128(v: bigint): void {
    this.u64(v & U64_MAX);
    this.u64(v >> 64n);
  }

  bytes(v: Uint8Array): void {
    this.u32(v.byteLength);
    this.ensure(v.byteLength);
    this.buf.set(v, this.len);
    this.len += v.byteLength;
  }

  scope(s: Scope): void {
    this.u128(s.object);
    this.u128(s.domain);
    this.u64(s.generation);
  }

  limits(l: CollectionLimits): void {
    this.u32(l.maxLive);
    this.u32(l.maxStations);
    this.u32(l.maxRuns);
    this.u32(l.maxKeys);
    this.u32(l.maxVersions);
  }

  finish(): Uint8Array {
    return this.buf.subarray(0, this.len);
  }
}

class RespReader {
  private readonly view: DataView;
  private pos = 0;

  constructor(private readonly bytes: Uint8Array) {
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }

  private need(n: number): void {
    if (n < 0 || this.pos + n > this.bytes.byteLength) {
      throw new Error("truncated Wasm response");
    }
  }

  u8(): number {
    this.need(1);
    const v = this.bytes[this.pos]!;
    this.pos += 1;
    return v;
  }

  bool(): boolean {
    const tag = this.u8();
    if (tag === 0) return false;
    if (tag === 1) return true;
    throw new Error(`invalid Wasm boolean tag: ${tag}`);
  }

  u32(): number {
    this.need(4);
    const v = this.view.getUint32(this.pos, true);
    this.pos += 4;
    return v;
  }

  u64(): bigint {
    this.need(8);
    const v = this.view.getBigUint64(this.pos, true);
    this.pos += 8;
    return v;
  }

  u128(): bigint {
    const lo = this.u64();
    const hi = this.u64();
    return lo | (hi << 64n);
  }

  sliceCopy(): Uint8Array<ArrayBuffer> {
    const len = this.u32();
    this.need(len);
    const out = new Uint8Array(len);
    out.set(this.bytes.subarray(this.pos, this.pos + len));
    this.pos += len;
    return out;
  }

  str(): string {
    const len = this.u32();
    this.need(len);
    const out = utf8Decode.decode(this.bytes.subarray(this.pos, this.pos + len));
    this.pos += len;
    return out;
  }

  scope(): Scope {
    const object = this.u128();
    const domain = this.u128();
    const generation = this.u64();
    return define({} as Scope, ["object", object, "domain", domain, "generation", generation]);
  }

  element(scope: Scope): ElementId {
    const station = this.u32();
    const counter = this.u64();
    return define({} as ElementId, ["scope", scope, "station", station, "counter", counter]);
  }

  limits(): CollectionLimits {
    return define({} as CollectionLimits, [
      "maxLive", this.u32(),
      "maxStations", this.u32(),
      "maxRuns", this.u32(),
      "maxKeys", this.u32(),
      "maxVersions", this.u32(),
    ]);
  }

  read(scope: Scope): Read {
    const tag = this.u8();
    if (tag === 0) return define({} as Read, ["kind", "empty", "versions", 0]);
    if (tag === 1) {
      const element = this.element(scope);
      const value = this.sliceCopy();
      return define({} as Read, ["kind", "one", "versions", 1, "element", element, "value", value]);
    }
    if (tag === 2) {
      const versions = this.u32();
      return define({} as Read, ["kind", "concurrent", "versions", versions]);
    }
    throw new Error(`invalid Wasm read tag: ${tag}`);
  }
}

function throwStatus(status: number, r: RespReader): never {
  if (status === 1) {
    const codeId = r.u8();
    const fieldKind = r.u8();
    const [code, message] = CODE_TABLE[codeId] ?? CODE_TABLE[0]!;
    const out: unknown[] = [];
    let idx = 0;
    const add = (k: string, v: unknown) => {
      setIndex(out, idx++, k);
      setIndex(out, idx++, v);
    };
    add("code", code);
    if (fieldKind === 1) {
      add("start", r.u32());
      add("end", r.u32());
      add("length", r.u32());
    } else if (fieldKind === 2) {
      add("limit", r.u32());
      add("required", r.u64());
    } else if (fieldKind === 3) {
      add("resource", RESOURCES[r.u8()] ?? "live");
      add("limit", r.u32());
      add("required", r.u64());
    } else if (fieldKind === 4) {
      add("station", r.u32());
    } else if (fieldKind === 5) {
      add("station", r.u32());
      add("counter", r.u64());
    } else if (fieldKind === 6) {
      add("station", r.u32());
      add("held", r.u64());
      add("incoming", r.u64());
    } else if (fieldKind === 7) {
      add("expected", r.scope());
      add("received", r.scope());
    } else if (fieldKind === 8) {
      const scope = r.scope();
      add("element", r.element(scope));
    }
    throw refusal(message, ...out);
  }
  if (status === 2) throw new TypeError("invalid argument or replica family");
  throw new RangeError("argument out of range");
}

function callWasm(
  inst: WasmInstance,
  op: number,
  handle: number,
  req?: Uint8Array,
): { status: number; outPtr: number; outLen: number } {
  const mod = inst.exports;
  const len = req ? req.byteLength : 0;
  let inPtr: number;
  try {
    inPtr = mod.rhapsode_in_prepare(len) >>> 0;
  } catch (err) {
    // Any throw from an import-free Wasm export (trap or stack overflow) may leave borrows active.
    poisonInstance();
    throw err;
  }
  if (len > 0) {
    if (inPtr === 0) {
      throw refusal("frame buffer unavailable", "code", "BufferUnavailable");
    }
    new Uint8Array(mod.memory.buffer, inPtr, len).set(req!);
  }
  let status: number;
  let outPtr: number;
  let outLen: number;
  try {
    status = mod.rhapsode_call(op, handle) >>> 0;
    outPtr = mod.rhapsode_out_ptr() >>> 0;
    outLen = mod.rhapsode_out_len() >>> 0;
  } catch (err) {
    poisonInstance();
    throw err;
  }
  return { status, outPtr, outLen };
}

function closeHandle(handle: number, instanceId: number): void {
  if (handle !== 0 && !poisoned && current !== null && current.id === instanceId) {
    try {
      current.exports.rhapsode_close(handle);
    } catch {
      poisonInstance();
    }
  }
}

function invokeConstruct<T>(
  op: number,
  req: Uint8Array,
  finish: (r: RespReader, handle: number, instanceId: number) => T,
): T {
  const inst = requireWasm();
  const { status, outPtr, outLen } = callWasm(inst, op, 0, req);
  if (status !== 0) {
    const out = outLen > 0
      ? new Uint8Array(inst.exports.memory.buffer, outPtr, outLen).slice()
      : new Uint8Array(0);
    throwStatus(status, new RespReader(out));
  }
  let reader: RespReader;
  let handle: number;
  try {
    const out = outLen > 0
      ? new Uint8Array(inst.exports.memory.buffer, outPtr, outLen).slice()
      : new Uint8Array(0);
    reader = new RespReader(out);
    handle = reader.u32();
  } catch (err) {
    // Wasm allocated a replica handle we cannot identify to close; poison the instance.
    poisonInstance();
    throw err;
  }
  try {
    return finish(reader, handle, inst.id);
  } catch (err) {
    closeHandle(handle, inst.id);
    throw err;
  }
}

function invoke(op: number, handle: number, instanceId: number, req?: Uint8Array): { r: RespReader; instanceId: number } {
  const inst = requireWasm();
  if (instanceId !== 0 && inst.id !== instanceId) {
    throw refusal("replica is closed", "code", "Closed");
  }
  const { status, outPtr, outLen } = callWasm(inst, op, handle, req);
  // Copy response out immediately before any further Wasm calls can grow/reuse linear memory.
  const out = outLen > 0
    ? new Uint8Array(inst.exports.memory.buffer, outPtr, outLen).slice()
    : new Uint8Array(0);
  const reader = new RespReader(out);
  if (status !== 0) throwStatus(status, reader);
  return { r: reader, instanceId: inst.id };
}

function throwCommittedUnavailable(postCommitCode: "ChangeUnavailable" | "DeltaUnavailable"): never {
  const message = postCommitCode === "ChangeUnavailable"
    ? "edit applied, but its change could not be encoded; use changesSince"
    : "change applied, but its delta could not be built; rebuild mirror from replica";
  throw refusal(message, "code", postCommitCode);
}

function invokeCommitted<T>(
  op: number,
  handle: number,
  instanceId: number,
  req: Uint8Array,
  postCommitCode: "ChangeUnavailable" | "DeltaUnavailable",
  decode: (r: RespReader) => T,
): T {
  const inst = requireWasm();
  if (instanceId !== 0 && inst.id !== instanceId) {
    throw refusal("replica is closed", "code", "Closed");
  }
  const { status, outPtr, outLen } = callWasm(inst, op, handle, req);
  if (status === 1) {
    // Read refusal directly from linear memory (fixed-size <= 82 B, no slice copy) so an
    // unreadable pointer surfaces as an indeterminate ABI error rather than a false commit.
    const view = outLen > 0
      ? new Uint8Array(inst.exports.memory.buffer, outPtr, outLen)
      : new Uint8Array(0);
    if (view.byteLength >= 1 && view[0] === 28) {
      throwCommittedUnavailable("ChangeUnavailable");
    }
    if (view.byteLength >= 1 && view[0] === 29) {
      throwCommittedUnavailable("DeltaUnavailable");
    }
    throwStatus(1, new RespReader(view));
  }
  if (status !== 0) {
    throwStatus(status, new RespReader(new Uint8Array(0)));
  }
  // Status 0 means Wasm already committed the edit/merge; any response-copy or decoding
  // failure must surface as an explicit post-commit refusal rather than an ordinary exception.
  try {
    const out = outLen > 0
      ? new Uint8Array(inst.exports.memory.buffer, outPtr, outLen).slice()
      : new Uint8Array(0);
    return decode(new RespReader(out));
  } catch {
    throwCommittedUnavailable(postCommitCode);
  }
}

// Strict pure-ES2022 input validation matching `ts/index.ts`.
function sole(given: IArguments): void {
  if (given.length > 1) throw new TypeError("expected one argument");
}

function checkCount(value: unknown, name: string, max: number): number {
  if (typeof value !== "number") {
    throw new TypeError(`${name} must be a number`);
  }
  if (!Number.isInteger(value) || value < 0 || value > max) {
    throw new RangeError(`${name} must be an integer between 0 and ${max}`);
  }
  return value;
}

function checkBigInt(value: unknown, name: string, max: bigint): bigint {
  if (typeof value !== "bigint") throw new TypeError(`${name} must be a bigint`);
  if (value < 0n || value > max) throw new RangeError(`${name} is out of range`);
  return value;
}

function checkBytes(value: unknown, maxLen: number): Uint8Array {
  if (!isUint8Array(value)) throw new TypeError("expected Uint8Array");
  // Rejects detached buffers AND out-of-bounds views of resized ArrayBuffers before reading length.
  uint8Values.call(value);
  const buf = (typedArrayBuffer ? typedArrayBuffer.call(value) : value.buffer) as ArrayBufferLike;
  if (!isArrayBuffer(buf)) {
    throw new TypeError("shared buffers are unsupported");
  }
  const byteOffset = (typedArrayByteOffset ? typedArrayByteOffset.call(value) : value.byteOffset) as number;
  const byteLength = (typedArrayByteLength ? typedArrayByteLength.call(value) : value.byteLength) as number;
  if (isDetachedBuffer(buf as ArrayBuffer, byteLength)) {
    throw new TypeError("detached buffer");
  }
  if (byteLength > maxLen) {
    throw new RangeError(`expected at most ${maxLen} bytes`);
  }
  return new Uint8Array(buf, byteOffset, byteLength);
}

function checkString(value: unknown, maxScalars?: number): string {
  if (typeof value !== "string") throw new TypeError("expected string");
  if (maxScalars !== undefined && value.length > 2 * maxScalars) {
    throw new RangeError(`expected at most ${maxScalars} Unicode scalars`);
  }
  // Validate surrogate pairing across the whole bounded string before checking scalar count,
  // matching ts/src/convert.rs (UTF-16 unit ceiling -> surrogate validation -> scalar ceiling).
  let scalars = 0;
  for (let i = 0; i < value.length; i += 1) {
    const code = value.charCodeAt(i);
    if (code >= 0xd800 && code <= 0xdbff) {
      const next = i + 1 < value.length ? value.charCodeAt(i + 1) : 0;
      if (next >= 0xdc00 && next <= 0xdfff) {
        i += 1;
      } else {
        throw new TypeError("unpaired UTF-16 surrogate");
      }
    } else if (code >= 0xdc00 && code <= 0xdfff) {
      throw new TypeError("unpaired UTF-16 surrogate");
    }
    scalars += 1;
  }
  if (maxScalars !== undefined && scalars > maxScalars) {
    throw new RangeError(`expected at most ${maxScalars} Unicode scalars`);
  }
  return value;
}

function isRootPrototype(proto: object): boolean {
  if (proto === Object.prototype) return true;
  const ctor = Object.getOwnPropertyDescriptor(proto, "constructor")?.value;
  return typeof ctor === "function" && sourceOf.call(ctor) === OBJECT_SOURCE && ctor.prototype === proto;
}

function fields<K extends string>(record: unknown, allowed: readonly K[]): Record<K, unknown> {
  if (typeof record !== "object" || record === null || Array.isArray(record)) {
    throw new TypeError("expected a plain object");
  }
  const proto = Object.getPrototypeOf(record);
  if (proto !== null && !isRootPrototype(proto)) {
    throw new TypeError("expected a plain object");
  }
  const ownKeys = new Set<string>();
  for (const key of Reflect.ownKeys(record)) {
    if (typeof key !== "string" || !allowed.includes(key as K)) {
      throw new TypeError(`expected only ${allowed.join(", ")}`);
    }
    ownKeys.add(key);
  }
  const out = Object.create(null) as Record<K, unknown>;
  // Read each allowed property descriptor independently of `ownKeys` so a Proxy cannot hide
  // an explicit zero ceiling from enumeration and fall back to defaults.
  for (const name of allowed) {
    const desc = Object.getOwnPropertyDescriptor(record, name);
    if (desc !== undefined) {
      if (!Object.hasOwn(desc, "value")) {
        throw new TypeError("expected data properties");
      }
      if (!ownKeys.has(name)) {
        throw new TypeError("inconsistent option property visibility");
      }
      out[name] = desc.value;
    } else if (ownKeys.has(name)) {
      throw new TypeError("inconsistent option property visibility");
    } else if (name in record) {
      throw new TypeError(`inherited option ${name}`);
    }
  }
  return out;
}

function readBatchEntry(edits: readonly unknown[], index: number): unknown {
  const desc = Object.getOwnPropertyDescriptor(edits, index);
  if (!desc || !Object.hasOwn(desc, "value")) {
    throw new TypeError("expected dense array of plain edit objects");
  }
  return desc.value;
}

function checkScope(given: Scope | bigint): Scope {
  if (typeof given === "bigint") {
    const object = checkBigInt(given, "object", U128_MAX);
    return define({} as Scope, ["object", object, "domain", 0n, "generation", 0n]);
  }
  const f = fields(given, ["object", "domain", "generation"]);
  const object = checkBigInt(f.object, "object", U128_MAX);
  const domain = checkBigInt(f.domain, "domain", U128_MAX);
  const generation = checkBigInt(f.generation, "generation", U64_MAX);
  return define({} as Scope, ["object", object, "domain", domain, "generation", generation]);
}

function checkLimits(given: unknown): { limits: CollectionLimits; mask: number } {
  const base: {
    maxLive: number;
    maxStations: number;
    maxRuns: number;
    maxKeys: number;
    maxVersions: number;
  } = { ...DEFAULT_LIMITS };
  if (given === undefined) return { limits: base, mask: 0 };
  const f = fields(given, ["maxLive", "maxStations", "maxRuns", "maxKeys", "maxVersions"]);
  let mask = 0;
  const keys = ["maxLive", "maxStations", "maxRuns", "maxKeys", "maxVersions"] as const;
  keys.forEach((key, bit) => {
    if (f[key] !== undefined) {
      base[key] = checkCount(f[key], key, MAX_LIMITS[key]);
      mask |= 1 << bit;
    }
  });
  return { limits: base, mask };
}

function checkBias(bias: unknown): number {
  if (bias === undefined) return 0;
  if (typeof bias !== "string") throw new TypeError("expected string");
  if (bias.length > 5) throw new RangeError("bias must be 'left' or 'right'");
  if (bias === "left") return 0;
  if (bias === "right") return 1;
  checkString(bias);
  throw new RangeError("bias must be 'left' or 'right'");
}

const disposeSymbol: typeof Symbol.dispose = Symbol.dispose ?? Symbol.for("Symbol.dispose");

/** Read the unverified header of any RHAP frame to route it by family and scope.
 * Does not verify the CRC-32 checksum or authenticate the sender. */
export function peek(frame: Uint8Array): Header {
  const raw = checkBytes(frame, Number.MAX_SAFE_INTEGER);
  // RHAP v1 headers are exactly 47 bytes; pass only the prefix so large frames avoid extra copies.
  const prefix = raw.byteLength > 47 ? raw.subarray(0, 47) : raw;
  const req = new ReqBuilder(prefix.byteLength + 4);
  req.bytes(prefix);
  const { r } = invoke(0, 0, 0, req.finish());
  const familyTag = r.u8();
  const kindTag = r.u8();
  const family = FAMILIES[familyTag];
  const kind = KINDS[kindTag];
  if (family === undefined || kind === undefined) {
    throw new Error("invalid Wasm header tag");
  }
  const scope = r.scope();
  return define({} as Header, ["family", family, "kind", kind, "scope", scope]);
}

/** @internal */
class Recovery {
  readonly #brand = undefined;
  constructor(readonly snapshot: Uint8Array) {
    void this.#brand;
  }
}

function ensureLiveHandle(handle: number, instanceId: number): void {
  const inst = requireWasm();
  if (handle === 0 || (instanceId !== 0 && inst.id !== instanceId)) {
    throw refusal("replica is closed", "code", "Closed");
  }
}

let crc32Table: Uint32Array | null = null;

function crc32IsoHdlc(bytes: Uint8Array, end: number): number {
  let table = crc32Table;
  if (table === null) {
    table = new Uint32Array(256);
    for (let i = 0; i < 256; i += 1) {
      let c = i;
      for (let b = 0; b < 8; b += 1) {
        c = (c & 1) !== 0 ? 0xedb8_8320 ^ (c >>> 1) : c >>> 1;
      }
      table[i] = c >>> 0;
    }
    crc32Table = table;
  }
  let crc = 0xffff_ffff;
  for (let i = 0; i < end; i += 1) {
    crc = table[(crc ^ bytes[i]!) & 0xff]! ^ (crc >>> 8);
  }
  return (~crc) >>> 0;
}

function isKnownKindForFamily(family: number, kind: number): boolean {
  if (kind >= 1 && kind <= 3) return true;
  if (kind === 4) return family === 5;
  if (kind === 5) return family === 4;
  return false;
}

function preflightCollectionFrame(raw: Uint8Array, familyIndex: number): void {
  const hasMagic =
    raw.byteLength >= 4 &&
    raw[0] === 0x52 &&
    raw[1] === 0x48 &&
    raw[2] === 0x41 &&
    raw[3] === 0x50;
  if (!hasMagic && raw.byteLength > TEXT_FRAMING_BYTES) {
    throw refusal("invalid frame format", "code", "InvalidFormat");
  }
  // Enforce the exact kind-specific collection claim ceiling (1,392,699 B) before copying into Wasm,
  // matching `src/domain/frame.rs::Frames::open` precedence (before CRC-32).
  if (
    hasMagic &&
    raw.byteLength > MAX_COLLECTION_CLAIM_BYTES &&
    raw[4] === 1 &&
    raw[5] === familyIndex + 1 &&
    raw[6] === 2
  ) {
    throw refusal("invalid frame format", "code", "InvalidFormat");
  }
}

// Preflight Text frames before allocating request buffers or copying into Wasm linear memory,
// preserving the exact check order in `src/envelope.rs::open` and `src/wire.rs::open`.
function preflightTextFrame(
  raw: Uint8Array,
  maxRetained: number,
  expectedKinds: readonly number[],
  elementBytes: number,
): void {
  const maxBytes = TEXT_FRAMING_BYTES + elementBytes * maxRetained;
  const hasMagic =
    raw.byteLength >= 4 &&
    raw[0] === 0x52 &&
    raw[1] === 0x48 &&
    raw[2] === 0x41 &&
    raw[3] === 0x50;
  // Reject non-RHAP payloads above the minimum frame size without allocating or copying.
  if (!hasMagic && (raw.byteLength > maxBytes || raw.byteLength > TEXT_FRAMING_BYTES)) {
    throw refusal("invalid frame format", "code", "InvalidFormat");
  }
  // Enforce the absolute Text Claim ceiling (28,000,035 B) BEFORE checking `raw.byteLength <= maxBytes`
  // so max-retention replicas never copy an oversized Text Claim into Wasm.
  if (
    hasMagic &&
    raw.byteLength > MAX_TEXT_CLAIM_BYTES &&
    raw[4] === 1 &&
    raw[5] === 4 &&
    raw[6] === 2
  ) {
    throw refusal("invalid frame format", "code", "InvalidFormat");
  }
  if (raw.byteLength <= maxBytes) return;
  // `raw.byteLength > maxBytes >= 35`, so header (7 bytes) and checksum (4 bytes) are in bounds.
  const version = raw[4]!;
  const family = raw[5]!;
  const kind = raw[6]!;
  if (version === 1 && family === 4 && isKnownKindForFamily(family, kind)) {
    if (expectedKinds.includes(kind)) {
      const required = Math.ceil((raw.byteLength - TEXT_FRAMING_BYTES) / elementBytes);
      throw refusal(
        "replica limit exceeded",
        "code",
        "LimitExceeded",
        "limit",
        maxRetained,
        "required",
        BigInt(required),
      );
    }
  }
  // Any other oversized RHAP frame cannot match a valid frame within `maxBytes`; verify its
  // checksum in place without copying into Wasm and report the exact envelope error.
  const payloadEnd = raw.byteLength - 4;
  const stored =
    ((raw[payloadEnd]! << 24) |
      (raw[payloadEnd + 1]! << 16) |
      (raw[payloadEnd + 2]! << 8) |
      raw[payloadEnd + 3]!) >>>
    0;
  if (crc32IsoHdlc(raw, payloadEnd) !== stored) {
    throw refusal("frame checksum mismatch", "code", "ChecksumMismatch");
  }
  if (version !== 1) {
    throw refusal("unknown frame version", "code", "UnknownVersion");
  }
  if (family < 1 || family > 5) {
    throw refusal("unknown frame family", "code", "UnknownFamily");
  }
  if (!isKnownKindForFamily(family, kind)) {
    throw refusal("unknown frame kind", "code", "UnknownKind");
  }
  throw refusal("unexpected frame kind or family", "code", "Unexpected");
}

/** An in-memory exclusive writer over a bounded, mergeable Unicode scalar sequence.
 * Host responsibilities: assign a unique `exclusiveStation` per simultaneous writer,
 * reuse a station on `restore` only from a verified snapshot covering all prior writes
 * (always allocate a fresh station for unverified client caches such as IndexedDB/OPFS),
 * and authenticate peers before delivering frames (RHAP CRC-32 checks integrity only). */
export class Text {
  static readonly MAX_RETAINED = MAX_RETAINED;
  static readonly DEFAULT_MAX_RETAINED = DEFAULT_MAX_RETAINED;

  #handle: number;
  readonly #instanceId: number;
  readonly document: bigint;
  readonly station: number;
  readonly maxRetained: number;

  constructor(document: bigint, options: TextOptions);
  /** @internal */
  constructor(document: Recovery, options: TextOptions);
  constructor(document: bigint | Recovery, options: TextOptions) {
    const opts = fields(options, ["exclusiveStation", "maxRetained"]);
    const station = checkCount(opts.exclusiveStation, "exclusiveStation", U32_MAX);
    const maxRetained = opts.maxRetained === undefined
      ? DEFAULT_MAX_RETAINED
      : checkCount(opts.maxRetained, "maxRetained", MAX_RETAINED);
    let handle = 0;
    let instanceId = 0;
    let doc: bigint;
    if (document instanceof Recovery) {
      const snap = checkBytes(document.snapshot, MAX_TEXT_FRAME_BYTES);
      requireWasm();
      preflightTextFrame(snap, maxRetained, [3], TEXT_EDIT_ELEMENT_BYTES);
      const req = new ReqBuilder(snap.byteLength + 16);
      req.u32(station);
      req.u32(maxRetained);
      req.bytes(snap);
      const built = invokeConstruct(2, req.finish(), (r, h, id) => ({
        handle: h,
        instanceId: id,
        doc: r.u128(),
      }));
      handle = built.handle;
      instanceId = built.instanceId;
      doc = built.doc;
    } else {
      const checkedDoc = checkBigInt(document, "document", U128_MAX);
      const req = new ReqBuilder(24);
      req.u128(checkedDoc);
      req.u32(station);
      req.u32(maxRetained);
      const built = invokeConstruct(1, req.finish(), (_r, h, id) => ({
        handle: h,
        instanceId: id,
      }));
      handle = built.handle;
      instanceId = built.instanceId;
      doc = checkedDoc;
    }
    try {
      this.#handle = handle;
      this.#instanceId = instanceId;
      this.document = doc;
      this.station = station;
      this.maxRetained = maxRetained;
      finalizer?.register(this, { instanceId, handle }, this);
      Object.freeze(this);
    } catch (err) {
      this.#handle = 0;
      closeHandle(handle, instanceId);
      throw err;
    }
  }

  /** Restore a text replica from a verified snapshot. Allocate a fresh `exclusiveStation`
   * when restoring from unverified client caches; reuse an existing station only when the
   * snapshot covers every prior write of that station. Authenticate peers before restoring
   * remote snapshots (CRC-32 checks integrity only). */
  static restore(snapshot: Uint8Array, options: TextOptions): Text {
    return new Text(new Recovery(snapshot), options);
  }

  close(): void {
    if (this.#handle !== 0) {
      const h = this.#handle;
      this.#handle = 0;
      finalizer?.unregister(this);
      if (!poisoned && current !== null && current.id === this.#instanceId) {
        try {
          current.exports.rhapsode_close(h);
        } catch (err) {
          poisonInstance();
          throw err;
        }
      }
    }
  }

  [disposeSymbol](): void {
    this.close();
  }

  get length(): number {
    return invoke(3, this.#handle, this.#instanceId).r.u32();
  }

  text(): string {
    return invoke(4, this.#handle, this.#instanceId).r.str();
  }

  slice(start: number, end: number): string {
    const s = checkCount(start, "start", U32_MAX);
    const e = checkCount(end, "end", U32_MAX);
    const req = new ReqBuilder(8);
    req.u32(s);
    req.u32(e);
    return invoke(5, this.#handle, this.#instanceId, req.finish()).r.str();
  }

  insert(offset: number, text: string): Uint8Array<ArrayBuffer> {
    return this.replace(offset, offset, text);
  }

  delete(start: number, end: number): Uint8Array<ArrayBuffer> {
    return this.replace(start, end, "");
  }

  replace(start: number, end: number, text: string): Uint8Array<ArrayBuffer> {
    const s = checkCount(start, "start", U32_MAX);
    const e = checkCount(end, "end", U32_MAX);
    const clean = checkString(text, MAX_RETAINED);
    const encoded = utf8Encode.encode(clean);
    const req = new ReqBuilder(encoded.byteLength + 12);
    req.u32(s);
    req.u32(e);
    req.bytes(encoded);
    return invokeCommitted(6, this.#handle, this.#instanceId, req.finish(), "ChangeUnavailable", r => r.sliceCopy());
  }

  snapshot(): Uint8Array<ArrayBuffer> {
    return invoke(7, this.#handle, this.#instanceId).r.sliceCopy();
  }

  claim(): Uint8Array<ArrayBuffer> {
    return invoke(8, this.#handle, this.#instanceId).r.sliceCopy();
  }

  changesSince(claim: Uint8Array): Uint8Array<ArrayBuffer> {
    const raw = checkBytes(claim, MAX_TEXT_CLAIM_BYTES);
    ensureLiveHandle(this.#handle, this.#instanceId);
    preflightTextFrame(raw, this.maxRetained, [2], TEXT_CLAIM_ELEMENT_BYTES);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    return invoke(9, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  /** Merge an authenticated peer change or snapshot. RHAP CRC-32 detects corruption only
   * and does not authenticate the sender. If this throws `RhapsodeError` with code
   * `"DeltaUnavailable"`, the merge already committed; refresh any mirror from `text()`. */
  receive(frame: Uint8Array): boolean {
    const raw = checkBytes(frame, MAX_TEXT_FRAME_BYTES);
    ensureLiveHandle(this.#handle, this.#instanceId);
    preflightTextFrame(raw, this.maxRetained, [1, 3], TEXT_EDIT_ELEMENT_BYTES);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    return invokeCommitted(10, this.#handle, this.#instanceId, req.finish(), "DeltaUnavailable", r =>
      r.bool(),
    );
  }

  /** Merge an authenticated peer change or snapshot and return sequential visible deltas.
   * RHAP CRC-32 detects corruption only and does not authenticate the sender. */
  receiveDelta(frame: Uint8Array): readonly TextDelta[] {
    const raw = checkBytes(frame, MAX_TEXT_FRAME_BYTES);
    ensureLiveHandle(this.#handle, this.#instanceId);
    preflightTextFrame(raw, this.maxRetained, [1, 3], TEXT_EDIT_ELEMENT_BYTES);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    return invokeCommitted(11, this.#handle, this.#instanceId, req.finish(), "DeltaUnavailable", r => {
      const count = r.u32();
      const items: TextDelta[] = new Array(count);
      for (let i = 0; i < count; i += 1) {
        const tag = r.u8();
        if (tag === 0) {
          setIndex(items, i, define({} as TextDelta, ["kind", "delete", "start", r.u32(), "end", r.u32()]));
        } else if (tag === 1) {
          setIndex(items, i, define({} as TextDelta, ["kind", "insert", "offset", r.u32(), "text", r.str()]));
        } else {
          throw new Error(`invalid Wasm text delta tag: ${tag}`);
        }
      }
      return items;
    });
  }

  anchorAt(offset: number, bias?: AnchorBias): Uint8Array<ArrayBuffer> {
    const off = checkCount(offset, "offset", U32_MAX);
    const b = checkBias(bias);
    const req = new ReqBuilder(5);
    req.u32(off);
    req.u8(b);
    return invoke(12, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  resolveAnchor(anchor: Uint8Array): number | null {
    const raw = checkBytes(anchor, Number.MAX_SAFE_INTEGER);
    if (raw.byteLength !== 38) {
      throw refusal("invalid frame format", "code", "InvalidFormat");
    }
    const req = new ReqBuilder(42);
    req.bytes(raw);
    const { r } = invoke(13, this.#handle, this.#instanceId, req.finish());
    return r.bool() ? r.u32() : null;
  }

  /** Build a zero-tombstone snapshot for a fresh generation ID.
   * Cutover preconditions: freeze writes on the old generation, drain every participating writer's
   * acknowledged frontier via `claim()` / `changesSince()`, fence or reconcile unreachable writers,
   * share one compacted base under a reserved non-writing `seedStation`, and invalidate old anchors. */
  compactSnapshot(nextDocument: bigint, options: CompactOptions): Uint8Array<ArrayBuffer> {
    const nextDoc = checkBigInt(nextDocument, "nextDocument", U128_MAX);
    const opts = fields(options, ["seedStation", "maxRetained"]);
    const seed = checkCount(opts.seedStation, "seedStation", U32_MAX);
    const hasMax = opts.maxRetained !== undefined;
    const maxRetained = hasMax ? checkCount(opts.maxRetained, "maxRetained", MAX_RETAINED) : 0;
    const req = new ReqBuilder(25);
    req.u128(nextDoc);
    req.u32(seed);
    req.u8(hasMax ? 1 : 0);
    req.u32(maxRetained);
    return invoke(14, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  get utf16Length(): number {
    return invoke(15, this.#handle, this.#instanceId).r.u32();
  }

  get utf8Length(): number {
    const { r } = invoke(15, this.#handle, this.#instanceId);
    r.u32();
    return r.u32();
  }

  get lineCount(): number {
    const { r } = invoke(15, this.#handle, this.#instanceId);
    r.u32();
    r.u32();
    return r.u32();
  }

  scalarToUtf16(offset: number): number {
    const req = new ReqBuilder(9);
    req.u8(0);
    req.u32(checkCount(offset, "offset", U32_MAX));
    req.u32(0);
    return invoke(16, this.#handle, this.#instanceId, req.finish()).r.u32();
  }

  utf16ToScalar(offset: number): number {
    const req = new ReqBuilder(9);
    req.u8(1);
    req.u32(checkCount(offset, "offset", U32_MAX));
    req.u32(0);
    return invoke(16, this.#handle, this.#instanceId, req.finish()).r.u32();
  }

  scalarToUtf8(offset: number): number {
    const req = new ReqBuilder(9);
    req.u8(2);
    req.u32(checkCount(offset, "offset", U32_MAX));
    req.u32(0);
    return invoke(16, this.#handle, this.#instanceId, req.finish()).r.u32();
  }

  utf8ToScalar(offset: number): number {
    const req = new ReqBuilder(9);
    req.u8(3);
    req.u32(checkCount(offset, "offset", U32_MAX));
    req.u32(0);
    return invoke(16, this.#handle, this.#instanceId, req.finish()).r.u32();
  }

  offsetToLineCol(offset: number): LineCol {
    const req = new ReqBuilder(9);
    req.u8(4);
    req.u32(checkCount(offset, "offset", U32_MAX));
    req.u32(0);
    const { r } = invoke(16, this.#handle, this.#instanceId, req.finish());
    return define({} as LineCol, ["line", r.u32(), "column", r.u32()]);
  }

  lineColToOffset(line: number, column: number): number {
    const req = new ReqBuilder(9);
    req.u8(5);
    req.u32(checkCount(line, "line", U32_MAX));
    req.u32(checkCount(column, "column", U32_MAX));
    return invoke(16, this.#handle, this.#instanceId, req.finish()).r.u32();
  }
}

let readCollectionSlot!: (self: Collection, expectedFamily: number) => {
  handle: number;
  instanceId: number;
};

abstract class Collection {
  static {
    readCollectionSlot = (self, expectedFamily) => {
      if (self.#family !== expectedFamily) throw new TypeError("mismatched collection receiver");
      return { handle: self.#handle, instanceId: self.#instanceId };
    };
  }

  #handle: number;
  readonly #instanceId: number;
  readonly #family: number;
  readonly scope: Scope;
  readonly station: number;

  /** @internal */
  protected constructor(family: number, scope: Scope | bigint | Recovery, options: CollectionOptions) {
    const opts = fields(options, ["exclusiveStation", "limits"]);
    const station = checkCount(opts.exclusiveStation, "exclusiveStation", U32_MAX);
    const { limits } = checkLimits(opts.limits);
    this.#family = family;
    let handle = 0;
    let instanceId = 0;
    let resolvedScope: Scope;
    if (scope instanceof Recovery) {
      const snap = checkBytes(scope.snapshot, MAX_COLLECTION_FRAME_BYTES);
      requireWasm();
      preflightCollectionFrame(snap, family);
      const req = new ReqBuilder(snap.byteLength + 32);
      req.u8(family);
      req.u32(station);
      req.limits(limits);
      req.bytes(snap);
      const built = invokeConstruct(21, req.finish(), (r, h, id) => ({
        handle: h,
        instanceId: id,
        scope: Object.freeze(r.scope()),
      }));
      handle = built.handle;
      instanceId = built.instanceId;
      resolvedScope = built.scope;
    } else {
      const checked = Object.freeze(checkScope(scope));
      const req = new ReqBuilder(65);
      req.u8(family);
      req.scope(checked);
      req.u32(station);
      req.limits(limits);
      const built = invokeConstruct(20, req.finish(), (_r, h, id) => ({
        handle: h,
        instanceId: id,
      }));
      handle = built.handle;
      instanceId = built.instanceId;
      resolvedScope = checked;
    }
    try {
      this.#handle = handle;
      this.#instanceId = instanceId;
      this.scope = resolvedScope;
      this.station = station;
      finalizer?.register(this, { instanceId, handle }, this);
      Object.freeze(this);
    } catch (err) {
      this.#handle = 0;
      closeHandle(handle, instanceId);
      throw err;
    }
  }

  close(): void {
    if (this.#handle !== 0) {
      const h = this.#handle;
      this.#handle = 0;
      finalizer?.unregister(this);
      if (!poisoned && current !== null && current.id === this.#instanceId) {
        try {
          current.exports.rhapsode_close(h);
        } catch (err) {
          poisonInstance();
          throw err;
        }
      }
    }
  }

  [disposeSymbol](): void {
    this.close();
  }

  get limits(): CollectionLimits {
    const req = new ReqBuilder(1);
    req.u8(this.#family);
    return Object.freeze(invoke(22, this.#handle, this.#instanceId, req.finish()).r.limits());
  }

  setLimits(limits: Partial<CollectionLimits>): void {
    if (limits === undefined) throw new TypeError("expected limits object");
    const { limits: parsed, mask } = checkLimits(limits);
    const req = new ReqBuilder(22);
    req.u8(this.#family);
    req.u8(mask);
    req.limits(parsed);
    invoke(23, this.#handle, this.#instanceId, req.finish());
  }

  snapshot(): Uint8Array<ArrayBuffer> {
    const req = new ReqBuilder(1);
    req.u8(this.#family);
    return invoke(24, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  claim(): Uint8Array<ArrayBuffer> {
    const req = new ReqBuilder(1);
    req.u8(this.#family);
    return invoke(25, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  changesSince(claim: Uint8Array): Uint8Array<ArrayBuffer> {
    sole(arguments);
    const raw = checkBytes(claim, MAX_COLLECTION_FRAME_BYTES);
    ensureLiveHandle(this.#handle, this.#instanceId);
    preflightCollectionFrame(raw, this.#family);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(this.#family);
    req.bytes(raw);
    return invoke(26, this.#handle, this.#instanceId, req.finish()).r.sliceCopy();
  }

  /** Merge an authenticated peer change or snapshot. RHAP CRC-32 detects corruption only
   * and does not authenticate the sender. If this throws `RhapsodeError` with code
   * `"DeltaUnavailable"`, the merge already committed; refresh any mirror from the replica. */
  receive(frame: Uint8Array): boolean {
    const raw = checkBytes(frame, MAX_COLLECTION_FRAME_BYTES);
    ensureLiveHandle(this.#handle, this.#instanceId);
    preflightCollectionFrame(raw, this.#family);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(this.#family);
    req.bytes(raw);
    return invokeCommitted(27, this.#handle, this.#instanceId, req.finish(), "DeltaUnavailable", r =>
      r.bool(),
    );
  }

  protected decodeApplied(r: RespReader): Applied {
    const change = r.sliceCopy();
    const count = r.u32();
    const events: ElementId[] = new Array(count);
    for (let i = 0; i < count; i += 1) {
      setIndex(events, i, r.element(this.scope));
    }
    return define({} as Applied, ["change", change, "events", events]);
  }
}

/** Keeps concurrent assignments side by side until observed.
 * Assign a unique `exclusiveStation` per simultaneous writer, allocate a fresh station
 * when restoring from unverified client caches, and authenticate peers before frame delivery. */
export class MultiValueRegister extends Collection {
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super(0, scope, options);
  }

  static restore(snapshot: Uint8Array, options: CollectionOptions): MultiValueRegister {
    return new MultiValueRegister(new Recovery(snapshot), options);
  }

  read(): Read {
    const { handle, instanceId } = readCollectionSlot(this, 0);
    const req = new ReqBuilder(1);
    req.u8(0);
    return invoke(29, handle, instanceId, req.finish()).r.read(this.scope);
  }

  versions(): readonly Version[] {
    const { handle, instanceId } = readCollectionSlot(this, 0);
    const req = new ReqBuilder(1);
    req.u8(0);
    const { r } = invoke(30, handle, instanceId, req.finish());
    const count = r.u32();
    const items: Version[] = new Array(count);
    for (let i = 0; i < count; i += 1) {
      const element = r.element(this.scope);
      const value = r.sliceCopy();
      setIndex(items, i, define({} as Version, ["element", element, "value", value]));
    }
    return items;
  }

  assign(value: Uint8Array): Applied {
    readCollectionSlot(this, 0);
    return this.applyBatch([define(Object.create(null) as RegisterEdit, ["kind", "assign", "value", value])]);
  }

  clear(): Applied {
    readCollectionSlot(this, 0);
    return this.applyBatch([define(Object.create(null) as RegisterEdit, ["kind", "clear"])]);
  }

  applyBatch(edits: readonly RegisterEdit[]): Applied {
    sole(arguments);
    readCollectionSlot(this, 0);
    if (!Array.isArray(edits)) throw new TypeError("expected array of edits");
    const len = checkCount(edits.length, "edits.length", MAX_BATCH_EDITS);
    // Phase 1: finish all caller-controlled property access before validating/copying byte views.
    const tags = new Uint8Array(len);
    const values: unknown[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      const f = fields(readBatchEntry(edits, i), ["kind", "value"]);
      if (f.kind === "assign") {
        tags[i] = 0;
        setIndex(values, i, f.value);
      } else if (f.kind === "clear" && !Object.hasOwn(f, "value")) {
        tags[i] = 1;
      } else {
        throw new TypeError("expected register assign or clear");
      }
    }
    // Phase 2: validate all byte operands and compute exact encoded length before allocating.
    const { handle, instanceId } = readCollectionSlot(this, 0);
    let totalBytes = 5; // 1-byte family + 4-byte count
    const checkedValues: (Uint8Array | undefined)[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      totalBytes += 1;
      if (tags[i] === 0) {
        const val = checkBytes(values[i], MAX_ITEM_BYTES);
        totalBytes += 4 + val.byteLength;
        if (totalBytes > MAX_IN_BYTES) {
          throw new RangeError(`request exceeds ${MAX_IN_BYTES} bytes`);
        }
        setIndex(checkedValues, i, val);
      }
    }
    const req = new ReqBuilder(totalBytes);
    req.u8(0);
    req.u32(len);
    for (let i = 0; i < len; i += 1) {
      const tag = tags[i]!;
      req.u8(tag);
      if (tag === 0) req.bytes(checkedValues[i]!);
    }
    return invokeCommitted(28, handle, instanceId, req.finish(), "ChangeUnavailable", r =>
      this.decodeApplied(r),
    );
  }
}

/** Keeps a key that was inserted concurrently with its removal.
 * Assign a unique `exclusiveStation` per simultaneous writer, allocate a fresh station
 * when restoring from unverified client caches, and authenticate peers before frame delivery. */
export class ObservedSet extends Collection {
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super(1, scope, options);
  }

  static restore(snapshot: Uint8Array, options: CollectionOptions): ObservedSet {
    return new ObservedSet(new Recovery(snapshot), options);
  }

  get size(): number {
    const { handle, instanceId } = readCollectionSlot(this, 1);
    const req = new ReqBuilder(1);
    req.u8(1);
    return invoke(31, handle, instanceId, req.finish()).r.u32();
  }

  has(key: Uint8Array): boolean {
    const { handle, instanceId } = readCollectionSlot(this, 1);
    const raw = checkBytes(key, MAX_ITEM_BYTES);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(1);
    req.bytes(raw);
    return invoke(32, handle, instanceId, req.finish()).r.bool();
  }

  keys(): readonly Uint8Array<ArrayBuffer>[] {
    const { handle, instanceId } = readCollectionSlot(this, 1);
    const req = new ReqBuilder(1);
    req.u8(1);
    const { r } = invoke(33, handle, instanceId, req.finish());
    const count = r.u32();
    const out: Uint8Array<ArrayBuffer>[] = new Array(count);
    for (let i = 0; i < count; i += 1) setIndex(out, i, r.sliceCopy());
    return out;
  }

  [Symbol.iterator](): IterableIterator<Uint8Array<ArrayBuffer>> {
    return this.keys()[Symbol.iterator]();
  }

  additions(key: Uint8Array): readonly ElementId[] {
    const { handle, instanceId } = readCollectionSlot(this, 1);
    const raw = checkBytes(key, MAX_ITEM_BYTES);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    const { r } = invoke(34, handle, instanceId, req.finish());
    const count = r.u32();
    const out: ElementId[] = new Array(count);
    for (let i = 0; i < count; i += 1) setIndex(out, i, r.element(this.scope));
    return out;
  }

  insert(key: Uint8Array): Applied {
    readCollectionSlot(this, 1);
    return this.applyBatch([define(Object.create(null) as SetEdit, ["kind", "insert", "key", key])]);
  }

  remove(key: Uint8Array): Applied {
    readCollectionSlot(this, 1);
    return this.applyBatch([define(Object.create(null) as SetEdit, ["kind", "remove", "key", key])]);
  }

  applyBatch(edits: readonly SetEdit[]): Applied {
    sole(arguments);
    readCollectionSlot(this, 1);
    if (!Array.isArray(edits)) throw new TypeError("expected array of edits");
    const len = checkCount(edits.length, "edits.length", MAX_BATCH_EDITS);
    const tags = new Uint8Array(len);
    const keys: unknown[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      const f = fields(readBatchEntry(edits, i), ["kind", "key"]);
      if (f.kind !== "insert" && f.kind !== "remove") {
        throw new TypeError("expected set insert or remove");
      }
      tags[i] = f.kind === "insert" ? 0 : 1;
      setIndex(keys, i, f.key);
    }
    const { handle, instanceId } = readCollectionSlot(this, 1);
    let totalBytes = 5;
    const checkedKeys: Uint8Array[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      const key = checkBytes(keys[i], MAX_ITEM_BYTES);
      totalBytes += 5 + key.byteLength;
      if (totalBytes > MAX_IN_BYTES) {
        throw new RangeError(`request exceeds ${MAX_IN_BYTES} bytes`);
      }
      setIndex(checkedKeys, i, key);
    }
    const req = new ReqBuilder(totalBytes);
    req.u8(1);
    req.u32(len);
    for (let i = 0; i < len; i += 1) {
      req.u8(tags[i]!);
      req.bytes(checkedKeys[i]!);
    }
    return invokeCommitted(28, handle, instanceId, req.finish(), "ChangeUnavailable", r =>
      this.decodeApplied(r),
    );
  }

  receiveDelta(this: ObservedSet, frame: Uint8Array): SetDelta {
    const { handle, instanceId } = readCollectionSlot(this, 1);
    const raw = checkBytes(frame, MAX_COLLECTION_FRAME_BYTES);
    ensureLiveHandle(handle, instanceId);
    preflightCollectionFrame(raw, 1);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    return invokeCommitted(36, handle, instanceId, req.finish(), "DeltaUnavailable", r => {
      const addedLen = r.u32();
      const added: Uint8Array<ArrayBuffer>[] = new Array(addedLen);
      for (let i = 0; i < addedLen; i += 1) setIndex(added, i, r.sliceCopy());
      const removedLen = r.u32();
      const removed: Uint8Array<ArrayBuffer>[] = new Array(removedLen);
      for (let i = 0; i < removedLen; i += 1) setIndex(removed, i, r.sliceCopy());
      return define({} as SetDelta, ["added", added, "removed", removed]);
    });
  }
}

/** Keeps concurrent values of a key side by side.
 * Assign a unique `exclusiveStation` per simultaneous writer, allocate a fresh station
 * when restoring from unverified client caches, and authenticate peers before frame delivery. */
export class ObservedMap extends Collection {
  constructor(scope: Scope | bigint, options: CollectionOptions);
  /** @internal */
  constructor(scope: Recovery, options: CollectionOptions);
  constructor(scope: Scope | bigint | Recovery, options: CollectionOptions) {
    super(2, scope, options);
  }

  static restore(snapshot: Uint8Array, options: CollectionOptions): ObservedMap {
    return new ObservedMap(new Recovery(snapshot), options);
  }

  get size(): number {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const req = new ReqBuilder(1);
    req.u8(2);
    return invoke(31, handle, instanceId, req.finish()).r.u32();
  }

  has(key: Uint8Array): boolean {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const raw = checkBytes(key, MAX_ITEM_BYTES);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(2);
    req.bytes(raw);
    return invoke(32, handle, instanceId, req.finish()).r.bool();
  }

  keys(): readonly Uint8Array<ArrayBuffer>[] {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const req = new ReqBuilder(1);
    req.u8(2);
    const { r } = invoke(33, handle, instanceId, req.finish());
    const count = r.u32();
    const out: Uint8Array<ArrayBuffer>[] = new Array(count);
    for (let i = 0; i < count; i += 1) setIndex(out, i, r.sliceCopy());
    return out;
  }

  [Symbol.iterator](): IterableIterator<readonly [key: Uint8Array<ArrayBuffer>, read: Read]> {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const { r } = invoke(35, handle, instanceId);
    const count = r.u32();
    const out: (readonly [Uint8Array<ArrayBuffer>, Read])[] = new Array(count);
    for (let i = 0; i < count; i += 1) {
      const key = r.sliceCopy();
      const read = r.read(this.scope);
      setIndex(out, i, makePair(key, read));
    }
    return out[Symbol.iterator]();
  }

  get(key: Uint8Array): Read {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const raw = checkBytes(key, MAX_ITEM_BYTES);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(2);
    req.bytes(raw);
    return invoke(29, handle, instanceId, req.finish()).r.read(this.scope);
  }

  versions(key: Uint8Array): readonly Version[] {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const raw = checkBytes(key, MAX_ITEM_BYTES);
    const req = new ReqBuilder(raw.byteLength + 5);
    req.u8(2);
    req.bytes(raw);
    const { r } = invoke(30, handle, instanceId, req.finish());
    const count = r.u32();
    const out: Version[] = new Array(count);
    for (let i = 0; i < count; i += 1) {
      const element = r.element(this.scope);
      const value = r.sliceCopy();
      setIndex(out, i, define({} as Version, ["element", element, "value", value]));
    }
    return out;
  }

  put(key: Uint8Array, value: Uint8Array): Applied {
    readCollectionSlot(this, 2);
    return this.applyBatch([define(Object.create(null) as MapEdit, ["kind", "put", "key", key, "value", value])]);
  }

  remove(key: Uint8Array): Applied {
    readCollectionSlot(this, 2);
    return this.applyBatch([define(Object.create(null) as MapEdit, ["kind", "remove", "key", key])]);
  }

  applyBatch(edits: readonly MapEdit[]): Applied {
    sole(arguments);
    readCollectionSlot(this, 2);
    if (!Array.isArray(edits)) throw new TypeError("expected array of edits");
    const len = checkCount(edits.length, "edits.length", MAX_BATCH_EDITS);
    const tags = new Uint8Array(len);
    const keys: unknown[] = new Array(len);
    const values: unknown[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      const f = fields(readBatchEntry(edits, i), ["kind", "key", "value"]);
      if (f.kind === "put") {
        tags[i] = 0;
        setIndex(keys, i, f.key);
        setIndex(values, i, f.value);
      } else if (f.kind === "remove" && !Object.hasOwn(f, "value")) {
        tags[i] = 1;
        setIndex(keys, i, f.key);
      } else {
        throw new TypeError("expected map put or remove");
      }
    }
    const { handle, instanceId } = readCollectionSlot(this, 2);
    let totalBytes = 5;
    const checkedKeys: Uint8Array[] = new Array(len);
    const checkedValues: (Uint8Array | undefined)[] = new Array(len);
    for (let i = 0; i < len; i += 1) {
      const tag = tags[i]!;
      const key = checkBytes(keys[i], MAX_ITEM_BYTES);
      totalBytes += 5 + key.byteLength;
      setIndex(checkedKeys, i, key);
      if (tag === 0) {
        const val = checkBytes(values[i], MAX_ITEM_BYTES);
        if (key.byteLength + val.byteLength > MAX_ITEM_BYTES - 4) {
          throw new RangeError(`map entry exceeds ${MAX_ITEM_BYTES - 4} combined bytes`);
        }
        totalBytes += 4 + val.byteLength;
        setIndex(checkedValues, i, val);
      }
      if (totalBytes > MAX_IN_BYTES) {
        throw new RangeError(`request exceeds ${MAX_IN_BYTES} bytes`);
      }
    }
    const req = new ReqBuilder(totalBytes);
    req.u8(2);
    req.u32(len);
    for (let i = 0; i < len; i += 1) {
      const tag = tags[i]!;
      req.u8(tag);
      req.bytes(checkedKeys[i]!);
      if (tag === 0) req.bytes(checkedValues[i]!);
    }
    return invokeCommitted(28, handle, instanceId, req.finish(), "ChangeUnavailable", r =>
      this.decodeApplied(r),
    );
  }

  receiveDelta(this: ObservedMap, frame: Uint8Array): MapDelta {
    const { handle, instanceId } = readCollectionSlot(this, 2);
    const raw = checkBytes(frame, MAX_COLLECTION_FRAME_BYTES);
    ensureLiveHandle(handle, instanceId);
    preflightCollectionFrame(raw, 2);
    const req = new ReqBuilder(raw.byteLength + 4);
    req.bytes(raw);
    return invokeCommitted(37, handle, instanceId, req.finish(), "DeltaUnavailable", r => {
      const count = r.u32();
      const changes: MapKeyDelta[] = new Array(count);
      for (let i = 0; i < count; i += 1) {
        const key = r.sliceCopy();
        const change = r.read(this.scope);
        setIndex(changes, i, define({} as MapKeyDelta, ["key", key, "change", change]));
      }
      return define({} as MapDelta, ["changes", changes]);
    });
  }
}
