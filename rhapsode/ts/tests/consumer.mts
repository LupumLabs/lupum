import { init, initSync, Text as WasmText, type TextDelta as WasmTextDelta } from "rhapsode/wasm";
import {
  DurableText, MultiValueRegister, ObservedMap, ObservedSet, RhapsodeError, Text, peek,
  type AnchorBias, type Applied, type CompactOptions, type ErrorCode, type Header, type LineCol,
  type Manifest, type MapDelta, type MapEdit, type Read, type Receipt, type SetDelta, type TextDelta,
  type Version,
} from "rhapsode";

const opts = { exclusiveStation: 0 };
const text = new Text(42n, opts);
const edit: Uint8Array = text.insert(text.length, "🐺");
const missing: Uint8Array = text.changesSince(text.claim());
const sliced: string = text.slice(0, 1);
const bias: AnchorBias = "right";
const anchor: Uint8Array = text.anchorAt(0, bias);
const resolved: number | null = text.resolveAnchor(anchor);
const u16: number = text.utf16Length + text.scalarToUtf16(0) + text.utf16ToScalar(0);
const u8: number = text.utf8Length + text.scalarToUtf8(0) + text.utf8ToScalar(0);
const lc: LineCol = text.offsetToLineCol(0);
const off: number = text.lineColToOffset(lc.line, lc.column) + text.lineCount;
const compactOpts: CompactOptions = { seedStation: 0, maxRetained: 64 };
const nextBase: Uint8Array = text.compactSnapshot(43n, compactOpts);
const textDeltas: readonly TextDelta[] = Text.restore(text.snapshot(), { exclusiveStation: 1 }).receiveDelta(edit);
const news: boolean = Text.restore(text.snapshot(), { exclusiveStation: 1 }).receive(text.snapshot());
const versions = new MultiValueRegister({ object: 1n, domain: 2n, generation: 3n }, opts);
const read = versions.read();
const count: number = read.versions;
switch (read.kind) {
  case "empty": { const none: 0 = read.versions; break; }
  case "one": {
    const version: Version = read, value: Uint8Array = read.value;
    const counter: bigint = version.element.counter;
    break;
  }
  case "concurrent": break;
  default: { const never: never = read; }
}
const tags = new ObservedSet(3n, opts);
const reply: Uint8Array = tags.changesSince(tags.claim());
const changed: boolean = tags.receive(reply);
const setDelta: SetDelta = tags.receiveDelta(reply);
const map = new ObservedMap(4n, opts), key = new Uint8Array([1]);
const edits: MapEdit[] = [{ kind: "put", key, value: key }, { kind: "remove", key }];
const applied: Applied = map.applyBatch(edits);
const mapDelta: MapDelta = map.receiveDelta(applied.change);
const held: Read = map.get(key);
const all: readonly Version[] = ObservedMap.restore(map.snapshot(), { exclusiveStation: 1 }).versions(key);
const present: boolean = map.has(map.keys()[map.size] ?? key);
const manifest: Manifest = { document: 7n, quotas: new Map([[0, 3]]), operationLimit: 8 };
const writer = DurableText.open("/data/example", manifest, { ...opts, maxCheckpointBytes: 8192 });
const next: number = writer.nextOperation() ?? 0;
const receipt: Receipt = writer.insert(next, writer.viewVersion(), writer.length, "hi");
writer.close();
{
  using scoped: Disposable = DurableText.create("/data/example", manifest, { ...opts, maxCheckpointBytes: 8192 });
}
for (const [key, { kind }] of map) if (kind === "one" && tags.has(key)) tags.remove(key);
const names: string[] = Array.from(tags, key => new TextDecoder().decode(key));
const { family, scope: { object } }: Header = peek(reply);
if (family === "text" && object === text.document) text.receive(reply);
try {
  text.receive(reply);
} catch (error) {
  if (!(error instanceof RhapsodeError)) throw error;
  const code: ErrorCode = error.code;
  if (error.code === "WriterBehind") writer.reload();
  const station: number | undefined = error.station;
}

const wasmReady: Promise<void> = init();
void wasmReady;
const wasmSync: (source: BufferSource | WebAssembly.Module) => void = initSync;
void wasmSync;
const wasmDocCheck = (doc: WasmText, frame: Uint8Array): readonly WasmTextDelta[] => doc.receiveDelta(frame);
void wasmDocCheck;

// @ts-expect-error A number can silently lose identity bits.
new Text(42, opts);
// @ts-expect-error A snapshot conveys no exclusive writer assignment.
Text.restore(text.snapshot());
// @ts-expect-error Value identity must be encoded explicitly.
versions.assign("draft");
// @ts-expect-error A set edit cannot clear a register.
tags.applyBatch([{ kind: "clear" }]);
// @ts-expect-error A put needs a value.
map.applyBatch([{ kind: "put", key }]);
// @ts-expect-error Only one version has a value.
read.value;
// @ts-expect-error Only the package makes its errors.
new RhapsodeError("refused");
// @ts-expect-error Another error is none, whatever its code, and `instanceof` says so too.
const posing: RhapsodeError = Object.assign(new Error("closed"), { code: "Closed" as const });
// @ts-expect-error No refusal has this code.
((code: ErrorCode) => code === "Capacity");
// @ts-expect-error A put returns the change that peers need, so there is no assignment by index.
map["key"] = key;
