import {
  MultiValueRegister,
  ObservedMap,
  ObservedSet,
  RhapsodeError,
  Text,
  init,
  initSync,
  peek,
  type AnchorBias,
  type Applied,
  type CompactOptions,
  type ErrorCode,
  type Header,
  type LineCol,
  type MapDelta,
  type MapEdit,
  type Read,
  type SetDelta,
  type TextDelta,
  type Version,
  type WasmModule,
  type WasmUrlLike,
} from "../dist/index.js";

async function check(bytes: Uint8Array, mod: WasmModule, url: WasmUrlLike): Promise<void> {
  await init();
  await init(bytes);
  await init(mod);
  await init(url);
  initSync(bytes);
  initSync(mod);
  // Promises and URLs must not match WasmModule or SyncInitInput.
  // @ts-expect-error Promise<Uint8Array> must not match AsyncInitInput
  await init(Promise.resolve(bytes));
  // @ts-expect-error Promise<Uint8Array> must not match SyncInitInput
  initSync(Promise.resolve(bytes));
  // @ts-expect-error WasmUrlLike must not match SyncInitInput
  initSync(url);
  const doc = new Text(42n, { exclusiveStation: 1 });
  const frame: Uint8Array<ArrayBuffer> = doc.insert(0, "🚀\n");
  const snap: Uint8Array<ArrayBuffer> = doc.snapshot();
  const slice: string = doc.slice(0, 1);
  const bias: AnchorBias = "right";
  const anchor: Uint8Array<ArrayBuffer> = doc.anchorAt(0, bias);
  const pos: number | null = doc.resolveAnchor(anchor);
  const lc: LineCol = doc.offsetToLineCol(0);
  const off: number = doc.lineColToOffset(lc.line, lc.column) + doc.utf16Length + doc.utf8Length + doc.lineCount;
  const opts: CompactOptions = { seedStation: 0, maxRetained: 64 };
  const base: Uint8Array<ArrayBuffer> = doc.compactSnapshot(43n, opts);
  const deltas: readonly TextDelta[] = Text.restore(snap, { exclusiveStation: 2 }).receiveDelta(frame);

  const reg = new MultiValueRegister(1n, { exclusiveStation: 1 });
  const r: Read = reg.read();
  const vs: readonly Version[] = reg.versions();

  const set = new ObservedSet(2n, { exclusiveStation: 1 });
  const sd: SetDelta = set.receiveDelta(set.snapshot());

  const map = new ObservedMap(3n, { exclusiveStation: 1 });
  const key = new Uint8Array([1]);
  const edits: MapEdit[] = [{ kind: "put", key, value: key }];
  const app: Applied = map.applyBatch(edits);
  const md: MapDelta = map.receiveDelta(app.change);

  const hdr: Header = peek(frame);
  try {
    doc.receive(frame);
  } catch (e) {
    if (e instanceof RhapsodeError) {
      const code: ErrorCode = e.code;
      void code;
    }
  }
  doc.close();
  reg.close();
  set.close();
  map.close();
  void [slice, pos, off, base, deltas, r, vs, sd, md, hdr];

  // Internal Recovery overloads must be stripped from public declarations.
  // @ts-expect-error ordinary object must not match Text constructor
  void new Text({ snapshot: frame }, { exclusiveStation: 1 });
  // @ts-expect-error ordinary object must not match ObservedSet constructor
  void new ObservedSet({ snapshot: frame }, { exclusiveStation: 1 });
}

void check;
