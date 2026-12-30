import rhapsode = require("rhapsode");

const register = new rhapsode.MultiValueRegister(1n, { exclusiveStation: 2 });
const change: rhapsode.Applied = register.applyBatch([
  { kind: "clear" },
  { kind: "assign", value: new Uint8Array([1, 2]) },
]);
const peer = rhapsode.MultiValueRegister.restore(register.snapshot(), { exclusiveStation: 3 });
const changed: boolean = peer.receive(change.change);
const value: rhapsode.Read = peer.read();
const set = new rhapsode.ObservedSet(2n, { exclusiveStation: 1 });
const ids: readonly rhapsode.ElementId[] = set.insert(new Uint8Array()).events;
const map = new rhapsode.ObservedMap(4n, { exclusiveStation: 1, limits: { maxRuns: 8, maxKeys: 4, maxVersions: 2 } });
const limits: rhapsode.CollectionLimits = map.limits;
const doc = new rhapsode.Text(3n, { exclusiveStation: 4 });
const length: number = doc.length + doc.utf16Length + doc.utf8Length + doc.lineCount;
const lc: rhapsode.LineCol = doc.offsetToLineCol(0);
const deltas: readonly rhapsode.TextDelta[] = doc.receiveDelta(doc.snapshot());
const setDelta: rhapsode.SetDelta = set.receiveDelta(set.snapshot());
const mapDelta: rhapsode.MapDelta = map.receiveDelta(map.snapshot());
const compacted: Uint8Array = doc.compactSnapshot(4n, { seedStation: 0 });
