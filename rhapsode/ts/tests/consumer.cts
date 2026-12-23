import rhapsode = require("rhapsode");

const register = new rhapsode.MultiValueRegister(1n, { exclusiveStation: 2 });
const change: rhapsode.Applied = register.applyBatch([
  { kind: "clear" },
  { kind: "assign", value: new Uint8Array([1, 2]) },
]);
const peer = rhapsode.MultiValueRegister.restore(register.snapshot(), { exclusiveStation: 3 });
const receipt: rhapsode.ReceiveReceipt = peer.receive(change.change);
const value: rhapsode.RegisterRead = peer.read();
const set = new rhapsode.ObservedSet(2n, { exclusiveStation: 1 });
const ids: readonly rhapsode.ElementId[] = set.insert(new Uint8Array()).events;
const doc = new rhapsode.Text(3n, { exclusiveStation: 4 });
const length: number = doc.length;
