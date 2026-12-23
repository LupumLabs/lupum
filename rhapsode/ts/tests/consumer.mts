import { Text, MultiValueRegister, ObservedSet, DurableText, type Receipt, type Version } from "rhapsode";

const opts = { exclusiveStation: 0 };
const text = new Text(42n, opts);
const edit: Uint8Array = text.insert(text.length, "🐺");
const missing: Uint8Array = text.changesSince(text.claim());
Text.restore(text.snapshot(), { exclusiveStation: 1 }).receive(text.snapshot());
const versions = new MultiValueRegister({ object: 1n, domain: 2n, generation: 3n }, opts);
const read = versions.read();
if (read.kind === "one") {
  const version: Version = read;
  const counter: bigint = version.element.counter;
} else if (read.kind === "concurrent") {
  const count: number = read.versions;
}
const tags = new ObservedSet(3n, opts);
const reply = tags.changesSince(tags.claim(), { deltaDotVisits: 0 });
const changed: boolean = tags.receive(reply.change).changed;
const writer = DurableText.open({
  ...opts, document: 7n, directory: "/data/example", maxCheckpointBytes: 8192,
  operationLimit: 8, quotas: [[0, 3]],
});
const receipt: Receipt = writer.insert(1, writer.viewVersion(), 0, "hi");
writer.close();

// @ts-expect-error A number can silently lose identity bits.
new Text(42, opts);
// @ts-expect-error A snapshot conveys no exclusive writer assignment.
Text.restore(text.snapshot());
// @ts-expect-error Value identity must be encoded explicitly.
versions.assign("draft");
// @ts-expect-error A set edit cannot clear a register.
tags.applyBatch([{ kind: "clear" }]);
