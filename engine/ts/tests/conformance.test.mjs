// The gateway masks the texts that every language shares as `engine/conformance` has them.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { Gateway } from "../index.js";

const MASKS_EMAILS = {
  providers: [{ kind: "local", name: "local" }],
  routes: [{ route_id: "local", provider: "local", model: "local", max_context_tokens: 8192 }],
  wolfgang: { mask_sensitive: true, mask_emails: true },
};

test("every shared text is masked as agreed", async () => {
  const path = new URL("../../conformance/masking.json", import.meta.url);
  const shared = JSON.parse(readFileSync(path, "utf8"));
  const seen = [];
  const manifest = {
    pluginId: "lupum.conformance",
    version: "0.1.0",
    license: "mit_or_apache2",
    operations: ["echo"],
    maxPayloadBytes: 4096,
  };
  // By default a gateway leaves emails alone.
  const byDefault = Gateway.localDefaults();
  const masksEmails = Gateway.fromConfigJson(JSON.stringify(MASKS_EMAILS));
  for (const gw of [byDefault, masksEmails]) {
    gw.registerPlugin(manifest, (_operation, args) => {
      seen.push(JSON.parse(args).text);
      return args;
    });
  }
  for (const { mask_emails: emails, cases } of shared.groups) {
    const gw = emails ? masksEmails : byDefault;
    for (const { text: pieces } of cases) {
      const masked = pieces.filter((piece) => typeof piece !== "string");
      const join = (show) =>
        pieces.map((piece) => (typeof piece === "string" ? piece : show(piece))).join("");
      const text = join((piece) => Object.values(piece)[0]);
      const shown = join((piece) => shared.placeholders[Object.keys(piece)[0]]);
      const out = await gw.invokePlugin("lupum.conformance", "echo", JSON.stringify({ text }));
      assert.equal(seen.pop(), shown, text);
      assert.deepEqual(JSON.parse(out.payloadJson), { text: shown });
      assert.deepEqual([out.inputRedactions, out.outputRedactions], [masked.length, 0], text);
    }
  }
});
