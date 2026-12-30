import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import test from "node:test";

const WASM_PATH = new URL("../dist/rhapsode_wasm.wasm", import.meta.url);
// Pure rustc stripped output (without wasm-opt) covering all 4 families (Text, MultiValueRegister,
// ObservedSet, ObservedMap) + S1-S4a usability ops (measured 446.5 KiB raw / 162.6 KiB gzipped;
// exceeds the earlier pre-S1/pre-Register 420 KiB draft estimate due to full 4-family BTreeMap
// and sort codegen, and stays well below 170 KiB gzipped with zero embedded panic/fmt strings).
const MAX_RAW_BYTES = 460 * 1024;
const MAX_GZIP_BYTES = 168 * 1024;

function readUleb128(buf, pos) {
  let val = 0;
  let shift = 0;
  while (true) {
    const byte = buf[pos++];
    val |= (byte & 0x7f) << shift;
    if ((byte & 0x80) === 0) return [val, pos];
    shift += 7;
  }
}

test("stripped wasm binary meets size budget and contains zero embedded panic/fmt strings", () => {
  const bytes = readFileSync(WASM_PATH);
  const gz = gzipSync(bytes, { level: 9 });

  assert.equal(bytes[0], 0x00);
  assert.equal(bytes[1], 0x61);
  assert.equal(bytes[2], 0x73);
  assert.equal(bytes[3], 0x6d);

  assert.ok(
    bytes.byteLength <= MAX_RAW_BYTES,
    `stripped wasm is ${bytes.byteLength} B (> ${MAX_RAW_BYTES} B budget)`,
  );
  assert.ok(
    gz.byteLength <= MAX_GZIP_BYTES,
    `gzipped wasm is ${gz.byteLength} B (> ${MAX_GZIP_BYTES} B budget)`,
  );

  // Verify no panic or core::fmt strings exist anywhere in the binary.
  for (const forbidden of [
    "panicked at",
    "core::fmt",
    "already borrowed",
    "capacity overflow",
    "index out of bounds",
    "src/",
  ]) {
    assert.equal(
      bytes.indexOf(Buffer.from(forbidden, "utf8")),
      -1,
      `wasm binary unexpectedly contains embedded string "${forbidden}"`,
    );
  }

  // Inspect data section (section id 11): should contain only CRC table + small constants, no ASCII strings >= 12 chars.
  let pos = 8;
  let dataBytes = 0;
  while (pos < bytes.byteLength) {
    const sid = bytes[pos++];
    const [slen, nextPos] = readUleb128(bytes, pos);
    pos = nextPos;
    if (sid === 11) {
      dataBytes += slen;
      const slice = bytes.subarray(pos, pos + slen).toString("latin1");
      const longAscii = slice.match(/[\x20-\x7e]{12,}/g) ?? [];
      assert.deepEqual(longAscii, [], `unexpected embedded ASCII strings in data section: ${longAscii}`);
    }
    pos += slen;
  }
  assert.ok(dataBytes <= 12 * 1024, `data section unexpectedly large: ${dataBytes} B`);
});
