import { ObservedMap, ObservedSet, Text } from "../dist/index.js";

function checkDom(doc: Text, set: ObservedSet, map: ObservedMap): Blob {
  const snap: BufferSource = doc.snapshot();
  const claim: BufferSource = doc.claim();
  const anchor: BufferSource = doc.anchorAt(0);
  const parts: BlobPart[] = [snap, claim, anchor, ...set.keys(), ...map.keys()];
  return new Blob(parts);
}

void checkDom;
