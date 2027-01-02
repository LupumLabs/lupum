import assert from "node:assert/strict";
import fs from "node:fs";
import net from "node:net";
import path from "node:path";
import test from "node:test";

import {
  Audience,
  Capabilities,
  Client,
  Cursor,
  DeliveryError,
  Envelope,
  Extension,
  Idempotency,
  MAX_ANSWER_BYTES,
  MAX_KEY_BYTES,
  MAX_PRINCIPAL_BYTES,
  MAX_REQUEST_BYTES,
  MAX_TOPIC_BYTES,
  Nice,
  NotTakenError,
  Principal,
  ProtocolError,
  Query,
  Refusal,
  RefusalError,
  Reply,
  Retry,
  SCHEMA,
  ThreadRef,
  Topic,
  UnansweredError,
  UnixDoor,
  Write,
} from "../index.js";

function sortKeys(val) {
  if (Array.isArray(val)) {
    return val.map(sortKeys);
  }
  if (val && typeof val === "object") {
    const out = {};
    for (const k of Object.keys(val).sort()) {
      out[k] = sortKeys(val[k]);
    }
    return out;
  }
  return val;
}

function canonical(obj) {
  return Buffer.from(JSON.stringify(sortKeys(obj)), "utf8");
}

function makePrivateDir() {
  const dir = fs.mkdtempSync("/tmp/pdts-");
  fs.chmodSync(dir, 0o700);
  return dir;
}

function startMockDaemon(stateDir, responses, delayMs = 0) {
  const sockPath = path.join(stateDir, "serve.sock");
  const received = [];
  let idx = 0;
  const server = net.createServer({ allowHalfOpen: true }, (conn) => {
    conn.on("error", () => {});
    const chunks = [];
    conn.on("data", (chunk) => chunks.push(chunk));
    conn.on("end", () => {
      received.push(Buffer.concat(chunks));
      const reply = responses[idx++];
      const respond = () => {
        if (reply !== null && reply !== undefined) {
          conn.end(reply);
        } else {
          conn.end();
        }
      };
      if (delayMs > 0) {
        setTimeout(respond, delayMs);
      } else {
        respond();
      }
    });
  });
  return new Promise((resolve, reject) => {
    server.once("error", reject);
    server.listen(sockPath, () => resolve({ server, received, sockPath }));
  });
}

test("constants and validated wire names, nice, handles, and audience", () => {
  assert.equal(SCHEMA, "polis.local.v2");
  assert.equal(MAX_REQUEST_BYTES, 1 << 20);
  assert.equal(MAX_ANSWER_BYTES, 4 << 20);
  assert.equal(MAX_PRINCIPAL_BYTES, 64);
  assert.equal(MAX_TOPIC_BYTES, 59);
  assert.equal(MAX_KEY_BYTES, 128);

  const p = new Principal("coder-1.local:ok_0");
  assert.equal(p.value, "coder-1.local:ok_0");
  assert.equal(String(p), "coder-1.local:ok_0");

  assert.throws(() => new Principal("Upper"), (err) => err instanceof ProtocolError && err.code === "principal");
  assert.throws(() => new Topic("x".repeat(60)), ProtocolError);
  assert.throws(() => new Idempotency("x".repeat(129)), (err) => err instanceof ProtocolError && err.code === "identity");

  assert.equal(Nice.MIN, -20);
  assert.equal(Nice.MAX, 19);
  assert.equal(new Nice(-5).value, -5);
  assert.equal(Nice.parse("-5").value, -5);
  assert.throws(() => new Nice(20), ProtocolError);
  assert.throws(() => new Nice(-21), ProtocolError);

  assert.equal(new ThreadRef("local:42").value, "local:42");
  assert.equal(new Cursor("c:10").value, "c:10");

  const all = Audience.all();
  assert.equal(all.isAll, true);
  assert.equal(all.recipients, null);
  assert.equal(all.includes("anyone"), true);

  const scoped = Audience.scoped(["zoe", new Principal("ada")]);
  assert.deepEqual(
    scoped.recipients.map((r) => r.value),
    ["ada", "zoe"],
  );
  assert.equal(scoped.includes("ada"), true);
  assert.equal(scoped.includes("bob"), false);
  assert.deepEqual(
    Audience.fromCsv("zoe,ada").recipients.map((r) => r.value),
    ["ada", "zoe"],
  );
  assert.throws(() => Audience.scoped([]), ProtocolError);
  assert.throws(() => Audience.scoped(["ada", "ada"]), ProtocolError);
});

test("canonical write envelope, query, extension, and correlated reply codecs", () => {
  const note = Write.note({
    to: "rival",
    topic: "build",
    body: "Ready?",
    nice: -3,
  });
  const retry = Retry.key("build-42");
  const env = note.prepare("maker", retry);
  const expected =
    '{"as":"maker","effect":"write","key":"build-42","payload":{"body":"Ready?","nice":-3,"to":["rival"],"topic":"build"},"requires":["core.priority"],"schema":"polis.local.v2","verb":"post"}';
  assert.equal(env.toJson(), expected);
  assert.equal(env.caller.value, "maker");
  assert.equal(env.verb, "post");
  assert.equal(env.effect, "write");
  assert.deepEqual([...env.requires], ["core.priority"]);

  const decoded = Envelope.decode(env.encode());
  assert.equal(decoded.toJson(), expected);
  const decodedWrite = Write.decode(decoded);
  assert.equal(decodedWrite.kind, "post");
  assert.equal(decodedWrite.toObject().topic, "build");

  const doneBytes = canonical({
    schema: "polis.local.v2",
    priority: -3,
    ok: {
      done: {
        thread: "local:9",
        entry: 1,
        state: "note",
        kairos: 7,
        faults: ["secondary warn"],
      },
    },
  });
  const reply = Reply.decode(env, doneBytes);
  assert.equal(reply.kind, "done");
  assert.equal(reply.receipt.thread, "local:9");
  assert.equal(reply.receipt.entry, 1);
  assert.equal(reply.receipt.sealed, true);
  assert.deepEqual([...reply.receipt.faults], ["secondary warn"]);

  const badPriority = canonical({
    schema: "polis.local.v2",
    priority: 0,
    ok: {
      done: {
        thread: "local:9",
        entry: 1,
        state: "note",
        kairos: 0,
      },
    },
  });
  assert.throws(
    () => Reply.decode(env, badPriority),
    (err) => err instanceof ProtocolError && err.code === "answer",
  );

  const q = Query.inbox({
    only: [new Principal("ada"), new ThreadRef("local:1")],
    min: "ask",
    notices: true,
    receipt: true,
  });
  const qEnv = q.prepare("coder");
  assert.deepEqual([...qEnv.requires], ["core.announce.read", "core.priority.read"]);
  assert.equal(Query.decode(qEnv).kind, "inbox");

  const caps = new Capabilities(["core.announce.read", "core.priority.read"]);
  assert.equal(caps.supports(qEnv), true);

  const ext = Extension.forVerb("status", "polis.docket.status", "read").withRequirement(
    "core.announce.read",
  );
  const extEnv = Envelope.forExtension("coder", ext, { notices: true });
  assert.equal(Envelope.decode(extEnv.encode(), [ext]).verb, "status");
  assert.throws(
    () => Envelope.decode(extEnv.encode()),
    (err) => err instanceof ProtocolError && err.code === "operation",
  );

  const refusal = new Refusal("busy", "try again soon");
  const refReply = Reply.decode(qEnv, refusal.encode());
  assert.equal(refReply.kind, "refused");
  assert.equal(refReply.refusal.code, "busy");
  assert.equal(refReply.refusal.text, "try again soon");
});

test("all write/query variants and duplicate request replay correlation", () => {
  const reqId = Retry.request("22".repeat(16));
  const keyId = Retry.key("k-1");

  const ackEnv = Write.ack({ thread: "local:1", reply: 3, body: "acknowledged" }).prepare("coder", keyId);
  assert.equal(Write.decode(ackEnv).kind, "ack");

  const hbEnv = Write.heartbeat({ body: "alive", thread: "local:1" }).prepare("coder", reqId);
  assert.equal(Write.decode(hbEnv).kind, "heartbeat");

  const readEnv = Write.read(77).prepare("coder", reqId);
  assert.equal(Write.decode(readEnv).kind, "read");
  assert.equal(
    Reply.decode(readEnv, canonical({ schema: "polis.local.v2", ok: { read: {} } })).kind,
    "read",
  );
  assert.throws(
    () => Write.read(77).prepare("coder", keyId),
    (err) => err instanceof ProtocolError && err.code === "identity",
  );

  const annEnv = Write.announce({
    topic: "status",
    audience: Audience.all(),
    body: "deploy live",
    nice: -1,
    forSeconds: 60,
  }).prepare("coder", keyId);
  assert.equal(Write.decode(annEnv).kind, "announce");

  const clrEnv = Write.clear({ topic: "status", thread: "local:1", source: 3 }).prepare("coder", keyId);
  assert.equal(Write.decode(clrEnv).kind, "clear");
  assert.equal(
    Reply.decode(
      clrEnv,
      canonical({
        schema: "polis.local.v2",
        priority: "ack",
        ok: { done: { thread: "local:1", entry: 4, state: "closed", kairos: 2 } },
      }),
    ).kind,
    "done",
  );

  const rcEnv = Query.resolveClear({ key: "k-1", topic: "status" }).prepare("coder");
  const rcReply = Reply.decode(
    rcEnv,
    canonical({
      schema: "polis.local.v2",
      ok: { clear_target: { thread: "local:1", topic: "status", source: 3 } },
    }),
  );
  assert.equal(rcReply.kind, "clear_target");
  assert.deepEqual(rcReply.clearTarget, { thread: "local:1", entry: 3 });

  assert.equal(Query.decode(Query.board({ topic: "status", expired: true, seals: true, before: "c:1" }).prepare("coder")).kind, "board");
  assert.equal(Query.decode(Query.inspect({ thread: "local:1", tail: 5, seals: true }).prepare("coder")).kind, "inspect");
  assert.deepEqual(
    [...Query.inbox({ delivery: "pending", receipt: true }).prepare("coder").requires],
    ["core.announce.wait", "core.priority.read"],
  );
  const watchEnv = Query.watch({ focus: true, urgent: true }).prepare("coder");
  assert.equal(watchEnv.effect, "stream");
  assert.equal(Query.decode(watchEnv).kind, "watch");
  assert.equal(Query.decode(Query.resume({ maxBytes: 1024, thread: "local:1" }).prepare("coder")).kind, "resume");

  const postEnv = Write.post({ thread: "local:1", body: "hello", reply: 3 }).prepare("coder", reqId);
  const replayed = Reply.decode(
    postEnv,
    canonical({
      schema: "polis.local.v2",
      priority: 0,
      replayed: "22".repeat(16),
      ok: {
        done: {
          thread: "local:1",
          entry: 4,
          state: "closed",
          kairos: 0,
          duplicate: true,
        },
      },
    }),
  );
  assert.equal(replayed.receipt.duplicate, true);
});

const isUnix = process.platform === "linux" || process.platform === "darwin";

test("UnixDoor and Client loopback end-to-end", { skip: !isUnix }, async () => {
  const stateDir = makePrivateDir();
  try {
    const stat = fs.statSync(stateDir);
    const expectedPrefix = `${stat.dev}:${stat.ino} `;

    const capsReply = Buffer.concat([
      canonical({
        schema: "polis.local.v2",
        ok: { capabilities: ["core.announce", "core.priority", "core.priority.read"] },
      }),
      Buffer.from("\n"),
    ]);
    const inboxReply = Buffer.concat([
      canonical({
        schema: "polis.local.v2",
        ok: {
          inbox: {
            cursor: "c:10",
            items: [{ thread: "local:1", entry: 2 }],
            list: 1,
            wake: false,
          },
        },
      }),
      Buffer.from("\n"),
    ]);
    const postReply = Buffer.concat([
      canonical({
        schema: "polis.local.v2",
        priority: -5,
        ok: {
          done: {
            entry: 3,
            kairos: 6,
            state: "note",
            thread: "local:1",
          },
        },
      }),
      Buffer.from("\n"),
    ]);
    const refusalReply = Buffer.concat([
      new Refusal("busy", "daemon busy").encode(),
      Buffer.from("\n"),
    ]);

    const { server, received } = await startMockDaemon(stateDir, [
      capsReply,
      inboxReply,
      postReply,
      refusalReply,
    ]);

    try {
      const door = UnixDoor.open(stateDir);
      const client = await Client.connect(door, "coder", 5000);
      try {
        assert.equal(client.caller.value, "coder");
        assert.equal(client.capabilities.has("core.priority"), true);

        const page = await client.query(Query.inbox(), 5000);
        assert.equal(page.kind, "data");
        assert.deepEqual(page.data, {
          cursor: "c:10",
          items: [{ thread: "local:1", entry: 2 }],
          list: 1,
          wake: false,
        });

        const post = Write.post({ thread: "local:1", body: "Loopback verified", nice: -5 });
        const retry = Retry.request(Buffer.alloc(16, 0xab));
        const done = await client.write(post, retry, 5000);
        assert.equal(done.kind, "done");
        assert.equal(done.receipt.thread, "local:1");
        assert.equal(done.receipt.entry, 3);

        await assert.rejects(
          () => client.write(post, retry, 5000),
          (err) => err instanceof RefusalError && err.code === "busy" && err.text === "daemon busy",
        );
      } finally {
        client.close();
      }
    } finally {
      server.close();
    }

    assert.equal(received.length, 4);
    const verbs = ["capabilities", "inbox", "post", "post"];
    for (let i = 0; i < verbs.length; i++) {
      const text = received[i].toString("utf8");
      assert.ok(text.startsWith(expectedPrefix));
      assert.ok(text.endsWith("\n"));
      const parsed = JSON.parse(text.slice(expectedPrefix.length, -1));
      assert.equal(parsed.schema, "polis.local.v2");
      assert.equal(parsed.as, "coder");
      assert.equal(parsed.verb, verbs[i]);
    }
  } finally {
    fs.rmSync(stateDir, { recursive: true, force: true });
  }
});

test("NotTakenError vs UnansweredError delivery classification", { skip: !isUnix }, async () => {
  const stateDir = makePrivateDir();
  try {
    const door = UnixDoor.open(stateDir);
    await assert.rejects(
      () => door.listens(1000),
      (err) =>
        err instanceof NotTakenError &&
        err instanceof DeliveryError &&
        err.notTaken === true &&
        err.unanswered === false &&
        err.fault === "offline",
    );

    fs.chmodSync(stateDir, 0o755);
    assert.throws(
      () => UnixDoor.open(stateDir),
      (err) => err instanceof NotTakenError && err.fault === "identity",
    );
    fs.chmodSync(stateDir, 0o700);

    // Complete request delivered, peer drops without reply -> UnansweredError.
    const srv1 = await startMockDaemon(stateDir, [null]);
    try {
      await assert.rejects(
        () => door.exchange('{"probe":true}', 2000),
        (err) =>
          err instanceof UnansweredError &&
          err instanceof DeliveryError &&
          err.unanswered === true &&
          err.notTaken === false &&
          err.fault === "protocol" &&
          err.protocolCode === "encoding",
      );
    } finally {
      srv1.server.close();
      fs.rmSync(srv1.sockPath, { force: true });
    }

    // Complete request delivered, reply stalls past timeout -> UnansweredError(timeout).
    const srv2 = await startMockDaemon(stateDir, [Buffer.from("ok\n")], 350);
    try {
      await assert.rejects(
        () => door.exchange('{"probe":true}', 50),
        (err) => err instanceof UnansweredError && err.fault === "timeout",
      );
    } finally {
      srv2.server.close();
      fs.rmSync(srv2.sockPath, { force: true });
    }

    // Zero timeout before handoff -> NotTakenError(timeout).
    const srv3 = await startMockDaemon(stateDir, [Buffer.from("ok\n")]);
    try {
      await assert.rejects(
        () => door.exchange('{"probe":true}', 0),
        (err) => err instanceof NotTakenError && err.fault === "timeout",
      );
    } finally {
      srv3.server.close();
      fs.rmSync(srv3.sockPath, { force: true });
    }

    door.close();
  } finally {
    fs.rmSync(stateDir, { recursive: true, force: true });
  }
});
