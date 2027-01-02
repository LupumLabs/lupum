import {
  Audience,
  Capabilities,
  Client,
  Cursor,
  DeliveryError,
  Envelope,
  Extension,
  Idempotency,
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

const schema: "polis.local.v2" = SCHEMA;
const caller = new Principal("coder");
const topic = new Topic("build");
const key = new Idempotency("k-1");
const thread = new ThreadRef("local:1");
const cur = new Cursor("c:1");
const nice = new Nice(-3);
const aud = Audience.scoped([caller, "reviewer"]);
const retry = Retry.key(key);

const note = Write.note({ to: "reviewer", topic, body: "ready", nice });
const env: Envelope = note.prepare(caller, retry);
const decodedWrite: Write = Write.decode(env);

const query = Query.inbox({
  since: cur,
  only: [caller, thread, { agent: "reviewer" }],
  min: "ask",
  notices: true,
  receipt: true,
});
const qEnv: Envelope = query.prepare(caller);
const decodedQuery: Query = Query.decode(qEnv);

const caps = new Capabilities(["core.priority"]);
const ok: boolean = caps.supports(env);

const ext = Extension.forVerb("status", "polis.docket.status", "read").withRequirement(
  "core.announce.read",
);
const extEnv = Envelope.forExtension(caller, ext, { notices: true });
const ref = new Refusal("busy", "try again");
const rep: Reply = Reply.decode(qEnv, ref.encode());

async function checkClient(stateDir: string): Promise<void> {
  const door = UnixDoor.open(stateDir);
  await door.listens(1000);
  const client = await Client.connect(door, caller, 5000);
  try {
    const res = await client.query(query, 5000);
    const done = await client.write(note, retry, 5000);
    const submitted = await client.submit(extEnv, 5000);
    void [schema, aud, decodedWrite, decodedQuery, ok, rep, res, done, submitted];
  } catch (err) {
    if (err instanceof NotTakenError) {
      const _f: string = err.fault;
      void _f;
    } else if (err instanceof UnansweredError) {
      const _u: boolean = err.unanswered;
      void _u;
    } else if (err instanceof DeliveryError) {
      const _n: boolean = err.notTaken;
      void _n;
    } else if (err instanceof RefusalError) {
      const _c: string = err.code;
      void _c;
    } else if (err instanceof ProtocolError) {
      const _p: string = err.code;
      void _p;
    }
  } finally {
    client.close();
  }
}

void checkClient;
