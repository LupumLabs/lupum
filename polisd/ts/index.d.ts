export declare const SCHEMA: "polis.local.v2";
export declare const MAX_REQUEST_BYTES: number;
export declare const MAX_ANSWER_BYTES: number;
export declare const MAX_PRINCIPAL_BYTES: number;
export declare const MAX_TOPIC_BYTES: number;
export declare const MAX_KEY_BYTES: number;
export declare const MAX_HANDLE_BYTES: number;
export declare const MAX_PRINCIPALS: number;
export declare const MAX_MESSAGE_BODY_BYTES: number;

export type EffectName = "read" | "write" | "stream";
export type SignalName = "ack" | "fyi" | "ask" | "urgent";
export type DeliveryMode = "mail" | "active" | "pending";
export type ReplyKind = "capabilities" | "done" | "read" | "clear_target" | "data" | "refused";
export type BinaryInput = Buffer | Uint8Array | string;

export interface Coordinate {
  readonly thread: string;
  readonly entry: number;
}

export type SelectorInput =
  | Principal
  | ThreadRef
  | string
  | { readonly agent: Principal | string }
  | { readonly thread: ThreadRef | string };

export declare class PolisdError extends Error {
  constructor(message: string);
}

export declare class ProtocolError extends PolisdError {
  readonly code: string;
  constructor(message: string, code: string);
}

export declare class DeliveryError extends PolisdError {
  readonly fault: string;
  readonly protocolCode: string | null;
  readonly ioKind: string | null;
  readonly notTaken: boolean;
  readonly unanswered: boolean;
  constructor(
    message: string,
    fault: string,
    protocolCode: string | null,
    ioKind: string | null,
    notTaken: boolean,
  );
}

export declare class NotTakenError extends DeliveryError {
  constructor(
    message: string,
    fault: string,
    protocolCode: string | null,
    ioKind: string | null,
  );
}

export declare class UnansweredError extends DeliveryError {
  constructor(
    message: string,
    fault: string,
    protocolCode: string | null,
    ioKind: string | null,
  );
}

export declare class RefusalError extends PolisdError {
  readonly refusal: Refusal;
  readonly code: string;
  readonly text: string;
  readonly first: Coordinate | null;
  readonly state: unknown;
  constructor(message: string, refusal: Refusal);
}

export declare class Principal {
  readonly value: string;
  constructor(name: string);
  toString(): string;
}

export declare class Topic {
  readonly value: string;
  constructor(topic: string);
  toString(): string;
}

export declare class Idempotency {
  readonly value: string;
  constructor(key: string);
  toString(): string;
}

export declare class ThreadRef {
  readonly value: string;
  constructor(value: string);
  toString(): string;
}

export declare class Cursor {
  readonly value: string;
  constructor(value: string);
  toString(): string;
}

export declare class Nice {
  static readonly MIN: number;
  static readonly MAX: number;
  readonly value: number;
  constructor(value: number);
  static parse(text: string): Nice;
  toString(): string;
}

export declare class Audience {
  readonly isAll: boolean;
  readonly recipients: readonly Principal[] | null;
  static all(): Audience;
  static scoped(names: readonly (Principal | string)[]): Audience;
  static fromCsv(text: string): Audience;
  includes(who: Principal | string): boolean;
}

export declare class Retry {
  readonly kind: "key" | "request";
  readonly keyValue: string | null;
  readonly requestHex: string | null;
  static key(key: Idempotency | string): Retry;
  static request(token: Buffer | Uint8Array | string): Retry;
}

export declare class Capabilities {
  readonly names: readonly string[];
  constructor(names?: readonly string[]);
  static discover(answer: BinaryInput): Capabilities;
  has(name: string): boolean;
  supports(envelope: Envelope): boolean;
}

export declare class Extension {
  readonly verb: string;
  readonly name: string;
  readonly requires: readonly string[];
  readonly effect: EffectName;
  constructor(name: string, effect: EffectName);
  static forVerb(verb: string, name: string, effect: EffectName): Extension;
  withRequirement(extra: string): Extension;
}

export declare class Envelope {
  readonly caller: Principal;
  readonly verb: string;
  readonly effect: EffectName;
  readonly identity: Retry | null;
  readonly requires: readonly string[];
  readonly payload: Record<string, unknown>;
  static decode(data: BinaryInput, slots?: readonly Extension[]): Envelope;
  static forExtension(
    caller: Principal | string,
    extension: Extension,
    payload: Record<string, unknown>,
    identity?: Retry | null,
  ): Envelope;
  encode(): Buffer;
  toJson(): string;
}

export interface NoteWriteOptions {
  readonly to: Principal | string;
  readonly topic: Topic | string;
  readonly body: string;
  readonly nice?: Nice | number;
  readonly decision?: boolean;
  readonly reuse?: boolean;
}

export interface PostWriteOptions {
  readonly thread: ThreadRef | string;
  readonly body: string;
  readonly nice?: Nice | number;
  readonly decision?: boolean;
  readonly reply?: number;
  readonly to?: readonly (Principal | string)[];
}

export interface AckWriteOptions {
  readonly thread: ThreadRef | string;
  readonly reply: number;
  readonly body: string;
  readonly to?: readonly (Principal | string)[];
}

export interface HeartbeatWriteOptions {
  readonly body: string;
  readonly thread?: ThreadRef | string;
  readonly reply?: number;
  readonly to?: readonly (Principal | string)[];
  readonly noteTo?: Principal | string;
  readonly topic?: Topic | string;
  readonly reuse?: boolean;
}

export interface AnnounceWriteOptions {
  readonly topic: Topic | string;
  readonly audience: Audience | "all" | readonly (Principal | string)[];
  readonly body: string;
  readonly nice?: Nice | number;
  readonly forSeconds?: number;
}

export interface ClearWriteOptions {
  readonly topic: Topic | string;
  readonly thread: ThreadRef | string;
  readonly source: number;
}

export declare class Write {
  readonly kind: string;
  static note(opts: NoteWriteOptions): Write;
  static post(opts: PostWriteOptions): Write;
  static ack(opts: AckWriteOptions): Write;
  static heartbeat(opts: HeartbeatWriteOptions): Write;
  static read(inbox: number): Write;
  static announce(opts: AnnounceWriteOptions): Write;
  static clear(opts: ClearWriteOptions): Write;
  static decode(envelope: Envelope): Write;
  prepare(caller: Principal | string, identity: Retry): Envelope;
  toObject(): Record<string, unknown>;
}

export interface ResolveClearQueryOptions {
  readonly key: Idempotency | string;
  readonly topic: Topic | string;
}

export interface BoardQueryOptions {
  readonly topic?: Topic | string;
  readonly expired?: boolean;
  readonly seals?: boolean;
  readonly before?: Cursor | string;
}

export interface InspectQueryOptions {
  readonly thread: ThreadRef | string;
  readonly start?: Cursor | string;
  readonly from?: Cursor | string;
  readonly tail?: number;
  readonly seals?: boolean;
}

export interface InboxQueryOptions {
  readonly start?: Cursor | string;
  readonly since?: Cursor | string;
  readonly skip?: number;
  readonly focus?: boolean;
  readonly only?: readonly SelectorInput[];
  readonly mute?: readonly SelectorInput[];
  readonly min?: SignalName;
  readonly urgent?: boolean;
  readonly all?: boolean;
  readonly notices?: boolean;
  readonly seals?: boolean;
  readonly receipt?: boolean;
  readonly delivery?: DeliveryMode;
}

export interface WatchQueryOptions {
  readonly start?: Cursor | string;
  readonly since?: Cursor | string;
  readonly focus?: boolean;
  readonly only?: readonly SelectorInput[];
  readonly mute?: readonly SelectorInput[];
  readonly min?: SignalName;
  readonly urgent?: boolean;
}

export interface ResumeQueryOptions {
  readonly maxBytes: number;
  readonly thread?: ThreadRef | string;
  readonly since?: Cursor | string;
  readonly at?: Cursor | string;
}

export declare class Query {
  readonly kind: string;
  static capabilities(): Query;
  static resolveClear(opts: ResolveClearQueryOptions): Query;
  static board(opts?: BoardQueryOptions): Query;
  static inspect(opts: InspectQueryOptions): Query;
  static inbox(opts?: InboxQueryOptions): Query;
  static watch(opts?: WatchQueryOptions): Query;
  static resume(opts: ResumeQueryOptions): Query;
  static decode(envelope: Envelope): Query;
  prepare(caller: Principal | string): Envelope;
  toObject(): Record<string, unknown>;
}

export declare class Receipt {
  readonly thread: string;
  readonly entry: number;
  readonly duplicate: boolean;
  readonly reused: boolean;
  readonly sealed: boolean;
  readonly state: unknown;
  readonly faults: readonly string[];
  toObject(): Record<string, unknown>;
}

export declare class Refusal {
  readonly code: string;
  readonly text: string;
  readonly first: Coordinate | null;
  readonly state: unknown;
  constructor(code: string, text: string);
  encode(): Buffer;
  toObject(): Record<string, unknown>;
}

export declare class Reply {
  readonly kind: ReplyKind;
  readonly capabilities: Capabilities | null;
  readonly receipt: Receipt | null;
  readonly clearTarget: Coordinate | null;
  readonly data: unknown;
  readonly refusal: Refusal | null;
  static decode(request: Envelope, data: BinaryInput): Reply;
  toObject(): Record<string, unknown>;
}

export declare class UnixDoor {
  static open(stateDir: string): UnixDoor;
  listens(timeoutMs?: number): Promise<void>;
  exchange(frame: BinaryInput, timeoutMs?: number): Promise<Buffer>;
  close(): void;
}

export declare class Client {
  readonly caller: Principal;
  readonly capabilities: Capabilities;
  static connect(
    doorOrPath: UnixDoor | string,
    caller: Principal | string,
    timeoutMs?: number,
  ): Promise<Client>;
  submit(envelope: Envelope, timeoutMs?: number): Promise<Reply>;
  query(query: Query, timeoutMs?: number): Promise<Reply>;
  write(write: Write, identity: Retry, timeoutMs?: number): Promise<Reply>;
  close(): void;
}
