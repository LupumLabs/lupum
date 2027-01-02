"""Type stubs for the polisd Python SDK."""

from ._native import (
    MAX_ANSWER_BYTES as MAX_ANSWER_BYTES,
    MAX_HANDLE_BYTES as MAX_HANDLE_BYTES,
    MAX_KEY_BYTES as MAX_KEY_BYTES,
    MAX_MESSAGE_BODY_BYTES as MAX_MESSAGE_BODY_BYTES,
    MAX_PRINCIPAL_BYTES as MAX_PRINCIPAL_BYTES,
    MAX_PRINCIPALS as MAX_PRINCIPALS,
    MAX_REQUEST_BYTES as MAX_REQUEST_BYTES,
    MAX_TOPIC_BYTES as MAX_TOPIC_BYTES,
    SCHEMA as SCHEMA,
    Audience as Audience,
    Capabilities as Capabilities,
    Client as Client,
    Cursor as Cursor,
    DeliveryError as DeliveryError,
    Envelope as Envelope,
    Extension as Extension,
    Idempotency as Idempotency,
    Nice as Nice,
    NotTakenError as NotTakenError,
    PolisdError as PolisdError,
    Principal as Principal,
    ProtocolError as ProtocolError,
    Query as Query,
    Receipt as Receipt,
    Refusal as Refusal,
    RefusalError as RefusalError,
    Reply as Reply,
    Retry as Retry,
    ThreadRef as ThreadRef,
    Topic as Topic,
    UnansweredError as UnansweredError,
    UnixDoor as UnixDoor,
    Write as Write,
)

__version__: str

__all__: list[str]
