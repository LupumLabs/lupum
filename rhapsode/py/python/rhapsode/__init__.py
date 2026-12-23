"""Replicated text, multi-value registers and observed sets."""

import sys

from ._native import (
    Applied,
    ElementId,
    Identity,
    Limits,
    MultiValueRegister,
    ObservedSet,
    ReceiveReceipt,
    RegisterRead,
    RhapsodeError,
    SyncResponse,
    Text,
    Version,
)

__all__ = [
    "Applied",
    "ElementId",
    "Identity",
    "Limits",
    "MultiValueRegister",
    "ObservedSet",
    "ReceiveReceipt",
    "RegisterRead",
    "RhapsodeError",
    "SyncResponse",
    "Text",
    "Version",
]

if sys.platform != "win32":
    from ._native import DurableText, Receipt, ViewVersion

    __all__ += ["DurableText", "Receipt", "ViewVersion"]
