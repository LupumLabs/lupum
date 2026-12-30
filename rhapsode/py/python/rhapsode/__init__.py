"""Replicated text, multi-value registers, observed sets and maps."""

import sys

from ._native import (
    Applied,
    CollectionLimits,
    Concurrent,
    ElementId,
    Empty,
    Header,
    LineCol,
    MapDelta,
    MapKeyDelta,
    MultiValueRegister,
    ObservedMap,
    ObservedSet,
    One,
    Read,
    RhapsodeError,
    Scope,
    SetDelta,
    Text,
    TextDelete,
    TextDelta,
    TextInsert,
    Version,
    peek,
)

__all__ = [
    "Applied",
    "CollectionLimits",
    "Concurrent",
    "ElementId",
    "Empty",
    "Header",
    "LineCol",
    "MapDelta",
    "MapKeyDelta",
    "MultiValueRegister",
    "ObservedMap",
    "ObservedSet",
    "One",
    "Read",
    "RhapsodeError",
    "Scope",
    "SetDelta",
    "Text",
    "TextDelete",
    "TextDelta",
    "TextInsert",
    "Version",
    "peek",
]

if sys.platform != "win32":
    from ._native import DurableText, Manifest, Receipt, ViewVersion

    __all__ += ["DurableText", "Manifest", "Receipt", "ViewVersion"]
