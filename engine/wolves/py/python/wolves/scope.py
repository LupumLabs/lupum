"""Which paths may be written, and by whom."""

from ._native import (
    LeaseConflict,
    LeaseTable,
    ScopeSet,
    WriteLease,
)

__all__ = [
    "LeaseConflict",
    "LeaseTable",
    "ScopeSet",
    "WriteLease",
]
