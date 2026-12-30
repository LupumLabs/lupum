"""What a value descends from, by the names of its sources.

All other modules take the `Trail` and the `Clearance` of this one, and so does whatever leaves a process. Those of
`wolves` itself count sources by number, for decisions of a host inside of one process.
"""

from ._native import (
    Lineage,
    LineageClearance as Clearance,
    LineageFlowViolation as FlowViolation,
    LineageTrail as Trail,
    Parcel,
    SourceRegistry,
)

__all__ = [
    "Clearance",
    "FlowViolation",
    "Lineage",
    "Parcel",
    "SourceRegistry",
    "Trail",
]
