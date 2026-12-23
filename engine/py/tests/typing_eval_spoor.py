"""Static typing fixture verifying Gateway.eval accepts Iterable cases and SpoorFloor."""

from __future__ import annotations

from typing import TYPE_CHECKING, Any, Iterator

import lupum

if TYPE_CHECKING:
    from lupum._native import SpoorFloor


def check_eval_spoor_typing(gw: lupum.Gateway) -> dict[str, Any]:
    cases: list[dict[str, Any]] = [
        {"id": "c1", "prompt": "typed case 1"},
        {"id": "c2", "prompt": "typed case 2"},
    ]
    case_gen: Iterator[dict[str, Any]] = (item for item in cases)
    floor: SpoorFloor = {
        "confidentiality": "confidential",
        "integrity": "untrusted",
        "sources": [2, 8],
    }
    return gw.eval("typed-eval", case_gen, routes=["local-fast"], spoor_floor=floor)
