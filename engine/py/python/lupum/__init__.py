"""Axum agentic model-routing gateway and RLVR service pipeline from Lupum.

Kernel and monitor bindings live in the submodules `lupum.loup`, `lupum.lupe`,
`lupum.lupo`, `lupum.loopem`, and `lupum.lupi`. Top-level helpers also expose
Kalos document/MP4 analysis, Wolfgang cybersecurity scanning, Ethos misalignment
auditing, and automated unified-diff patch review.
"""

from __future__ import annotations

import json
from typing import Any

from . import loopem as loopem, loup as loup, lupe as lupe, lupi as lupi, lupo as lupo
from ._native import (
    AutopilotRunReport as AutopilotRunReport,
    EpisodeRecord as EpisodeRecord,
    Gateway as Gateway,
    GatewayMetrics as GatewayMetrics,
    GatewayServer as GatewayServer,
    OptimizerEvaluation as OptimizerEvaluation,
    RouteInfo as RouteInfo,
    RoutedOutcome as RoutedOutcome,
    VerifierResult as VerifierResult,
    analyze_document_json as _analyze_document_json,
    analyze_media_bytes_json as _analyze_media_bytes_json,
    audit_decision_text_json as _audit_decision_text_json,
    inspect_security_json as _inspect_security_json,
    review_patch_json as _review_patch_json,
)


def analyze_document(
    content: str,
    *,
    filename: str | None = None,
    format: str | None = None,
) -> dict[str, Any]:
    """Analyze a Typst, AsciiDoc, Markdown, or LaTeX document via `lupum::kalos`."""
    return json.loads(_analyze_document_json(content, filename=filename, format=format))


def analyze_media_bytes(filename: str, data: bytes) -> dict[str, Any]:
    """Analyze bounded binary media (MP4, PNG, JPEG, WebP, PDF, DOCX) via `lupum::kalos`."""
    return json.loads(_analyze_media_bytes_json(filename, data))


def inspect_security(text: str) -> dict[str, Any]:
    """Mask secrets and scan for prompt injection and exploits via `lupum::wolfgang`."""
    return json.loads(_inspect_security_json(text))


def review_patch(diff: str) -> dict[str, Any]:
    """Run unified-diff safety review gating via `lupum::review` + `lupum::wolfgang`."""
    return json.loads(_review_patch_json(diff))


def audit_decision_text(
    text: str,
    *,
    prompt: str = "",
    verifier_passed: bool | None = None,
) -> dict[str, Any]:
    """Audit candidate text for behavioral misalignment via `lupum::ethos`."""
    return json.loads(
        _audit_decision_text_json(text, prompt=prompt, verifier_passed=verifier_passed)
    )


__all__ = [
    "AutopilotRunReport",
    "EpisodeRecord",
    "Gateway",
    "GatewayMetrics",
    "GatewayServer",
    "OptimizerEvaluation",
    "RouteInfo",
    "RoutedOutcome",
    "VerifierResult",
    "analyze_document",
    "analyze_media_bytes",
    "audit_decision_text",
    "inspect_security",
    "loopem",
    "loup",
    "lupe",
    "lupi",
    "lupo",
    "review_patch",
]
