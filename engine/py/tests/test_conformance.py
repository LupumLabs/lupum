"""The gateway masks the texts that every language shares as `engine/conformance` has them."""

import json
from pathlib import Path

import lupum


MASKS_EMAILS = {
    "providers": [{"kind": "local", "name": "local"}],
    "routes": [
        {"route_id": "local", "provider": "local", "model": "local", "max_context_tokens": 8192}
    ],
    "wolfgang": {"mask_sensitive": True, "mask_emails": True},
}


def test_every_shared_text_is_masked_as_agreed() -> None:
    path = Path(__file__).parents[2] / "conformance" / "masking.json"
    shared = json.loads(path.read_text(encoding="utf-8"))
    manifest = {
        "plugin_id": "lupum.conformance",
        "version": "0.1.0",
        "license": "mit_or_apache2",
        "operations": ["echo"],
        "max_payload_bytes": 4096,
    }
    seen: list[str] = []

    def echo(_operation: str, arguments: str, _egress: bool) -> str:
        seen.append(json.loads(arguments)["text"])
        return arguments

    # By default a gateway leaves emails alone.
    by_default = lupum.Gateway.local_defaults()
    masks_emails = lupum.Gateway.from_config_json(json.dumps(MASKS_EMAILS))
    for gw in (by_default, masks_emails):
        gw.register_plugin(manifest, echo)
    for group in shared["groups"]:
        gw = masks_emails if group.get("mask_emails", False) else by_default
        for case in group["cases"]:
            text = shown = ""
            masked = 0
            for piece in case["text"]:
                if isinstance(piece, str):
                    text, shown = text + piece, shown + piece
                else:
                    ((kind, secret),) = piece.items()
                    text, shown = text + secret, shown + shared["placeholders"][kind]
                    masked += 1
            out = gw.invoke_plugin("lupum.conformance", "echo", json.dumps({"text": text}))
            assert seen.pop() == shown, text
            assert json.loads(out["payload_json"]) == {"text": shown}
            assert (out["input_redactions"], out["output_redactions"]) == (masked, 0), text
