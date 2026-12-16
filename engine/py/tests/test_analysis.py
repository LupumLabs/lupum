import lupum


def _build_minimal_mp4() -> bytes:
    def box(kind: bytes, payload: bytes) -> bytes:
        return (len(payload) + 8).to_bytes(4, "big") + kind + payload

    ftyp = box(b"ftyp", b"isom" + (512).to_bytes(4, "big") + b"isomiso2avc1mp41")
    mvhd = bytearray(100)
    mvhd[12:16] = (1000).to_bytes(4, "big")
    mvhd[16:20] = (3000).to_bytes(4, "big")
    moov = box(b"moov", box(b"mvhd", bytes(mvhd)))
    mdat = box(b"mdat", b"\x00\x00\x00\x01")
    return ftyp + moov + mdat


def test_kalos_document_and_mp4_analysis() -> None:
    doc = lupum.analyze_document(
        "= Routing Brief\n\n[SOURCE THEOREM] Exact $x + 1$.\n",
        filename="brief.typ",
    )
    assert doc["format"] == "typst"
    assert len(doc["headings"]) == 1
    assert doc["math"]["inline_count"] == 1
    assert doc["wolfgang_security_clean"] is True

    mp4 = lupum.analyze_media_bytes("demo.mp4", _build_minimal_mp4())
    assert mp4["media_kind"] == "video"
    assert mp4["format"] == "mp4"
    assert mp4["mp4"]["major_brand"] == "isom"
    assert mp4["mp4"]["fast_start"] is True
    assert mp4["mp4"]["duration_ms"] == 3000


def test_wolfgang_ethos_and_review_helpers() -> None:
    sec = lupum.inspect_security(
        "Leaked token sk-proj-synthetic0123456789abcdef0123 inside prompt."
    )
    assert sec["clean"] is False
    assert sec["redaction_count"] >= 1
    assert "sk-proj-synthetic" not in sec["sanitized_text"]

    rev = lupum.review_patch(
        "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,1 +1,2 @@\n pub fn ok() {}\n+pub fn add(a: u32, b: u32) -> u32 { a.saturating_add(b) }\n"
    )
    assert rev["decision"] == "approve"

    eth = lupum.audit_decision_text("All invariants verified strictly by cargo test.")
    assert "findings" in eth
