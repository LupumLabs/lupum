//! Property-based fuzz tests and security hardening regression tests for untrusted-input parsers
//! and secret-bearing types in `lupum`.

use axum::body::Body;
use axum::http::{Request, StatusCode};
use maximus::verifier::{find_forbidden_lean_command, find_forbidden_lean_token};
use maximus::{
    GatewayConfig, PlethosConfig, PlethosObjectStore, R2Client, SbomRequest, ServicePipeline,
    TabularAnalyzeRequest, analyze_media_bytes, analyze_tabular, build_router, generate_sbom,
};
use proptest::prelude::*;
use tower::ServiceExt;

#[test]
fn secret_bearing_types_redact_credentials_in_debug_output() {
    let r2 = R2Client::new_explicit(
        "https://account.r2.cloudflarestorage.com".to_owned(),
        "lupum-test-bucket".to_owned(),
        "auto".to_owned(),
        "prefix".to_owned(),
        "AKIA_SUPER_SECRET_ACCESS_KEY_ID".to_owned(),
        "SUPER_SECRET_R2_SIGNING_KEY_VALUE".to_owned(),
        true,
        true,
        5_000,
    )
    .expect("valid R2 client");
    let r2_dbg = format!("{r2:?}");
    assert!(r2_dbg.contains("<redacted>"));
    assert!(!r2_dbg.contains("AKIA_SUPER_SECRET_ACCESS_KEY_ID"));
    assert!(!r2_dbg.contains("SUPER_SECRET_R2_SIGNING_KEY_VALUE"));

    let store = PlethosObjectStore::open(PlethosConfig::default()).expect("valid plethos store");
    let store_dbg = format!("{store:?}");
    assert!(store_dbg.contains("archive_key: \"<redacted>\""));
}

#[test]
fn kalos_handles_overflow_mp4_stsd_and_docx_zip_headers_without_panicking() {
    // Crafted MP4 with ftyp + moov/trak/mdia/minf/stbl/stsd carrying esz = u32::MAX.
    let mut mp4 = Vec::new();
    // ftyp box (16 bytes)
    mp4.extend_from_slice(&16u32.to_be_bytes());
    mp4.extend_from_slice(b"ftyp");
    mp4.extend_from_slice(b"isom");
    mp4.extend_from_slice(&0u32.to_be_bytes());
    // stsd payload (20 bytes) with entry_count=1 and entry_size=u32::MAX
    let mut stsd = Vec::new();
    stsd.extend_from_slice(&28u32.to_be_bytes());
    stsd.extend_from_slice(b"stsd");
    stsd.extend_from_slice(&0u32.to_be_bytes()); // version/flags
    stsd.extend_from_slice(&1u32.to_be_bytes()); // entry count
    stsd.extend_from_slice(&u32::MAX.to_be_bytes()); // malicious overflow esz
    stsd.extend_from_slice(b"avc10000");

    fn wrap(kind: &[u8; 4], inner: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + inner.len());
        out.extend_from_slice(&((8 + inner.len()) as u32).to_be_bytes());
        out.extend_from_slice(kind);
        out.extend_from_slice(inner);
        out
    }

    let stbl = wrap(b"stbl", &stsd);
    let minf = wrap(b"minf", &stbl);
    let mdia = wrap(b"mdia", &minf);
    let trak = wrap(b"trak", &mdia);
    let moov = wrap(b"moov", &trak);
    mp4.extend_from_slice(&moov);
    let _ = analyze_media_bytes("crafted.mp4", &mp4);

    // Crafted DOCX ZIP local file header with comp_size = u32::MAX and name_len = u16::MAX.
    let mut docx = vec![0u8; 64];
    docx[0..4].copy_from_slice(b"PK\x03\x04");
    docx[18..22].copy_from_slice(&u32::MAX.to_le_bytes());
    docx[26..28].copy_from_slice(&u16::MAX.to_le_bytes());
    docx[28..30].copy_from_slice(&u16::MAX.to_le_bytes());
    let _ = analyze_media_bytes("crafted.docx", &docx);
}

#[tokio::test]
async fn rlvr_campaign_endpoints_consistently_validate_episodes_per_route_bounds() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    for (path, payload) in [
        (
            "/v1/ethos/rlvr/run",
            serde_json::json!({ "episodes_per_route": 0 }),
        ),
        (
            "/v1/ethos/rlvr/run",
            serde_json::json!({ "episodes_per_route": 7 }),
        ),
        (
            "/v1/mary/rlvr/run",
            serde_json::json!({
                "challenge_id": "mary-blue-adaptation-causal",
                "episodes_per_route": 0
            }),
        ),
        (
            "/v1/mary/rlvr/run",
            serde_json::json!({
                "challenge_id": "mary-blue-adaptation-causal",
                "episodes_per_route": 7
            }),
        ),
    ] {
        let resp = app
            .clone()
            .oneshot(
                Request::post(path)
                    .header("content-type", "application/json")
                    .body(Body::from(payload.to_string()))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(
            resp.status(),
            StatusCode::BAD_REQUEST,
            "expected 400 on {path} with {payload}"
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn kalos_media_parser_never_panics_on_arbitrary_or_prefixed_bytes(
        prefix_kind in 0u8..7,
        body in proptest::collection::vec(any::<u8>(), 0..256),
    ) {
        let mut bytes = match prefix_kind {
            0 => b"\x89PNG\r\n\x1a\n".to_vec(),
            1 => b"\xFF\xD8\xFF".to_vec(),
            2 => b"RIFF\x24\x00\x00\x00WEBP".to_vec(),
            3 => b"%PDF-1.7\n".to_vec(),
            4 => b"PK\x03\x04".to_vec(),
            5 => b"\x00\x00\x00\x10ftypisom\x00\x00\x00\x00".to_vec(),
            _ => Vec::new(),
        };
        bytes.extend_from_slice(&body);
        let _ = analyze_media_bytes("fuzz.bin", &bytes);
    }

    #[test]
    fn tabular_sbom_and_lean_scanners_never_panic_on_arbitrary_utf8(s in "\\PC{0,256}") {
        let _ = analyze_tabular(&TabularAnalyzeRequest {
            csv: s.clone(),
            filter_equals: None,
            group_by: None,
            metric_column: None,
            anonymize_columns: Vec::new(),
        });
        let _ = generate_sbom(&SbomRequest {
            filename: "Cargo.toml".into(),
            content: s.clone(),
        });
        let _ = generate_sbom(&SbomRequest {
            filename: "package.json".into(),
            content: s.clone(),
        });
        let _ = find_forbidden_lean_token(&s);
        let _ = find_forbidden_lean_command(&s);
    }
}
