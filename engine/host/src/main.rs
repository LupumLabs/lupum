//! `lupum` Axum gateway and standalone local analysis CLI.
//!
//! Running `lupum` with no arguments (or `lupum serve`) starts the HTTP/SSE gateway
//! using `LUPUM_BIND` and optional `LUPUM_CONFIG`. Local subcommands (`inspect`, `scan`,
//! `review`) operate offline on local files without starting a server.

use std::fs::File;
use std::io::Read;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use lupum::review::review_unified_patch;
use lupum::wolfgang::{WolfgangConfig, WolfgangInspector};
use lupum::{
    CiAuditPolicy, CiAuditRequest, GatewayConfig, GatewayFileConfig, KalosDocumentRequest,
    MAX_CI_AUDIT_BYTES, MAX_KALOS_DOCUMENT_BYTES, MAX_KALOS_MEDIA_BYTES, SbomRequest,
    ServicePipeline, analyze_document, analyze_media_bytes, build_router, generate_sbom,
    run_ci_audit,
};
use tracing_subscriber::EnvFilter;

const USAGE: &str = "\
lupum - deterministic model-routing gateway and local media/security CLI
https://lupum.io/

USAGE:
  lupum [serve]           Start the HTTP/SSE gateway (default; uses LUPUM_BIND, LUPUM_CONFIG)
  lupum inspect <file>    Analyze an MP4, PNG, JPEG, WebP, PDF, DOCX, Typst, AsciiDoc, MD, or LaTeX file
  lupum scan <file>       Run Wolfgang sensitive-data masking, prompt-injection, and exploit scan
  lupum review <diff>     Run automated unified-diff patch safety review and Ethos alignment check
  lupum ci-audit <file>   Run CI/CD SPDX license, Rust safety, and Lean 4 proof obligation audit
  lupum sbom <manifest>   Generate a CycloneDX 1.5 JSON SBOM from Cargo.toml or package.json
  lupum --version         Print version information
  lupum --help            Print this help message
";

#[tokio::main]
async fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run_cli(&args).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("lupum error: {err}");
            ExitCode::FAILURE
        }
    }
}

async fn run_cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    match args.first().map(String::as_str) {
        None | Some("serve") => run_gateway().await,
        Some("-h" | "--help" | "help") => {
            print!("{USAGE}");
            Ok(())
        }
        Some("-V" | "--version" | "version") => {
            println!("lupum {} (https://lupum.io/)", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        Some("inspect") => {
            let path = args
                .get(1)
                .ok_or("usage: lupum inspect <file>")?;
            let json = inspect_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("scan") => {
            let path = args
                .get(1)
                .ok_or("usage: lupum scan <file>")?;
            let json = scan_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("review") => {
            let path = args
                .get(1)
                .ok_or("usage: lupum review <diff-file>")?;
            let json = review_local_diff(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("ci-audit") => {
            let path = args
                .get(1)
                .ok_or("usage: lupum ci-audit <file>")?;
            let json = ci_audit_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("sbom") => {
            let path = args
                .get(1)
                .ok_or("usage: lupum sbom <Cargo.toml|package.json>")?;
            let json = sbom_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some(other) => Err(format!("unknown subcommand `{other}` (run `lupum --help`)").into()),
    }
}

async fn run_gateway() -> Result<(), Box<dyn std::error::Error>> {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("lupum=info")),
        )
        .init();

    let bind_addr: SocketAddr = std::env::var("LUPUM_BIND")
        .or_else(|_| std::env::var("LUPOS_BIND"))
        .unwrap_or_else(|_| "127.0.0.1:8080".to_owned())
        .parse()?;

    let pipeline =
        match std::env::var_os("LUPUM_CONFIG").or_else(|| std::env::var_os("LUPOS_CONFIG")) {
            Some(path) => {
                let path = PathBuf::from(path);
                tracing::info!(config = %path.display(), "loading lupum gateway config");
                GatewayFileConfig::from_file(&path)?.build_pipeline()?
            }
            None => ServicePipeline::with_local_defaults(GatewayConfig::default())?,
        };
    let app = build_router(pipeline);

    let listener = tokio::net::TcpListener::bind(bind_addr).await?;
    tracing::info!(addr = %bind_addr, "lupum gateway listening");

    axum::serve(listener, app)
        .with_graceful_shutdown(shutdown_signal())
        .await?;
    Ok(())
}

fn read_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let file = File::open(path)?;
    let mut out = Vec::new();
    let read_len = file.take((max_bytes + 1) as u64).read_to_end(&mut out)?;
    if read_len > max_bytes {
        return Err(format!("file `{}` exceeds {max_bytes}-byte limit", path.display()).into());
    }
    Ok(out)
}

fn inspect_local_path(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    let bytes = read_bounded(path, MAX_KALOS_MEDIA_BYTES)?;
    let filename = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("input.bin");
    if let Ok(media_report) = analyze_media_bytes(filename, &bytes) {
        return Ok(serde_json::to_string_pretty(&media_report)?);
    }
    if bytes.len() > MAX_KALOS_DOCUMENT_BYTES {
        return Err(format!(
            "unrecognized binary format and size exceeds document limit ({MAX_KALOS_DOCUMENT_BYTES} bytes)"
        )
        .into());
    }
    let content = String::from_utf8(bytes)
        .map_err(|_| "file is neither a supported binary media format nor valid UTF-8 text")?;
    let doc_report = analyze_document(&KalosDocumentRequest {
        filename: Some(filename.to_owned()),
        format: None,
        content,
        archive_to_plethos: false,
    })?;
    Ok(serde_json::to_string_pretty(&doc_report)?)
}

fn scan_local_path(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    let bytes = read_bounded(path, MAX_KALOS_DOCUMENT_BYTES)?;
    let content = String::from_utf8(bytes)?;
    let inspector = WolfgangInspector::new(WolfgangConfig::audit_preset())?;
    let (sanitized, report) = inspector.inspect_text(&content);
    let summary = serde_json::json!({
        "file": path.display().to_string(),
        "input_bytes": content.len(),
        "sanitized_bytes": sanitized.len(),
        "clean": report.findings.is_empty() && report.redactions.is_empty(),
        "finding_count": report.findings.len(),
        "redaction_count": report.redactions.len(),
        "report": report,
    });
    Ok(serde_json::to_string_pretty(&summary)?)
}

fn review_local_diff(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    let bytes = read_bounded(path, MAX_KALOS_DOCUMENT_BYTES)?;
    let diff = String::from_utf8(bytes)?;
    let inspector = WolfgangInspector::new(WolfgangConfig::audit_preset())?;
    let report = review_unified_patch(&diff, Some(&inspector))?;
    Ok(serde_json::to_string_pretty(&report)?)
}

fn ci_audit_local_path(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    let bytes = read_bounded(path, MAX_CI_AUDIT_BYTES)?;
    let content = String::from_utf8(bytes)?;
    let filename = path
        .file_name()
        .and_then(|s| s.to_str())
        .map(ToOwned::to_owned);
    let report = run_ci_audit(&CiAuditRequest {
        filename,
        kind: None,
        content,
        policy: CiAuditPolicy::default(),
    })?;
    Ok(serde_json::to_string_pretty(&report)?)
}

fn sbom_local_path(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    let bytes = read_bounded(path, MAX_CI_AUDIT_BYTES)?;
    let content = String::from_utf8(bytes)
        .map_err(|_| format!("file `{}` is not valid UTF-8", path.display()))?;
    let filename = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("Cargo.toml")
        .to_owned();
    let doc = generate_sbom(&SbomRequest { filename, content })?;
    Ok(serde_json::to_string_pretty(&doc)?)
}

async fn shutdown_signal() {
    let _ = tokio::signal::ctrl_c().await;
    tracing::info!("shutdown signal received; draining lupum gateway");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_inspect_scan_and_review_work_offline_on_temp_files() {
        let dir = std::env::temp_dir().join(format!("lupum-cli-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        let typ_path = dir.join("brief.typ");
        std::fs::write(&typ_path, "= Title\n\n[SOURCE THEOREM] Exact $x + 1$.\n").unwrap();
        let inspected = inspect_local_path(&typ_path).unwrap();
        assert!(inspected.contains("\"format\": \"typst\""));

        let secret_path = dir.join("note.txt");
        std::fs::write(
            &secret_path,
            "Token sk-proj-synthetic0123456789abcdef0123 must be masked.",
        )
        .unwrap();
        let scanned = scan_local_path(&secret_path).unwrap();
        assert!(scanned.contains("\"clean\": false"));
        assert!(!scanned.contains("sk-proj-synthetic"));

        let diff_path = dir.join("change.diff");
        std::fs::write(
            &diff_path,
            "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,1 +1,2 @@\n pub fn ok() {}\n+pub fn safe_add(a: u32, b: u32) -> u32 { a.saturating_add(b) }\n",
        )
        .unwrap();
        let reviewed = review_local_diff(&diff_path).unwrap();
        assert!(reviewed.contains("\"decision\": \"approve\""));

        let cargo_path = dir.join("Cargo.toml");
        std::fs::write(
            &cargo_path,
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nlicense = \"MIT OR Apache-2.0\"\n[dependencies]\nserde = \"1.0\"\nloup = { path = \"../../loup\" }\n",
        )
        .unwrap();
        let audited = ci_audit_local_path(&cargo_path).unwrap();
        assert!(audited.contains("\"verdict\": \"pass\""));
        let sbom = sbom_local_path(&cargo_path).unwrap();
        assert!(sbom.contains("\"bomFormat\": \"CycloneDX\""));
        assert!(sbom.contains("pkg:cargo/serde"));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
