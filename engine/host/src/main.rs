//! `lupum` Axum gateway, zero-config local proxy, CI RLVR eval runner, and local analysis CLI.
//!
//! Running `lupum` with no arguments (or `lupum serve`) starts the HTTP/SSE gateway
//! using `LUPUM_BIND` and optional `LUPUM_CONFIG`. `lupum proxy` auto-detects provider
//! API keys from the environment and launches a zero-config local gateway with Wolfgang
//! secret masking and adaptive circuit breakers. `lupum eval <suite.json>` runs multi-route
//! RLVR benchmark suites locally or remotely with table/markdown/JSON output and CI gating.

use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use maximus::config::MAX_CONFIG_FILE_BYTES;
use maximus::review::review_unified_patch;
use maximus::wolfgang::{WolfgangConfig, WolfgangInspector};
use maximus::{
    AgentSpoorSnapshot, CiAuditPolicy, CiAuditRequest, EvalSuiteReport, EvalSuiteRequest,
    GatewayConfig, GatewayFileConfig, Integrity, KalosDocumentRequest, MAX_CI_AUDIT_BYTES,
    MAX_KALOS_DOCUMENT_BYTES, MAX_KALOS_MEDIA_BYTES, PolicyDataClassification, ProxyConfigOptions,
    SbomRequest, ServicePipeline, SourceId, SourceSet, Spoor, StorageSpec, analyze_document,
    analyze_media_bytes, build_router, generate_sbom, replay_wal_directory, run_ci_audit,
};
use tracing_subscriber::EnvFilter;

mod checks;

const USAGE: &str = "\
lupum - deterministic model-routing gateway, local proxy, RLVR eval runner, and security CLI
https://lupum.io/

USAGE:
  lupum [serve]           Start the HTTP/SSE gateway (default; uses LUPUM_BIND, LUPUM_CONFIG)
  lupum proxy [options]   Start a zero-config local multi-provider proxy (auto-detects API keys)
  lupum eval <suite.json> Run a multi-route RLVR benchmark suite locally or against a live gateway
  lupum inspect <file>    Analyze an MP4, PNG, JPEG, WebP, PDF, DOCX, Typst, AsciiDoc, MD, or LaTeX file
  lupum scan <file>       Run Wolfgang sensitive-data masking, prompt-injection, and exploit scan
  lupum review <diff>     Run automated unified-diff patch safety review and Ethos alignment check
  lupum ci-audit <path>.. Audit licenses, Rust safety and Lean 4 proofs in files or whole folders
  lupum sbom <manifest>   Generate a CycloneDX 1.5 JSON SBOM from Cargo.toml or package.json
  lupum replay <wal-dir>  Verify a durable WAL offline and recompute ExactSum64 lupo advantages
  lupum config init       Print a starter JSON gateway configuration to stdout
  lupum config check <f>  Validate a JSON gateway configuration file (without starting the server)
  lupum --version         Print version information
  lupum --help            Print this help message
";

const PROXY_USAGE: &str = "\
lupum proxy - zero-config local multi-provider LLM gateway with Wolfgang secret masking

USAGE:
  lupum proxy [OPTIONS]

Auto-detects OPENAI_API_KEY, ANTHROPIC_API_KEY, and GEMINI_API_KEY from the environment.
When no keys are set (or --local is passed), deterministic local routes start automatically.

OPTIONS:
  --bind <host:port>        Bind address (default: LUPUM_BIND or 127.0.0.1:8080)
  --wal-dir <dir>           Persist episodes in a crash-safe local WAL directory
  --no-wolfgang             Disable default Wolfgang strict secret masking & injection firewall
  --local                   Always include deterministic local routes alongside detected providers
  --openai-model <model>    Model name for OPENAI_API_KEY route (default: gpt-4o-mini)
  --openai-endpoint <uri>   Custom OpenAI-compatible chat completions endpoint URI
  --anthropic-model <model> Model name for ANTHROPIC_API_KEY route (default: claude-sonnet-4-5)
  --gemini-model <model>    Model name for GEMINI_API_KEY route (default: gemini-2.5-flash)
  --require-token-env <VAR> Require Authorization: Bearer <$VAR> on /v1/* endpoints
  --print-config            Print the generated GatewayFileConfig JSON and exit
  -h, --help                Show this help message
";

const EVAL_USAGE: &str = "\
lupum eval - CI-grade multi-route RLVR benchmark runner

USAGE:
  lupum eval <suite.json|-> [OPTIONS]

OPTIONS:
  --config <gw.json>        Run locally using an explicit gateway JSON config
  --local                   Force deterministic local routes (ignores provider API keys in env)
  --url <base-url>          Run remotely against a live gateway (e.g. https://lupum.io/api)
  --token <bearer>          Bearer token for --url (defaults to LUPUM_API_TOKEN env var)
  --format <fmt>            Output format: table (default), markdown, or json
  --min-pass-rate-bps <n>   CI gate: exit non-zero if top route pass rate < n (0..=10000)
  --out <report.json>       Write the full pretty JSON EvalSuiteReport to a file
  --promote                 Enable lupo auto-promotion on the suite
  --spoor-confidentiality <lvl> Minimum wolves::spoor confidentiality (public|internal|confidential|restricted)
  --spoor-integrity <lvl>   Minimum wolves::spoor integrity (trusted|untrusted)
  --spoor-source <id>       Tag suite with wolves::spoor source index 0..127 (repeatable)
  -h, --help                Show this help message
";

#[tokio::main]
async fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let done = match &args[..] {
        [command, args @ ..] if command == "ci-audit" && !checks::is_one_file(args) => {
            checks::run(args)
        }
        _ => {
            let args: Result<Vec<_>, _> = args.into_iter().map(OsString::into_string).collect();
            match args {
                Ok(args) => run_cli(&args).await.map(|()| ExitCode::SUCCESS),
                Err(_) => Err("an argument is not in UTF-8".into()),
            }
        }
    };
    match done {
        Ok(code) => code,
        Err(err) => {
            eprintln!("lupum error: {err}");
            ExitCode::FAILURE
        }
    }
}

async fn run_cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    match args.first().map(String::as_str) {
        None | Some("serve") => run_gateway().await,
        Some("proxy") => run_proxy_cli(&args[1..]).await,
        Some("eval") => run_eval_cli(&args[1..]).await,
        Some("-h" | "--help" | "help") => {
            print!("{USAGE}");
            Ok(())
        }
        Some("-V" | "--version" | "version") => {
            println!("lupum {} (https://lupum.io/)", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        Some("inspect") => {
            let path = args.get(1).ok_or("usage: lupum inspect <file>")?;
            let json = inspect_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("scan") => {
            let path = args.get(1).ok_or("usage: lupum scan <file>")?;
            let json = scan_local_path(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("review") => {
            let path = args.get(1).ok_or("usage: lupum review <diff-file>")?;
            let json = review_local_diff(Path::new(path))?;
            println!("{json}");
            Ok(())
        }
        Some("ci-audit") => {
            let path = args.get(1).ok_or("usage: lupum ci-audit <file>")?;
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
        Some("replay") => {
            let dir = args.get(1).ok_or("usage: lupum replay <wal-dir>")?;
            let report = replay_wal_directory(Path::new(dir), Default::default())?;
            println!("{}", serde_json::to_string_pretty(&report)?);
            Ok(())
        }
        Some("config") => match args.get(1).map(String::as_str) {
            Some("init") => {
                let template = GatewayFileConfig::example_template();
                println!("{}", serde_json::to_string_pretty(&template)?);
                Ok(())
            }
            Some("check") => {
                let path = args
                    .get(2)
                    .ok_or("usage: lupum config check <config.json>")?;
                let cfg = GatewayFileConfig::from_file(Path::new(path))?;
                let _ = cfg.optimizer.to_optimizer_config()?;
                let _ = cfg.per_request_work_budget.to_work_budget()?;
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "valid": true,
                        "providers": cfg.providers.len(),
                        "routes": cfg.routes.len(),
                        "verifiers": cfg.verifiers.len(),
                        "policy_version": cfg.policy_version,
                    }))?
                );
                Ok(())
            }
            _ => Err("usage: lupum config <init|check <file>>".into()),
        },
        Some(other) => Err(format!("unknown subcommand `{other}` (run `lupum --help`)").into()),
    }
}

/// Gateway tracing targets retain the CLI's `lupum` prefix for existing filters.
fn log_filter(default: &str) -> EnvFilter {
    EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new(default))
}

async fn run_gateway() -> Result<(), Box<dyn std::error::Error>> {
    tracing_subscriber::fmt()
        .with_env_filter(log_filter("lupum=info"))
        .init();

    let bind_addr: SocketAddr = std::env::var("LUPUM_BIND")
        .or_else(|_| std::env::var("LUPOS_BIND"))
        .unwrap_or_else(|_| "127.0.0.1:8080".to_owned())
        .parse()?;

    // Bind first: opening a data folder takes it over from the gateway that holds it.
    let listener = tokio::net::TcpListener::bind(bind_addr).await?;
    let addr = listener.local_addr()?;

    let pipeline =
        match std::env::var_os("LUPUM_CONFIG").or_else(|| std::env::var_os("LUPOS_CONFIG")) {
            Some(path) => {
                let path = PathBuf::from(path);
                tracing::info!(config = %path.display(), "loading lupum gateway config");
                GatewayFileConfig::from_file(&path)?.build_pipeline()?
            }
            None => ServicePipeline::with_local_defaults(GatewayConfig::default())?,
        };
    tracing::info!(%addr, "lupum gateway listening");
    serve(listener, addr, pipeline).await
}

/// Serves `pipeline` on `listener`, bound to `addr`, until shutdown.
async fn serve(
    listener: tokio::net::TcpListener,
    addr: SocketAddr,
    pipeline: ServicePipeline,
) -> Result<(), Box<dyn std::error::Error>> {
    if let Some(warning) = open_access_warning(addr, pipeline.api_bearer_token().is_some()) {
        eprintln!("{warning}");
    }
    axum::serve(listener, build_router(pipeline.clone()))
        .with_graceful_shutdown(shutdown_signal())
        .await?;
    pipeline.finish_r2_changes().await;
    Ok(())
}

/// Warning for a gateway that other machines may use freely, or `None` if they cannot.
fn open_access_warning(addr: SocketAddr, token_required: bool) -> Option<String> {
    (!token_required && !addr.ip().to_canonical().is_loopback()).then(|| {
        format!(
            "lupum warning: {addr} is not a loopback address and no token is required, so anyone \
             who can reach it can use this gateway and its provider keys. Set \
             `api_bearer_token_env` in the config, or pass `--require-token-env` to `lupum proxy`."
        )
    })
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

#[derive(Debug, Eq, PartialEq)]
struct ProxyCliArgs {
    bind: Option<String>,
    options: ProxyConfigOptions,
    print_config: bool,
    show_help: bool,
}

fn parse_proxy_args(args: &[String]) -> Result<ProxyCliArgs, Box<dyn std::error::Error>> {
    let mut parsed = ProxyCliArgs {
        bind: None,
        options: ProxyConfigOptions::default(),
        print_config: false,
        show_help: false,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                parsed.show_help = true;
                return Ok(parsed);
            }
            "--no-wolfgang" => {
                parsed.options.strict_wolfgang = false;
            }
            "--local" => {
                parsed.options.include_local = true;
            }
            "--print-config" => {
                parsed.print_config = true;
            }
            "--bind" => {
                i += 1;
                parsed.bind = Some(
                    args.get(i)
                        .ok_or("missing value for --bind (expected host:port)")?
                        .clone(),
                );
            }
            "--wal-dir" => {
                i += 1;
                parsed.options.wal_dir =
                    Some(args.get(i).ok_or("missing value for --wal-dir")?.clone());
            }
            "--openai-model" => {
                i += 1;
                parsed.options.openai_model = args
                    .get(i)
                    .ok_or("missing value for --openai-model")?
                    .clone();
            }
            "--openai-endpoint" => {
                i += 1;
                parsed.options.openai_endpoint_uri = args
                    .get(i)
                    .ok_or("missing value for --openai-endpoint")?
                    .clone();
            }
            "--anthropic-model" => {
                i += 1;
                parsed.options.anthropic_model = args
                    .get(i)
                    .ok_or("missing value for --anthropic-model")?
                    .clone();
            }
            "--gemini-model" => {
                i += 1;
                parsed.options.gemini_model = args
                    .get(i)
                    .ok_or("missing value for --gemini-model")?
                    .clone();
            }
            "--require-token-env" => {
                i += 1;
                parsed.options.api_bearer_token_env = Some(
                    args.get(i)
                        .ok_or("missing value for --require-token-env")?
                        .clone(),
                );
            }
            other => {
                return Err(
                    format!("unknown proxy flag `{other}` (run `lupum proxy --help`)").into(),
                );
            }
        }
        i += 1;
    }
    Ok(parsed)
}

fn format_proxy_banner(addr: SocketAddr, cfg: &GatewayFileConfig) -> String {
    let routes_summary = cfg
        .routes
        .iter()
        .map(|r| format!("{} ({})", r.route_id, r.model))
        .collect::<Vec<_>>()
        .join(", ");
    let wolfgang_desc = if cfg.wolfgang.is_some() {
        "strict secret masking + prompt-injection/exploit firewall"
    } else {
        "disabled (--no-wolfgang)"
    };
    let storage_desc = match &cfg.storage {
        StorageSpec::Memory => "memory (pass --wal-dir <dir> for crash-safe WAL)".to_owned(),
        StorageSpec::FileWal { dir } => format!("file WAL ({dir})"),
    };
    let cb = cfg.circuit_breaker;
    let auth_line = match &cfg.api_bearer_token_env {
        Some(var) => format!("  auth:     Bearer token required (from ${var})\n"),
        None => String::new(),
    };
    format!(
        "\
lupum proxy v{} listening on http://{addr}
  routes:   {routes_summary}
  wolfgang: {wolfgang_desc}
  storage:  {storage_desc}
  circuits: adaptive breaker ({} failures -> {}ms cooldown)
{auth_line}
Quick start:
  export OPENAI_BASE_URL=http://{addr}/v1
  lupi --url http://{addr} \"hello\"
  curl -s http://{addr}/v1/routes
  MCP endpoint: http://{addr}/v1/mcp
",
        env!("CARGO_PKG_VERSION"),
        cb.failure_threshold,
        cb.cooldown_ms,
    )
}

async fn run_proxy_cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    let parsed = parse_proxy_args(args)?;
    if parsed.show_help {
        print!("{PROXY_USAGE}");
        return Ok(());
    }

    let cfg = GatewayFileConfig::for_local_proxy(&parsed.options);
    if parsed.print_config {
        println!("{}", serde_json::to_string_pretty(&cfg)?);
        return Ok(());
    }

    tracing_subscriber::fmt()
        .with_env_filter(log_filter("lupum=info"))
        .init();

    let bind_addr: SocketAddr = parsed
        .bind
        .or_else(|| std::env::var("LUPUM_BIND").ok())
        .or_else(|| std::env::var("LUPOS_BIND").ok())
        .unwrap_or_else(|| "127.0.0.1:8080".to_owned())
        .parse()?;

    // Bind first: opening a data folder takes it over from the gateway that holds it.
    let listener = tokio::net::TcpListener::bind(bind_addr).await?;
    let addr = listener.local_addr()?;
    let pipeline = cfg.build_pipeline()?;

    eprint!("{}", format_proxy_banner(addr, &cfg));
    serve(listener, addr, pipeline).await
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EvalOutputFormat {
    Table,
    Markdown,
    Json,
}

#[derive(Debug, Eq, PartialEq)]
struct EvalCliArgs {
    suite_path: String,
    config_path: Option<PathBuf>,
    force_local: bool,
    url: Option<String>,
    token: Option<String>,
    format: EvalOutputFormat,
    min_pass_rate_bps: Option<u32>,
    out_path: Option<PathBuf>,
    promote: bool,
    spoor_floor: Option<Spoor>,
    show_help: bool,
}

fn parse_eval_args(args: &[String]) -> Result<EvalCliArgs, Box<dyn std::error::Error>> {
    let mut suite_path: Option<String> = None;
    let mut config_path: Option<PathBuf> = None;
    let mut force_local = false;
    let mut url: Option<String> = None;
    let mut token: Option<String> = None;
    let mut format = EvalOutputFormat::Table;
    let mut min_pass_rate_bps: Option<u32> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut promote = false;
    let mut spoor_conf: Option<PolicyDataClassification> = None;
    let mut spoor_integ: Option<Integrity> = None;
    let mut spoor_sources = SourceSet::EMPTY;
    let mut has_spoor_flag = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                return Ok(EvalCliArgs {
                    suite_path: String::new(),
                    config_path: None,
                    force_local: false,
                    url: None,
                    token: None,
                    format: EvalOutputFormat::Table,
                    min_pass_rate_bps: None,
                    out_path: None,
                    promote: false,
                    spoor_floor: None,
                    show_help: true,
                });
            }
            "--config" => {
                i += 1;
                config_path = Some(PathBuf::from(
                    args.get(i).ok_or("missing value for --config")?,
                ));
            }
            "--local" => {
                force_local = true;
            }
            "--url" => {
                i += 1;
                url = Some(args.get(i).ok_or("missing value for --url")?.clone());
            }
            "--token" => {
                i += 1;
                token = Some(args.get(i).ok_or("missing value for --token")?.clone());
            }
            "--format" => {
                i += 1;
                let raw = args.get(i).ok_or("missing value for --format")?;
                format = match raw.to_ascii_lowercase().as_str() {
                    "table" => EvalOutputFormat::Table,
                    "markdown" | "md" => EvalOutputFormat::Markdown,
                    "json" => EvalOutputFormat::Json,
                    other => {
                        return Err(format!(
                            "invalid --format `{other}` (expected table, markdown, or json)"
                        )
                        .into());
                    }
                };
            }
            "--min-pass-rate-bps" => {
                i += 1;
                let raw = args.get(i).ok_or("missing value for --min-pass-rate-bps")?;
                let parsed_bps: u32 = raw.parse().map_err(|_| {
                    format!("invalid --min-pass-rate-bps `{raw}` (expected integer 0..=10000)")
                })?;
                if parsed_bps > 10_000 {
                    return Err(
                        format!("--min-pass-rate-bps {parsed_bps} exceeds maximum 10000").into(),
                    );
                }
                min_pass_rate_bps = Some(parsed_bps);
            }
            "--out" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).ok_or("missing value for --out")?));
            }
            "--promote" => {
                promote = true;
            }
            "--spoor-confidentiality" => {
                i += 1;
                let raw = args
                    .get(i)
                    .ok_or("missing value for --spoor-confidentiality")?;
                spoor_conf = Some(match raw.to_ascii_lowercase().as_str() {
                    "public" => PolicyDataClassification::Public,
                    "internal" => PolicyDataClassification::Internal,
                    "confidential" => PolicyDataClassification::Confidential,
                    "restricted" => PolicyDataClassification::Restricted,
                    other => {
                        return Err(format!(
                            "invalid --spoor-confidentiality `{other}` (expected public, internal, confidential, or restricted)"
                        )
                        .into());
                    }
                });
                has_spoor_flag = true;
            }
            "--spoor-integrity" => {
                i += 1;
                let raw = args.get(i).ok_or("missing value for --spoor-integrity")?;
                spoor_integ = Some(match raw.to_ascii_lowercase().as_str() {
                    "trusted" => Integrity::Trusted,
                    "untrusted" => Integrity::Untrusted,
                    other => {
                        return Err(format!(
                            "invalid --spoor-integrity `{other}` (expected trusted or untrusted)"
                        )
                        .into());
                    }
                });
                has_spoor_flag = true;
            }
            "--spoor-source" => {
                i += 1;
                let raw = args.get(i).ok_or("missing value for --spoor-source")?;
                let idx: u8 = raw.parse().map_err(|_| {
                    format!("invalid --spoor-source `{raw}` (expected integer 0..127)")
                })?;
                let sid = SourceId::new(idx).ok_or_else(|| {
                    format!("--spoor-source {idx} out of range (expected 0..127)")
                })?;
                spoor_sources = spoor_sources.with(sid);
                has_spoor_flag = true;
            }
            arg if arg.starts_with('-') && arg != "-" => {
                return Err(format!("unknown eval flag `{arg}` (run `lupum eval --help`)").into());
            }
            positional => {
                if suite_path.is_some() {
                    return Err(
                        format!("unexpected extra positional argument `{positional}`").into(),
                    );
                }
                suite_path = Some(positional.to_owned());
            }
        }
        i += 1;
    }

    let Some(suite_path) = suite_path else {
        return Err("usage: lupum eval <suite.json|-> [options] (run `lupum eval --help`)".into());
    };
    if config_path.is_some() && url.is_some() {
        return Err("--config and --url cannot be combined".into());
    }

    let spoor_floor = has_spoor_flag.then(|| {
        Spoor::new(
            spoor_conf.unwrap_or(PolicyDataClassification::Public),
            spoor_integ.unwrap_or(Integrity::Trusted),
            spoor_sources,
        )
    });

    Ok(EvalCliArgs {
        suite_path,
        config_path,
        force_local,
        url,
        token,
        format,
        min_pass_rate_bps,
        out_path,
        promote,
        spoor_floor,
        show_help: false,
    })
}

fn read_eval_suite(path: &str) -> Result<EvalSuiteRequest, Box<dyn std::error::Error>> {
    let bytes = if path == "-" {
        let mut out = Vec::new();
        let read_len = std::io::stdin()
            .take((MAX_CONFIG_FILE_BYTES + 1) as u64)
            .read_to_end(&mut out)?;
        if read_len > MAX_CONFIG_FILE_BYTES {
            return Err(
                format!("stdin eval suite exceeds {MAX_CONFIG_FILE_BYTES}-byte limit").into(),
            );
        }
        out
    } else {
        read_bounded(Path::new(path), MAX_CONFIG_FILE_BYTES)?
    };
    let suite: EvalSuiteRequest = serde_json::from_slice(&bytes)?;
    Ok(suite)
}

fn validate_remote_eval_base_url(base_url: &str) -> Result<String, Box<dyn std::error::Error>> {
    if base_url.chars().any(char::is_control) {
        return Err("remote eval --url must not contain control characters".into());
    }
    let trimmed = base_url.trim();
    if trimmed.is_empty() || trimmed.contains('#') || trimmed.chars().any(char::is_whitespace) {
        return Err(
            "remote eval --url must be a valid http:// or https:// base URL without whitespace, control characters, or fragments"
                .into(),
        );
    }
    let uri: http::Uri = trimmed
        .parse()
        .map_err(|err| format!("remote eval --url is not a valid URI: {err}"))?;
    let scheme = uri.scheme_str().unwrap_or_default();
    if !matches!(scheme, "http" | "https") || uri.authority().is_none() {
        return Err("remote eval --url must use http:// or https:// with an explicit host".into());
    }
    if uri.query().is_some() {
        return Err("remote eval --url must not include a query string".into());
    }
    Ok(trimmed.trim_end_matches('/').to_owned())
}

async fn run_eval_remote(
    base_url: &str,
    token: Option<&str>,
    suite: &EvalSuiteRequest,
) -> Result<EvalSuiteReport, Box<dyn std::error::Error>> {
    const MAX_REMOTE_EVAL_BYTES: usize = 4 * 1024 * 1024;
    let base = validate_remote_eval_base_url(base_url)?;
    let endpoint = format!("{base}/v1/evals/run");
    let payload = serde_json::to_vec(suite)?;
    let client = reqwest::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(120))
        .build()?;
    let mut req = client
        .post(&endpoint)
        .header(
            reqwest::header::USER_AGENT,
            format!("lupum-cli/{}", env!("CARGO_PKG_VERSION")),
        )
        .header(reqwest::header::CONTENT_TYPE, "application/json")
        .body(payload);
    if let Some(tok) = token.filter(|t| !t.trim().is_empty()) {
        req = req.bearer_auth(tok);
    }
    let mut resp = req.send().await?;
    let status = resp.status();
    let mut body = Vec::new();
    while let Some(chunk) = resp.chunk().await? {
        if body.len().saturating_add(chunk.len()) > MAX_REMOTE_EVAL_BYTES {
            return Err(format!(
                "remote eval response from {endpoint} exceeded {MAX_REMOTE_EVAL_BYTES}-byte limit"
            )
            .into());
        }
        body.extend_from_slice(&chunk);
    }
    if !status.is_success() {
        let snippet = String::from_utf8_lossy(&body);
        let trimmed: String = snippet
            .chars()
            .take(320)
            .map(|c| if c.is_control() { ' ' } else { c })
            .collect();
        return Err(format!("remote eval HTTP {status} from {endpoint}: {trimmed}").into());
    }
    let report: EvalSuiteReport = serde_json::from_slice(&body)?;
    Ok(report)
}

async fn execute_eval_report(
    parsed: &EvalCliArgs,
) -> Result<EvalSuiteReport, Box<dyn std::error::Error>> {
    let mut suite = read_eval_suite(&parsed.suite_path)?;
    if parsed.promote {
        suite.auto_promote = true;
    }
    if let Some(cli_floor) = parsed.spoor_floor {
        let effective = match suite.spoor_floor.as_ref() {
            Some(file_snap) => file_snap.try_into_spoor()?.join(cli_floor),
            None => cli_floor,
        };
        suite.spoor_floor = Some(AgentSpoorSnapshot::from_spoor(effective));
    }

    if let Some(base_url) = &parsed.url {
        let env_token = std::env::var("LUPUM_API_TOKEN").ok();
        let token = parsed.token.as_deref().or(env_token.as_deref());
        run_eval_remote(base_url, token, &suite).await
    } else {
        let pipeline = if let Some(cfg_path) = &parsed.config_path {
            GatewayFileConfig::from_file(cfg_path)?.build_pipeline()?
        } else if parsed.force_local {
            ServicePipeline::with_local_defaults(GatewayConfig::default())?
        } else {
            GatewayFileConfig::for_local_proxy(&ProxyConfigOptions::default()).build_pipeline()?
        };
        Ok(pipeline.run_eval(suite).await?)
    }
}

fn format_pass_rate_pct(bps: u32) -> String {
    format!("{}.{:02}%", bps / 100, bps % 100)
}

fn format_ms(us: u64) -> String {
    format!("{:.2}", us as f64 / 1_000.0)
}

fn format_spoor_summary(trail: &AgentSpoorSnapshot, rises: u32) -> String {
    if trail.sources.is_empty() {
        format!(
            "{}/{} (rises={rises})",
            trail.confidentiality_str(),
            trail.integrity.as_str()
        )
    } else {
        let srcs: Vec<String> = trail.sources.iter().map(u8::to_string).collect();
        format!(
            "{}/{} [{}] (rises={rises})",
            trail.confidentiality_str(),
            trail.integrity.as_str(),
            srcs.join(", ")
        )
    }
}

fn format_eval_table(report: &EvalSuiteReport) -> String {
    let headers = [
        "RANK",
        "ROUTE",
        "PROVIDER",
        "MODEL",
        "PASS RATE",
        "PASSED",
        "SCORE",
        "P50ms",
        "P95ms",
        "TOKENS",
        "COST ($)",
    ];
    let rows: Vec<[String; 11]> = report
        .leaderboard
        .iter()
        .map(|row| {
            [
                format!("#{}", row.rank),
                row.route_id.clone(),
                row.provider.clone(),
                row.model.clone(),
                format_pass_rate_pct(row.pass_rate_bps),
                format!("{}/{}", row.passed_cases, row.cases_run),
                format!("{}bps", row.mean_score_bps),
                format_ms(row.p50_latency_us),
                format_ms(row.p95_latency_us),
                row.total_tokens.to_string(),
                row.total_cost_usd.clone(),
            ]
        })
        .collect();

    let mut widths: [usize; 11] = std::array::from_fn(|idx| headers[idx].len());
    for row in &rows {
        for (idx, cell) in row.iter().enumerate() {
            widths[idx] = widths[idx].max(cell.len());
        }
    }

    let mut out = String::new();
    let winner = report.winner_route_id.as_deref().unwrap_or("none");
    let digest_short: String = report.report_sha256.chars().take(16).collect();
    let _ = writeln!(
        out,
        "Suite: {}  |  Winner: {}  |  Episodes: {} ({} routes x {} cases)  |  Policy: v{}{}",
        report.suite_name,
        winner,
        report.total_episodes,
        report.routes_evaluated,
        report.cases_per_route,
        report.active_policy_version,
        if report.optimizer_promoted {
            " [promoted]"
        } else {
            ""
        },
    );
    let _ = writeln!(
        out,
        "Digest: sha256:{digest_short}...  |  Spoor: {}",
        format_spoor_summary(&report.spoor_trail, report.spoor_rises)
    );

    let sep: String = widths
        .iter()
        .map(|w| "-".repeat(*w))
        .collect::<Vec<_>>()
        .join("-+-");
    let header_line: String = headers
        .iter()
        .enumerate()
        .map(|(i, h)| format!("{h:<width$}", width = widths[i]))
        .collect::<Vec<_>>()
        .join(" | ");
    let _ = writeln!(out, "{sep}");
    let _ = writeln!(out, "{header_line}");
    let _ = writeln!(out, "{sep}");

    for row in &rows {
        let line: String = row
            .iter()
            .enumerate()
            .map(|(i, cell)| {
                if i >= 4 {
                    format!("{cell:>width$}", width = widths[i])
                } else {
                    format!("{cell:<width$}", width = widths[i])
                }
            })
            .collect::<Vec<_>>()
            .join(" | ");
        let _ = writeln!(out, "{line}");
    }
    let _ = writeln!(out, "{sep}");
    out
}

fn format_eval_markdown(report: &EvalSuiteReport) -> String {
    let winner = report.winner_route_id.as_deref().unwrap_or("none");
    let digest_short: String = report.report_sha256.chars().take(16).collect();
    let mut out = String::new();
    let _ = writeln!(out, "## Lupum RLVR Eval: `{}`", report.suite_name);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "- **Winner:** `{winner}`  \n\
         - **Episodes:** {} ({} routes x {} cases)  \n\
         - **Policy:** `v{}`{}  \n\
         - **Spoor:** `{}`  \n\
         - **Certificate:** `sha256:{digest_short}...`",
        report.total_episodes,
        report.routes_evaluated,
        report.cases_per_route,
        report.active_policy_version,
        if report.optimizer_promoted {
            " (promoted)"
        } else {
            ""
        },
        format_spoor_summary(&report.spoor_trail, report.spoor_rises),
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "| Rank | Route | Provider | Model | Pass Rate | Passed | Score | P50 (ms) | P95 (ms) | Tokens | Cost (USD) |"
    );
    let _ = writeln!(
        out,
        "| ---: | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for row in &report.leaderboard {
        let _ = writeln!(
            out,
            "| #{} | `{}` | `{}` | `{}` | {} | {}/{} | {} bps | {} | {} | {} | `${}` |",
            row.rank,
            row.route_id,
            row.provider,
            row.model,
            format_pass_rate_pct(row.pass_rate_bps),
            row.passed_cases,
            row.cases_run,
            row.mean_score_bps,
            format_ms(row.p50_latency_us),
            format_ms(row.p95_latency_us),
            row.total_tokens,
            row.total_cost_usd,
        );
    }
    out
}

fn render_eval_report(
    report: &EvalSuiteReport,
    format: EvalOutputFormat,
) -> Result<String, Box<dyn std::error::Error>> {
    match format {
        EvalOutputFormat::Table => Ok(format_eval_table(report)),
        EvalOutputFormat::Markdown => Ok(format_eval_markdown(report)),
        EvalOutputFormat::Json => Ok(format!("{}\n", serde_json::to_string_pretty(report)?)),
    }
}

fn check_eval_gate(report: &EvalSuiteReport, min_pass_rate_bps: Option<u32>) -> Result<(), String> {
    let Some(required) = min_pass_rate_bps else {
        return Ok(());
    };
    let best = report
        .leaderboard
        .first()
        .map(|row| row.pass_rate_bps)
        .unwrap_or(0);
    if best < required {
        return Err(format!(
            "CI gate failed for suite `{}`: top route pass rate {} bps ({}) is below required --min-pass-rate-bps {} bps ({})",
            report.suite_name,
            best,
            format_pass_rate_pct(best),
            required,
            format_pass_rate_pct(required),
        ));
    }
    Ok(())
}

async fn run_eval_cli(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    let parsed = parse_eval_args(args)?;
    if parsed.show_help {
        print!("{EVAL_USAGE}");
        return Ok(());
    }

    // Standard output is for the report alone.
    tracing_subscriber::fmt()
        .with_env_filter(log_filter("lupum=warn"))
        .with_writer(std::io::stderr)
        .init();

    let report = execute_eval_report(&parsed).await?;
    if let Some(out_path) = &parsed.out_path {
        let json = serde_json::to_string_pretty(&report)?;
        std::fs::write(out_path, json)?;
    }

    let rendered = render_eval_report(&report, parsed.format)?;
    print!("{rendered}");

    check_eval_gate(&report, parsed.min_pass_rate_bps)?;
    Ok(())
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

    #[test]
    fn proxy_config_auto_detects_env_keys_and_falls_back_to_local() {
        let empty =
            GatewayFileConfig::for_local_proxy_with_env(&ProxyConfigOptions::default(), |_| false);
        assert_eq!(empty.providers.len(), 1);
        assert_eq!(empty.routes.len(), 2);
        assert_eq!(empty.routes[0].route_id, "local-fast");
        assert_eq!(empty.routes[1].route_id, "local-deep");
        assert!(empty.wolfgang.is_some());

        let parsed = parse_proxy_args(&[
            "--bind".into(),
            "127.0.0.1:9090".into(),
            "--no-wolfgang".into(),
            "--local".into(),
            "--openai-model".into(),
            "gpt-4.1-mini".into(),
            "--wal-dir".into(),
            "/tmp/lupum-proxy-wal".into(),
        ])
        .unwrap();
        assert_eq!(parsed.bind.as_deref(), Some("127.0.0.1:9090"));
        assert!(!parsed.options.strict_wolfgang);
        assert!(parsed.options.include_local);

        let multi = GatewayFileConfig::for_local_proxy_with_env(&parsed.options, |k| {
            matches!(k, "OPENAI_API_KEY" | "ANTHROPIC_API_KEY" | "GEMINI_API_KEY")
        });
        assert_eq!(multi.providers.len(), 4);
        assert_eq!(multi.routes.len(), 5);
        assert_eq!(multi.routes[0].model, "gpt-4.1-mini");
        assert_eq!(multi.routes[1].route_id, "anthropic-primary");
        assert_eq!(multi.routes[2].route_id, "gemini-primary");
        assert!(multi.wolfgang.is_none());

        let banner = format_proxy_banner("127.0.0.1:9090".parse().unwrap(), &multi);
        assert!(banner.contains("OPENAI_BASE_URL=http://127.0.0.1:9090/v1"));
        assert!(banner.contains("openai-primary (gpt-4.1-mini)"));
        assert!(banner.contains("/v1/mcp"));
    }

    #[test]
    fn open_access_warning_needs_a_reachable_address_and_no_token() {
        for addr in [
            "0.0.0.0:80",
            "[::]:80",
            "192.168.1.5:80",
            "[::ffff:10.0.0.1]:80",
        ] {
            let addr = addr.parse().unwrap();
            assert!(open_access_warning(addr, false).is_some(), "{addr}");
            assert!(open_access_warning(addr, true).is_none(), "{addr}");
        }
        for addr in [
            "127.0.0.1:80",
            "127.9.9.9:80",
            "[::1]:80",
            "[::ffff:127.0.0.1]:80",
        ] {
            let addr = addr.parse().unwrap();
            assert!(open_access_warning(addr, false).is_none(), "{addr}");
        }
    }

    #[tokio::test]
    async fn eval_cli_runs_locally_and_remotely_formats_outputs_and_enforces_ci_gate() {
        let dir = std::env::temp_dir().join(format!("lupum-eval-cli-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let suite_path = dir.join("suite.json");
        let out_path = dir.join("report.json");
        std::fs::write(
            &suite_path,
            serde_json::to_string_pretty(&serde_json::json!({
                "suite_name": "ci-smoke",
                "cases": [
                    {
                        "id": "echo-1",
                        "prompt": "VERIFY_OK deterministic check",
                        "verify": [
                            "non-empty-response",
                            { "kind": "contains", "substring": "VERIFY_OK" }
                        ]
                    },
                    {
                        "id": "echo-2",
                        "prompt": "SECOND_PASS deterministic check",
                        "verify": [
                            { "kind": "contains", "substring": "SECOND_PASS" }
                        ]
                    }
                ]
            }))
            .unwrap(),
        )
        .unwrap();

        let parsed_local = parse_eval_args(&[
            suite_path.to_string_lossy().into_owned(),
            "--local".into(),
            "--format".into(),
            "markdown".into(),
            "--min-pass-rate-bps".into(),
            "10000".into(),
            "--spoor-confidentiality".into(),
            "confidential".into(),
            "--spoor-integrity".into(),
            "untrusted".into(),
            "--spoor-source".into(),
            "7".into(),
            "--spoor-source".into(),
            "2".into(),
            "--out".into(),
            out_path.to_string_lossy().into_owned(),
        ])
        .unwrap();
        let report = execute_eval_report(&parsed_local).await.unwrap();
        assert_eq!(report.suite_name, "ci-smoke");
        assert_eq!(report.routes_evaluated, 2);
        assert_eq!(report.leaderboard[0].pass_rate_bps, 10_000);
        assert_eq!(
            report.spoor_trail.confidentiality,
            PolicyDataClassification::Confidential
        );
        assert_eq!(report.spoor_trail.integrity, Integrity::Untrusted);
        assert_eq!(report.spoor_trail.sources, vec![2, 7]);
        check_eval_gate(&report, parsed_local.min_pass_rate_bps).unwrap();

        let table = render_eval_report(&report, EvalOutputFormat::Table).unwrap();
        assert!(table.contains("Suite: ci-smoke"));
        assert!(table.contains("Spoor: confidential/untrusted [2, 7]"));
        assert!(table.contains("100.00%"));
        let md = render_eval_report(&report, EvalOutputFormat::Markdown).unwrap();
        assert!(md.contains("## Lupum RLVR Eval: `ci-smoke`"));
        assert!(md.contains("**Spoor:** `confidential/untrusted [2, 7]"));
        assert!(md.contains("| #1 |"));
        let json = render_eval_report(&report, EvalOutputFormat::Json).unwrap();
        assert!(json.contains("\"report_sha256\""));
        assert!(json.contains("\"spoor_trail\""));

        assert!(
            parse_eval_args(&[
                suite_path.to_string_lossy().into_owned(),
                "--spoor-source".into(),
                "128".into(),
            ])
            .is_err()
        );
        assert!(
            parse_eval_args(&[
                suite_path.to_string_lossy().into_owned(),
                "--spoor-confidentiality".into(),
                "secret".into(),
            ])
            .is_err()
        );

        // Exercise full CLI dispatch including `--out` artifact writing and `proxy --print-config`
        run_cli(&[
            "eval".into(),
            suite_path.to_string_lossy().into_owned(),
            "--local".into(),
            "--format".into(),
            "json".into(),
            "--min-pass-rate-bps".into(),
            "10000".into(),
            "--out".into(),
            out_path.to_string_lossy().into_owned(),
        ])
        .await
        .unwrap();
        let written: EvalSuiteReport =
            serde_json::from_str(&std::fs::read_to_string(&out_path).unwrap()).unwrap();
        assert_eq!(written.suite_name, "ci-smoke");
        assert_eq!(written.leaderboard[0].pass_rate_bps, 10_000);

        run_cli(&["proxy".into(), "--print-config".into(), "--local".into()])
            .await
            .unwrap();

        // Failing CI gate case
        let fail_suite = dir.join("fail_suite.json");
        std::fs::write(
            &fail_suite,
            serde_json::to_string_pretty(&serde_json::json!({
                "suite_name": "ci-regression",
                "cases": [
                    {
                        "id": "must-fail",
                        "prompt": "hello",
                        "verify": [{ "kind": "contains", "substring": "IMPOSSIBLE_TOKEN_XYZ" }]
                    }
                ]
            }))
            .unwrap(),
        )
        .unwrap();
        let parsed_fail = parse_eval_args(&[
            fail_suite.to_string_lossy().into_owned(),
            "--local".into(),
            "--min-pass-rate-bps".into(),
            "8000".into(),
        ])
        .unwrap();
        let fail_report = execute_eval_report(&parsed_fail).await.unwrap();
        assert_eq!(fail_report.leaderboard[0].pass_rate_bps, 0);
        let gate_err = check_eval_gate(&fail_report, parsed_fail.min_pass_rate_bps).unwrap_err();
        assert!(gate_err.contains("CI gate failed"));

        // Remote `--url` execution against an ephemeral live Axum gateway
        let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, build_router(pipeline)).await;
        });

        let parsed_remote = parse_eval_args(&[
            suite_path.to_string_lossy().into_owned(),
            "--url".into(),
            format!("http://{addr}"),
            "--format".into(),
            "json".into(),
            "--promote".into(),
        ])
        .unwrap();
        let remote_report = execute_eval_report(&parsed_remote).await.unwrap();
        assert_eq!(remote_report.suite_name, "ci-smoke");
        assert_eq!(remote_report.leaderboard[0].pass_rate_bps, 10_000);

        server.abort();
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn remote_eval_base_url_validation_enforces_http_without_query_or_fragment() {
        assert_eq!(
            validate_remote_eval_base_url("http://127.0.0.1:8080/").unwrap(),
            "http://127.0.0.1:8080"
        );
        assert_eq!(
            validate_remote_eval_base_url("https://gateway.example.com/api").unwrap(),
            "https://gateway.example.com/api"
        );
        for bad in [
            "",
            "file:///etc/passwd",
            "ftp://example.com",
            "http://127.0.0.1:8080?foo=bar",
            "https://example.com#frag",
            "http://example.com/a b",
            "http://example.com/\n",
        ] {
            assert!(validate_remote_eval_base_url(bad).is_err(), "{bad}");
        }
    }
}
