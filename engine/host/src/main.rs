//! `lupum` Axum gateway binary with optional JSON config and graceful shutdown.

use std::net::SocketAddr;
use std::path::PathBuf;

use lupum::{GatewayConfig, GatewayFileConfig, ServicePipeline, build_router};
use tracing_subscriber::EnvFilter;

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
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

async fn shutdown_signal() {
    let _ = tokio::signal::ctrl_c().await;
    tracing::info!("shutdown signal received; draining lupum gateway");
}
