//! `lupi`: Live terminal dashboard and interactive control TUI for `lupum`.

pub mod client;
pub mod render;
pub mod state;

pub use client::{ClientError, LuposClient};
pub use render::render_dashboard;
pub use state::{
    DashboardEvent, DashboardState, DashboardTab, EpisodeRow, EpisodesEnvelope, MetricsView,
    RouteView, StreamLine, summarize_sse_payload,
};

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use lupum::{GatewayConfig, ServicePipeline, build_router};
    use tokio::sync::mpsc;

    use super::*;

    #[tokio::test]
    async fn lupi_client_and_dashboard_monitor_live_lupum_gateway_over_tcp_and_sse() {
        let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
        let app = build_router(pipeline);
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let url = format!("http://{addr}");
        let client = LuposClient::new(&url, Duration::from_secs(5)).unwrap();

        // Start SSE consumer task.
        let (tx, mut rx) = mpsc::channel(32);
        let sse_client = client.clone();
        let sse_task = tokio::spawn(async move {
            let _ = sse_client.stream_events(tx).await;
        });
        // Give SSE stream a moment to attach.
        tokio::time::sleep(Duration::from_millis(50)).await;

        // Send a routed message through lupi -> lupum.
        let sent = client
            .send_message(
                1,
                0,
                "hello from lupi",
                Some("local-fast"),
                Some("tui-group"),
            )
            .await
            .unwrap();
        assert_eq!(sent["episode"]["verified_pass"], true);

        // Confirm live SSE event arrives on lupi's stream receiver.
        let sse_line = tokio::time::timeout(Duration::from_secs(3), rx.recv())
            .await
            .unwrap()
            .expect("SSE event received");
        assert_eq!(sse_line.event, "pipeline");
        assert!(sse_line.summary.contains("ep#1"));
        assert!(sse_line.summary.contains("PASS"));

        // Hydrate DashboardState and render deterministic frame.
        let metrics = client.fetch_metrics().await.unwrap();
        let episodes = client.fetch_episodes(16).await.unwrap();
        let mut dash = DashboardState::new(&url, 32, 32);
        dash.apply(DashboardEvent::MetricsUpdated(metrics));
        dash.apply(DashboardEvent::EpisodesUpdated(episodes.episodes));
        dash.apply(DashboardEvent::StreamEvent(sse_line));

        let frame = render_dashboard(&dash, 100, false);
        assert!(frame.contains("LUPI // Lupum OS Live Monitor"));
        assert!(frame.contains("local-fast"));
        assert!(frame.contains("tui-group"));
        assert!(frame.contains("PASS"));
        assert!(frame.contains("ep#1"));

        // Verify /v1/log inspection and /v1/storage/compact through LuposClient.
        let log = client.fetch_log_range(0, 16).await.unwrap();
        assert_eq!(log["count"], 1);
        assert_eq!(log["records"][0]["offset"], 0);
        let compact = client.compact_storage(1).await.unwrap();
        assert_eq!(compact["reclaimed_records"], 1);

        sse_task.abort();
        server.abort();
    }

    #[tokio::test]
    async fn lupi_client_validates_timeout_and_parses_multiline_sse_events() {
        use axum::routing::get;

        assert!(LuposClient::new("http://127.0.0.1:8080", Duration::ZERO).is_err());
        assert!(LuposClient::new("https://127.0.0.1:8080", Duration::from_secs(1)).is_err());

        let app = axum::Router::new().route(
            "/v1/stream",
            get(|| async {
                (
                    [(axum::http::header::CONTENT_TYPE, "text/event-stream")],
                    "event: status\ndata: line-one\ndata: line-two\n\n",
                )
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let client = LuposClient::new(format!("http://{addr}"), Duration::from_secs(5)).unwrap();
        let (tx, mut rx) = mpsc::channel(8);
        client.stream_events(tx).await.unwrap();
        let line = rx.recv().await.expect("multiline SSE event");
        assert_eq!(line.event, "status");
        assert_eq!(line.summary, "line-one\nline-two");
        server.abort();
    }
}
