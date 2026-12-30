//! Shared test helpers for `lupum` integration tests.

use axum::body::to_bytes;
use loup::ChatRequest;
use maximus::ModelProvider;
use serde_json::Value;

#[allow(dead_code)]
pub async fn json_body(resp: axum::response::Response) -> Value {
    let bytes = to_bytes(resp.into_body(), 1024 * 1024).await.unwrap();
    serde_json::from_slice(&bytes).unwrap()
}

#[allow(dead_code)]
pub struct FixedReplyProvider {
    pub reply: String,
}

impl ModelProvider for FixedReplyProvider {
    fn name(&self) -> &str {
        "fixed"
    }

    fn complete<'a>(
        &'a self,
        target: &'a loup::RouteTarget,
        _request: &'a ChatRequest,
    ) -> maximus::provider::ProviderFuture<'a, loup::ChatResponse> {
        let reply = self.reply.clone();
        Box::pin(async move {
            Ok(loup::ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content: reply,
                usage: loup::TokenUsage {
                    prompt_tokens: 16,
                    completion_tokens: 8,
                    cached_tokens: 0,
                },
                latency_us: 100,
            })
        })
    }

    fn complete_with_options<'a>(
        &'a self,
        target: &'a loup::RouteTarget,
        request: &'a ChatRequest,
        _options: &'a maximus::provider::CompletionOptions,
    ) -> maximus::provider::ProviderFuture<'a, maximus::provider::ProviderCompletion> {
        Box::pin(async move {
            let response = self.complete(target, request).await?;
            Ok(maximus::provider::ProviderCompletion {
                response,
                tool_calls: Vec::new(),
                finish_reason: "stop".to_owned(),
                usage_measured: true,
            })
        })
    }
}
