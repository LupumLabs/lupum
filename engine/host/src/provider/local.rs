//! Deterministic zero-network local model provider for tests, benchmarks, and dev mode.

use std::time::Instant;

use loup::{ChatRequest, ChatResponse, RouteTarget, RoutingPolicy, TokenUsage, ValidatedName};
use tokio::sync::mpsc;

use super::{
    CompletionOptions, ModelProvider, ProviderCompletion, ProviderFuture, ResponseFormat,
    StreamDelta, ToolCall, ToolChoice, ToolDefinition,
};

/// Deterministic zero-network local model provider for tests, benchmarks, and `marcellus` dev.
#[derive(Clone, Debug)]
pub struct DeterministicLocalProvider {
    name: ValidatedName,
    prefix: String,
}

impl DeterministicLocalProvider {
    /// Creates a deterministic provider answering with `[<prefix>:<model>] <last_user_msg>`.
    pub fn new(name: ValidatedName, prefix: impl Into<String>) -> Self {
        Self {
            name,
            prefix: prefix.into(),
        }
    }
}

impl ModelProvider for DeterministicLocalProvider {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn reach(&self) -> wolves::Reach {
        wolves::Reach::Local
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        let prefix = self.prefix.clone();
        Box::pin(async move {
            let start = Instant::now();
            let prompt_tokens = request.prompt_tokens_upper_bound.unwrap_or_else(|| {
                RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16)
                    .unwrap_or(u64::MAX)
            });
            let last_msg = request
                .messages
                .last()
                .map(|m| m.content.as_str())
                .unwrap_or("");
            let content = format!("[{}:{}] {}", prefix, target.model.as_str(), last_msg);
            let completion_tokens = ((content.len() as u64).saturating_add(3) / 4).max(1);
            let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
            Ok(ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content,
                usage: TokenUsage {
                    prompt_tokens,
                    completion_tokens,
                    cached_tokens: 0,
                },
                latency_us,
            })
        })
    }

    fn complete_with_options<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        options: &'a CompletionOptions,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        let prefix = self.prefix.clone();
        Box::pin(async move {
            let start = Instant::now();
            let prompt_tokens = request.prompt_tokens_upper_bound.unwrap_or_else(|| {
                RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16)
                    .unwrap_or(u64::MAX)
            });
            let last_msg = request
                .messages
                .last()
                .map(|m| m.content.as_str())
                .unwrap_or("");

            // Deterministic local tool call synthesis when tools are required or matched by name.
            let chosen_tool: Option<&ToolDefinition> = match options.tool_choice.as_ref() {
                Some(ToolChoice::None) => None,
                Some(ToolChoice::Tool { name }) => options.tools.iter().find(|t| t.name == *name),
                Some(ToolChoice::Required) => options.tools.first(),
                Some(ToolChoice::Auto) | None => options
                    .tools
                    .iter()
                    .find(|t| last_msg.contains(t.name.as_str())),
            };

            if let Some(tool) = chosen_tool {
                let args = synthesize_args_from_schema(&tool.parameters, last_msg);
                let raw_arguments =
                    serde_json::to_string(&args).unwrap_or_else(|_| "{}".to_owned());
                let call = ToolCall {
                    id: format!("call_local_{}", request.request_id.get()),
                    name: tool.name.clone(),
                    arguments: args,
                    raw_arguments: raw_arguments.clone(),
                };
                let completion_tokens = ((raw_arguments.len() as u64).saturating_add(3) / 4).max(1);
                let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
                return Ok(ProviderCompletion {
                    response: ChatResponse {
                        provider: target.provider.clone(),
                        model: target.model.clone(),
                        content: String::new(),
                        usage: TokenUsage {
                            prompt_tokens,
                            completion_tokens,
                            cached_tokens: 0,
                        },
                        latency_us,
                    },
                    tool_calls: vec![call],
                    finish_reason: "tool_calls".to_owned(),
                    usage_measured: true,
                });
            }

            let content = match options.response_format.as_ref() {
                Some(ResponseFormat::JsonObject) => serde_json::json!({
                    "provider": prefix,
                    "model": target.model.as_str(),
                    "reply": last_msg,
                })
                .to_string(),
                Some(ResponseFormat::JsonSchema { schema, .. }) => {
                    synthesize_args_from_schema(schema, last_msg).to_string()
                }
                _ => format!("[{}:{}] {}", prefix, target.model.as_str(), last_msg),
            };
            let completion_tokens = ((content.len() as u64).saturating_add(3) / 4).max(1);
            let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
            Ok(ProviderCompletion {
                response: ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content,
                    usage: TokenUsage {
                        prompt_tokens,
                        completion_tokens,
                        cached_tokens: 0,
                    },
                    latency_us,
                },
                tool_calls: Vec::new(),
                finish_reason: "stop".to_owned(),
                usage_measured: true,
            })
        })
    }

    fn complete_streaming<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        options: &'a CompletionOptions,
        delta_tx: mpsc::Sender<StreamDelta>,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            let comp = self.complete_with_options(target, request, options).await?;
            if !comp.response.content.is_empty() {
                for piece in comp.response.content.split_inclusive(' ') {
                    if delta_tx
                        .send(StreamDelta::Text(piece.to_owned()))
                        .await
                        .is_err()
                    {
                        break;
                    }
                }
            }
            for call in &comp.tool_calls {
                let _ = delta_tx.send(StreamDelta::ToolCall(call.clone())).await;
            }
            Ok(comp)
        })
    }
}

fn synthesize_args_from_schema(schema: &serde_json::Value, prompt: &str) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    if let Some(props) = schema
        .get("properties")
        .and_then(serde_json::Value::as_object)
    {
        for (k, prop) in props {
            let val = match prop.get("type").and_then(serde_json::Value::as_str) {
                Some("integer") => serde_json::json!(1),
                Some("number") => serde_json::json!(1.0),
                Some("boolean") => serde_json::json!(true),
                Some("array") => serde_json::json!([]),
                Some("object") => serde_json::json!({}),
                _ => serde_json::Value::String(prompt.chars().take(64).collect()),
            };
            map.insert(k.clone(), val);
        }
    }
    if map.is_empty() {
        map.insert(
            "input".to_owned(),
            serde_json::Value::String(prompt.chars().take(64).collect()),
        );
    }
    serde_json::Value::Object(map)
}
