//! Pluggable RLVR verifier hooks producing deterministic [`loup::VerifierSignal`]s.

use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};

/// Boxed future alias for object-safe [`RlvrVerifier`] hooks.
pub type VerifierFuture<'a> = Pin<Box<dyn Future<Output = VerifierSignal> + Send + 'a>>;

/// Pluggable RLVR verifier evaluating a routed `(request, response)` pair.
pub trait RlvrVerifier: Send + Sync {
    /// Validated verifier name exposed in episode records and API selection.
    fn id(&self) -> &ValidatedName;

    /// Evaluates `(request, response)` and emits a deterministic [`VerifierSignal`].
    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a>;
}

/// Registry of named RLVR verifiers executed in canonical deterministic order.
#[derive(Clone, Default)]
pub struct VerifierRegistry {
    verifiers: BTreeMap<ValidatedName, Arc<dyn RlvrVerifier>>,
}

impl VerifierRegistry {
    /// Creates an empty verifier registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a verifier under its [`RlvrVerifier::id`].
    pub fn register(&mut self, verifier: Arc<dyn RlvrVerifier>) {
        self.verifiers.insert(verifier.id().clone(), verifier);
    }

    /// Resolves the canonical ordered list of verifier IDs that will execute for `selected`.
    pub fn resolved_ids(&self, selected: &[ValidatedName]) -> Vec<ValidatedName> {
        if selected.is_empty() {
            self.verifiers.keys().cloned().collect()
        } else {
            selected.to_vec()
        }
    }

    /// Runs a single named verifier (failing closed if unregistered).
    pub async fn run_one(
        &self,
        id: &ValidatedName,
        request: &ChatRequest,
        response: &ChatResponse,
    ) -> VerifierSignal {
        if let Some(verifier) = self.verifiers.get(id) {
            verifier.verify(request, response).await
        } else {
            VerifierSignal::new(id.clone(), false, -10_000, 1, "verifier not registered")
        }
    }

    /// Runs either the explicitly requested verifier IDs (if non-empty) or all registered verifiers.
    pub async fn run_selected(
        &self,
        selected: &[ValidatedName],
        request: &ChatRequest,
        response: &ChatResponse,
    ) -> Vec<VerifierSignal> {
        let mut signals = Vec::new();
        if selected.is_empty() {
            for verifier in self.verifiers.values() {
                signals.push(verifier.verify(request, response).await);
            }
        } else {
            for id in selected {
                if let Some(verifier) = self.verifiers.get(id) {
                    signals.push(verifier.verify(request, response).await);
                } else {
                    signals.push(VerifierSignal::new(
                        id.clone(),
                        false,
                        -10_000,
                        1,
                        "verifier not registered",
                    ));
                }
            }
        }
        signals
    }
}

/// Built-in deterministic verifier checking that the model produced a non-empty bounded reply.
#[derive(Clone, Debug)]
pub struct NonEmptyResponseVerifier {
    id: ValidatedName,
    min_chars: usize,
}

impl NonEmptyResponseVerifier {
    /// Creates a non-empty response verifier requiring at least `min_chars` non-whitespace chars.
    pub fn new(min_chars: usize) -> Self {
        Self {
            id: ValidatedName::new("non-empty-response").expect("constant valid name"),
            min_chars,
        }
    }
}

impl RlvrVerifier for NonEmptyResponseVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let min_chars = self.min_chars;
        Box::pin(async move {
            let non_ws_chars = response
                .content
                .chars()
                .filter(|c| !c.is_whitespace())
                .count();
            if non_ws_chars >= min_chars {
                VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    1,
                    format!("non-whitespace chars {non_ws_chars} >= {min_chars}"),
                )
            } else {
                VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    1,
                    format!("non-whitespace chars {non_ws_chars} < {min_chars}"),
                )
            }
        })
    }
}

/// Built-in deterministic substring-contract verifier useful for RLVR smoke tests and structured outputs.
#[derive(Clone, Debug)]
pub struct ContainsTokenVerifier {
    id: ValidatedName,
    required_substring: String,
}

impl ContainsTokenVerifier {
    /// Creates a verifier requiring `response.content` to contain `required_substring`.
    pub fn new(id: ValidatedName, required_substring: impl Into<String>) -> Self {
        Self {
            id,
            required_substring: required_substring.into(),
        }
    }
}

impl RlvrVerifier for ContainsTokenVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let needle = self.required_substring.clone();
        Box::pin(async move {
            if response.content.contains(&needle) {
                VerifierSignal::new(id, true, 10_000, 1, format!("matched {needle:?}"))
            } else {
                VerifierSignal::new(id, false, -5_000, 1, format!("missing {needle:?}"))
            }
        })
    }
}

/// Deterministic RLVR verifier validating that the response is a JSON object containing
/// every required top-level key (partial credit proportional to matched keys).
#[derive(Clone, Debug)]
pub struct JsonObjectKeysVerifier {
    id: ValidatedName,
    required_keys: Vec<String>,
}

impl JsonObjectKeysVerifier {
    /// Creates a structured JSON-object verifier checking for `required_keys`.
    pub fn new(id: ValidatedName, required_keys: Vec<String>) -> Self {
        Self { id, required_keys }
    }
}

impl RlvrVerifier for JsonObjectKeysVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let required = self.required_keys.clone();
        Box::pin(async move {
            let Ok(value) = serde_json::from_str::<serde_json::Value>(response.content.trim())
            else {
                return VerifierSignal::new(id, false, -10_000, 2, "response is not valid JSON");
            };
            let Some(obj) = value.as_object() else {
                return VerifierSignal::new(id, false, -8_000, 2, "JSON root is not an object");
            };
            if required.is_empty() {
                return VerifierSignal::new(id, true, 10_000, 2, "valid JSON object");
            }
            let missing: Vec<&str> = required
                .iter()
                .filter(|k| !obj.contains_key(k.as_str()))
                .map(String::as_str)
                .collect();
            if missing.is_empty() {
                VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    2,
                    format!("matched all {} required keys", required.len()),
                )
            } else {
                let matched = required.len() - missing.len();
                let score_bps =
                    ((matched as i64 * 10_000) / (required.len() as i64)) as i32 - 5_000;
                VerifierSignal::new(
                    id,
                    false,
                    score_bps,
                    2,
                    format!("missing keys: {}", missing.join(", ")),
                )
            }
        })
    }
}
