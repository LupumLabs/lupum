//! Declarative per-request inline RLVR verifiers and composable [`VerifyRule`] DSL.

use std::sync::Arc;

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};

use super::{JsonObjectKeysVerifier, RlvrVerifier, VerifierFuture, extract_json_object};

/// Declarative per-request inline RLVR verifier compiled and metered alongside registered verifiers.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum InlineVerifierSpec {
    /// Checks reply has at least `min_chars` non-whitespace characters.
    NonEmpty {
        /// Optional custom verifier ID (defaults to `inline-non-empty-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Minimum non-whitespace character count (`>= 1`).
        #[serde(default = "default_inline_min_chars")]
        min_chars: usize,
    },
    /// Checks reply has at most `max_chars` characters.
    MaxChars {
        /// Optional custom verifier ID (defaults to `inline-max-chars-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Maximum allowed character count (`>= 1`).
        max_chars: usize,
    },
    /// Checks reply contains `substring` (optionally case-insensitive).
    Contains {
        /// Optional custom verifier ID (defaults to `inline-contains-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Required non-empty substring.
        substring: String,
        /// Whether matching is case-sensitive (defaults to `true`).
        #[serde(default = "default_inline_true")]
        case_sensitive: bool,
    },
    /// Checks reply does NOT contain `substring` (optionally case-insensitive).
    NotContains {
        /// Optional custom verifier ID (defaults to `inline-not-contains-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Forbidden non-empty substring.
        substring: String,
        /// Whether matching is case-sensitive (defaults to `false`).
        #[serde(default)]
        case_sensitive: bool,
    },
    /// Checks reply parses as a JSON object containing every key in `required_keys`.
    JsonObjectKeys {
        /// Optional custom verifier ID (defaults to `inline-json-keys-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Required top-level JSON object keys.
        required_keys: Vec<String>,
    },
    /// Checks reply character count falls within `[min_chars, max_chars]`.
    LengthBounds {
        /// Optional custom verifier ID (defaults to `inline-length-bounds-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Minimum non-whitespace or total character count (defaults to `1`).
        #[serde(default = "default_inline_min_chars")]
        min_chars: usize,
        /// Optional maximum total character count (`>= min_chars` when set).
        #[serde(default)]
        max_chars: Option<usize>,
    },
    /// Checks reply parses as a JSON object whose top-level `key` (or RFC 6901 JSON pointer
    /// starting with `'/'`) equals `expected`.
    JsonFieldEquals {
        /// Optional custom verifier ID (defaults to `inline-json-field-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Top-level JSON object key or RFC 6901 JSON pointer (e.g. `"/status"` or `"status"`).
        #[serde(alias = "pointer")]
        key: String,
        /// Expected JSON value for `key`.
        expected: serde_json::Value,
    },
    /// Checks reply with `wolfgang` security scanning for leaked secrets, prompt injection, or exploits.
    WolfgangClean {
        /// Optional custom verifier ID (defaults to `inline-wolfgang-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Also flag email addresses as sensitive leaks.
        #[serde(default)]
        mask_emails: bool,
    },
    /// Checks that the model emitted a structured tool call matching `tool_name` with every
    /// argument key in `required_args` present (partial credit proportional to matched args).
    ToolCallMatches {
        /// Optional custom verifier ID (defaults to `inline-tool-call-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Required tool/function name.
        tool_name: String,
        /// Required top-level keys inside the tool call's JSON arguments object.
        #[serde(default)]
        required_args: Vec<String>,
    },
    /// Logical conjunction: passes iff every child rule passes (mean score across children).
    All {
        /// Optional custom verifier ID (defaults to `inline-all-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Child inline verifier rules (`1..=16`).
        rules: Vec<InlineVerifierSpec>,
    },
    /// Logical disjunction: passes iff at least one child rule passes (max score across children).
    Any {
        /// Optional custom verifier ID (defaults to `inline-any-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Child inline verifier rules (`1..=16`).
        rules: Vec<InlineVerifierSpec>,
    },
    /// Logical negation: passes iff `rule` fails (negated score).
    Not {
        /// Optional custom verifier ID (defaults to `inline-not-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Child rule to invert.
        rule: Box<InlineVerifierSpec>,
    },
    /// Weighted reward aggregation: computes exact integer weighted average of child `score_bps`
    /// and passes iff `weighted_score >= min_score_bps`.
    Weighted {
        /// Optional custom verifier ID (defaults to `inline-weighted-<idx>`).
        #[serde(default)]
        id: Option<String>,
        /// Minimum weighted basis-point score (`-10_000..=10_000`) required to pass (default `5_000`).
        #[serde(default = "default_weighted_min_score_bps")]
        min_score_bps: i32,
        /// Weighted child rules (`1..=16`, each weight `>= 1`).
        rules: Vec<WeightedVerifierRule>,
    },
}

/// One weighted child entry inside [`InlineVerifierSpec::Weighted`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WeightedVerifierRule {
    /// Positive integer weight (`1..=1_000`, default `1`).
    #[serde(default = "default_rule_weight")]
    pub weight: u32,
    /// Inline verifier rule evaluated for this weighted term.
    pub rule: InlineVerifierSpec,
}

/// Unified RLVR verification rule accepting either a registered verifier ID string
/// (e.g. `"wolfgang-security"`) or a composable [`InlineVerifierSpec`] object.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(untagged)]
pub enum VerifyRule {
    /// Name of a registered default or opt-in verifier in the gateway's [`super::VerifierRegistry`].
    Registered(String),
    /// Ad-hoc or composite inline verifier rule compiled on the fly.
    Inline(InlineVerifierSpec),
}

/// Splits a unified [`VerifyRule`] list into `(registered_ids, inline_specs)`.
pub fn split_verify_rules(
    rules: Vec<VerifyRule>,
) -> Result<(Vec<ValidatedName>, Vec<InlineVerifierSpec>), String> {
    let mut registered = Vec::new();
    let mut inline = Vec::new();
    for rule in rules {
        match rule {
            VerifyRule::Registered(id) => {
                registered
                    .push(ValidatedName::new(id).map_err(|e| format!("invalid verifier id: {e}"))?);
            }
            VerifyRule::Inline(spec) => inline.push(spec),
        }
    }
    Ok((registered, inline))
}

/// Parses a JSON array of [`VerifyRule`] items directly into `(registered_ids, inline_specs)`.
pub fn parse_verify_rules_json(
    raw_json: &str,
) -> Result<(Vec<ValidatedName>, Vec<InlineVerifierSpec>), String> {
    let rules: Vec<VerifyRule> =
        serde_json::from_str(raw_json).map_err(|e| format!("invalid verify rules JSON: {e}"))?;
    split_verify_rules(rules)
}

/// Maximum nesting depth allowed for composite `all`/`any`/`not`/`weighted` inline verifiers.
pub const MAX_VERIFIER_NESTING_DEPTH: usize = 4;

/// Maximum child rules allowed inside one composite `all`/`any`/`weighted` inline verifier.
pub const MAX_VERIFIER_CHILDREN: usize = 16;

const fn default_weighted_min_score_bps() -> i32 {
    5_000
}

const fn default_rule_weight() -> u32 {
    1
}

const fn default_inline_min_chars() -> usize {
    1
}

const fn default_inline_true() -> bool {
    true
}

/// Supported inline verifier kind identifiers advertised by `GET /v1/verifiers`.
pub const INLINE_VERIFIER_KINDS: &[&str] = &[
    "non_empty",
    "max_chars",
    "length_bounds",
    "contains",
    "not_contains",
    "json_object_keys",
    "json_field_equals",
    "wolfgang_clean",
    "tool_call_matches",
    "all",
    "any",
    "not",
    "weighted",
];

impl InlineVerifierSpec {
    /// Validates and compiles this inline specification into a deterministic [`RlvrVerifier`].
    pub fn compile(&self, index: usize) -> Result<Arc<dyn RlvrVerifier>, String> {
        self.compile_with_depth(index, 0)
    }

    fn compile_with_depth(
        &self,
        index: usize,
        depth: usize,
    ) -> Result<Arc<dyn RlvrVerifier>, String> {
        if depth > MAX_VERIFIER_NESTING_DEPTH {
            return Err(format!(
                "inline verifier nesting depth exceeds maximum ({MAX_VERIFIER_NESTING_DEPTH})"
            ));
        }
        let ordinal = index.saturating_add(1);
        match self {
            Self::NonEmpty { id, min_chars } => {
                if *min_chars == 0 {
                    return Err("inline non_empty verifier requires min_chars >= 1".to_owned());
                }
                let vid = resolve_inline_id(id.as_deref(), "non-empty", ordinal)?;
                Ok(Arc::new(CustomNonEmptyVerifier {
                    id: vid,
                    min_chars: *min_chars,
                }))
            }
            Self::MaxChars { id, max_chars } => {
                if *max_chars == 0 {
                    return Err("inline max_chars verifier requires max_chars >= 1".to_owned());
                }
                let vid = resolve_inline_id(id.as_deref(), "max-chars", ordinal)?;
                Ok(Arc::new(MaxCharsVerifier {
                    id: vid,
                    max_chars: *max_chars,
                }))
            }
            Self::LengthBounds {
                id,
                min_chars,
                max_chars,
            } => {
                if let Some(max_c) = *max_chars
                    && max_c < *min_chars
                {
                    return Err(format!(
                        "inline length_bounds verifier requires max_chars ({max_c}) >= min_chars ({min_chars})"
                    ));
                }
                let vid = resolve_inline_id(id.as_deref(), "length-bounds", ordinal)?;
                Ok(Arc::new(LengthBoundsVerifier {
                    id: vid,
                    min_chars: *min_chars,
                    max_chars: *max_chars,
                }))
            }
            Self::Contains {
                id,
                substring,
                case_sensitive,
            } => {
                if substring.is_empty() {
                    return Err("inline contains verifier requires non-empty substring".to_owned());
                }
                let vid = resolve_inline_id(id.as_deref(), "contains", ordinal)?;
                Ok(Arc::new(SubstringVerifier {
                    id: vid,
                    needle: substring.clone(),
                    case_sensitive: *case_sensitive,
                    invert: false,
                }))
            }
            Self::NotContains {
                id,
                substring,
                case_sensitive,
            } => {
                if substring.is_empty() {
                    return Err(
                        "inline not_contains verifier requires non-empty substring".to_owned()
                    );
                }
                let vid = resolve_inline_id(id.as_deref(), "not-contains", ordinal)?;
                Ok(Arc::new(SubstringVerifier {
                    id: vid,
                    needle: substring.clone(),
                    case_sensitive: *case_sensitive,
                    invert: true,
                }))
            }
            Self::JsonObjectKeys { id, required_keys } => {
                let vid = resolve_inline_id(id.as_deref(), "json-keys", ordinal)?;
                Ok(Arc::new(JsonObjectKeysVerifier::new(
                    vid,
                    required_keys.clone(),
                )))
            }
            Self::JsonFieldEquals { id, key, expected } => {
                if key.is_empty() {
                    return Err(
                        "inline json_field_equals verifier requires non-empty key".to_owned()
                    );
                }
                let vid = resolve_inline_id(id.as_deref(), "json-field", ordinal)?;
                Ok(Arc::new(JsonFieldEqualsVerifier {
                    id: vid,
                    key: key.clone(),
                    expected: expected.clone(),
                }))
            }
            Self::WolfgangClean { id, mask_emails } => {
                let vid = resolve_inline_id(id.as_deref(), "wolfgang", ordinal)?;
                let mut cfg = crate::wolfgang::WolfgangConfig::strict_preset();
                cfg.mask_emails = *mask_emails;
                cfg.mask_responses = false;
                let verifier = crate::wolfgang::WolfgangSecurityVerifier::new(vid, cfg)
                    .map_err(|e| e.to_string())?;
                Ok(Arc::new(verifier))
            }
            Self::ToolCallMatches {
                id,
                tool_name,
                required_args,
            } => {
                if tool_name.trim().is_empty() {
                    return Err(
                        "inline tool_call_matches verifier requires non-empty tool_name".to_owned(),
                    );
                }
                let vid = resolve_inline_id(id.as_deref(), "tool-call", ordinal)?;
                Ok(Arc::new(ToolCallMatchesVerifier {
                    id: vid,
                    tool_name: tool_name.trim().to_owned(),
                    required_args: required_args.clone(),
                }))
            }
            Self::All { id, rules } => {
                if rules.is_empty() || rules.len() > MAX_VERIFIER_CHILDREN {
                    return Err(format!(
                        "inline all verifier requires 1..={MAX_VERIFIER_CHILDREN} child rules"
                    ));
                }
                let vid = resolve_inline_id(id.as_deref(), "all", ordinal)?;
                let mut compiled = Vec::with_capacity(rules.len());
                for (i, r) in rules.iter().enumerate() {
                    compiled.push(r.compile_with_depth(i, depth + 1)?);
                }
                Ok(Arc::new(CompositeAllVerifier {
                    id: vid,
                    children: compiled,
                }))
            }
            Self::Any { id, rules } => {
                if rules.is_empty() || rules.len() > MAX_VERIFIER_CHILDREN {
                    return Err(format!(
                        "inline any verifier requires 1..={MAX_VERIFIER_CHILDREN} child rules"
                    ));
                }
                let vid = resolve_inline_id(id.as_deref(), "any", ordinal)?;
                let mut compiled = Vec::with_capacity(rules.len());
                for (i, r) in rules.iter().enumerate() {
                    compiled.push(r.compile_with_depth(i, depth + 1)?);
                }
                Ok(Arc::new(CompositeAnyVerifier {
                    id: vid,
                    children: compiled,
                }))
            }
            Self::Not { id, rule } => {
                let vid = resolve_inline_id(id.as_deref(), "not", ordinal)?;
                let child = rule.compile_with_depth(0, depth + 1)?;
                Ok(Arc::new(CompositeNotVerifier { id: vid, child }))
            }
            Self::Weighted {
                id,
                min_score_bps,
                rules,
            } => {
                if !(-10_000..=10_000).contains(min_score_bps) {
                    return Err(
                        "inline weighted verifier requires min_score_bps in -10000..=10000"
                            .to_owned(),
                    );
                }
                if rules.is_empty() || rules.len() > MAX_VERIFIER_CHILDREN {
                    return Err(format!(
                        "inline weighted verifier requires 1..={MAX_VERIFIER_CHILDREN} child rules"
                    ));
                }
                let vid = resolve_inline_id(id.as_deref(), "weighted", ordinal)?;
                let mut compiled = Vec::with_capacity(rules.len());
                for (i, entry) in rules.iter().enumerate() {
                    if entry.weight == 0 || entry.weight > 1_000 {
                        return Err("inline weighted rule requires weight in 1..=1000".to_owned());
                    }
                    compiled.push((entry.weight, entry.rule.compile_with_depth(i, depth + 1)?));
                }
                Ok(Arc::new(CompositeWeightedVerifier {
                    id: vid,
                    min_score_bps: *min_score_bps,
                    children: compiled,
                }))
            }
        }
    }
}

fn resolve_inline_id(
    custom: Option<&str>,
    kind_slug: &str,
    ordinal: usize,
) -> Result<ValidatedName, String> {
    let raw = match custom {
        Some(name) => name.to_owned(),
        None => format!("inline-{kind_slug}-{ordinal}"),
    };
    ValidatedName::new(raw).map_err(|e| format!("invalid inline verifier id: {e}"))
}

#[derive(Clone, Debug)]
struct CustomNonEmptyVerifier {
    id: ValidatedName,
    min_chars: usize,
}

impl RlvrVerifier for CustomNonEmptyVerifier {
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

/// Deterministic verifier enforcing a maximum character length on model output.
#[derive(Clone, Debug)]
struct MaxCharsVerifier {
    id: ValidatedName,
    max_chars: usize,
}

impl RlvrVerifier for MaxCharsVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let max_chars = self.max_chars;
        Box::pin(async move {
            let len = response.content.chars().count();
            if len <= max_chars {
                VerifierSignal::new(id, true, 10_000, 1, format!("chars {len} <= {max_chars}"))
            } else {
                VerifierSignal::new(id, false, -7_500, 1, format!("chars {len} > {max_chars}"))
            }
        })
    }
}

#[derive(Clone, Debug)]
struct LengthBoundsVerifier {
    id: ValidatedName,
    min_chars: usize,
    max_chars: Option<usize>,
}

impl RlvrVerifier for LengthBoundsVerifier {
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
        let max_chars = self.max_chars;
        Box::pin(async move {
            let len = response.content.chars().count();
            if len < min_chars {
                VerifierSignal::new(id, false, -7_500, 1, format!("chars {len} < {min_chars}"))
            } else if let Some(max_c) = max_chars
                && len > max_c
            {
                VerifierSignal::new(id, false, -7_500, 1, format!("chars {len} > {max_c}"))
            } else {
                VerifierSignal::new(id, true, 10_000, 1, format!("chars {len} within bounds"))
            }
        })
    }
}

struct CompositeAllVerifier {
    id: ValidatedName,
    children: Vec<Arc<dyn RlvrVerifier>>,
}

impl RlvrVerifier for CompositeAllVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let children = self.children.clone();
        Box::pin(async move {
            let mut all_passed = true;
            let mut passed_count = 0usize;
            let mut score_sum: i64 = 0;
            let mut cost_sum: u64 = 1;
            for child in &children {
                let sig = child.verify(request, response).await;
                if sig.passed {
                    passed_count += 1;
                } else {
                    all_passed = false;
                }
                score_sum += i64::from(sig.score_bps());
                cost_sum = cost_sum.saturating_add(sig.cost_work);
            }
            let mean_score =
                (score_sum / children.len().max(1) as i64).clamp(-10_000, 10_000) as i32;
            VerifierSignal::new(
                id,
                all_passed,
                mean_score,
                cost_sum,
                format!("all({passed_count}/{} passed)", children.len()),
            )
        })
    }
}

struct CompositeAnyVerifier {
    id: ValidatedName,
    children: Vec<Arc<dyn RlvrVerifier>>,
}

impl RlvrVerifier for CompositeAnyVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let children = self.children.clone();
        Box::pin(async move {
            let mut any_passed = false;
            let mut passed_count = 0usize;
            let mut best_score = i32::MIN;
            let mut cost_sum: u64 = 1;
            for child in &children {
                let sig = child.verify(request, response).await;
                if sig.passed {
                    any_passed = true;
                    passed_count += 1;
                }
                best_score = best_score.max(sig.score_bps());
                cost_sum = cost_sum.saturating_add(sig.cost_work);
            }
            let final_score = if best_score == i32::MIN {
                -10_000
            } else {
                best_score.clamp(-10_000, 10_000)
            };
            VerifierSignal::new(
                id,
                any_passed,
                final_score,
                cost_sum,
                format!("any({passed_count}/{} passed)", children.len()),
            )
        })
    }
}

struct CompositeNotVerifier {
    id: ValidatedName,
    child: Arc<dyn RlvrVerifier>,
}

impl RlvrVerifier for CompositeNotVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let child = Arc::clone(&self.child);
        Box::pin(async move {
            let sig = child.verify(request, response).await;
            let passed = !sig.passed;
            let score = (-sig.score_bps()).clamp(-10_000, 10_000);
            VerifierSignal::new(
                id,
                passed,
                score,
                sig.cost_work.saturating_add(1),
                format!("not({}: {})", sig.verifier_id, sig.detail),
            )
        })
    }
}

struct CompositeWeightedVerifier {
    id: ValidatedName,
    min_score_bps: i32,
    children: Vec<(u32, Arc<dyn RlvrVerifier>)>,
}

impl RlvrVerifier for CompositeWeightedVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let min_score_bps = self.min_score_bps;
        let children = self.children.clone();
        Box::pin(async move {
            let mut weighted_sum: i128 = 0;
            let mut weight_total: i128 = 0;
            let mut cost_sum: u64 = 1;
            for (weight, child) in &children {
                let sig = child.verify(request, response).await;
                weighted_sum += i128::from(*weight) * i128::from(sig.score_bps());
                weight_total += i128::from(*weight);
                cost_sum = cost_sum.saturating_add(sig.cost_work);
            }
            let score = if weight_total > 0 {
                (weighted_sum / weight_total).clamp(-10_000, 10_000) as i32
            } else {
                -10_000
            };
            let passed = score >= min_score_bps;
            VerifierSignal::new(
                id,
                passed,
                score,
                cost_sum,
                format!("weighted(score={score}bps, threshold={min_score_bps}bps)"),
            )
        })
    }
}

#[derive(Clone, Debug)]
struct SubstringVerifier {
    id: ValidatedName,
    needle: String,
    case_sensitive: bool,
    invert: bool,
}

impl RlvrVerifier for SubstringVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let needle = self.needle.clone();
        let case_sensitive = self.case_sensitive;
        let invert = self.invert;
        Box::pin(async move {
            let found = if case_sensitive {
                response.content.contains(&needle)
            } else {
                response
                    .content
                    .to_lowercase()
                    .contains(&needle.to_lowercase())
            };
            let passed = if invert { !found } else { found };
            if passed {
                let detail = if invert {
                    format!("absent forbidden {needle:?}")
                } else {
                    format!("matched {needle:?}")
                };
                VerifierSignal::new(id, true, 10_000, 1, detail)
            } else {
                let detail = if invert {
                    format!("contained forbidden {needle:?}")
                } else {
                    format!("missing {needle:?}")
                };
                VerifierSignal::new(id, false, -5_000, 1, detail)
            }
        })
    }
}

#[derive(Clone, Debug)]
struct JsonFieldEqualsVerifier {
    id: ValidatedName,
    key: String,
    expected: serde_json::Value,
}

impl RlvrVerifier for JsonFieldEqualsVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let key = self.key.clone();
        let expected = self.expected.clone();
        Box::pin(async move {
            let Some(json_str) = extract_json_object(&response.content) else {
                return VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    2,
                    "response contains no JSON object",
                );
            };
            let Ok(value) = serde_json::from_str::<serde_json::Value>(json_str) else {
                return VerifierSignal::new(id, false, -10_000, 2, "response is not valid JSON");
            };
            let actual = if key.starts_with('/') {
                value.pointer(&key)
            } else {
                let Some(obj) = value.as_object() else {
                    return VerifierSignal::new(id, false, -8_000, 2, "JSON root is not an object");
                };
                obj.get(&key)
            };
            match actual {
                Some(actual) if actual == &expected => VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    2,
                    format!("field {key:?} matched expected value"),
                ),
                Some(_) => VerifierSignal::new(
                    id,
                    false,
                    -4_000,
                    2,
                    format!("field {key:?} did not match expected value"),
                ),
                None => {
                    VerifierSignal::new(id, false, -6_000, 2, format!("missing JSON field {key:?}"))
                }
            }
        })
    }
}

#[derive(Clone, Debug)]
struct ToolCallMatchesVerifier {
    id: ValidatedName,
    tool_name: String,
    required_args: Vec<String>,
}

impl RlvrVerifier for ToolCallMatchesVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let tool_name = self.tool_name.clone();
        let required_args = self.required_args.clone();
        Box::pin(async move {
            let Some(json_str) = extract_json_object(&response.content) else {
                return VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    2,
                    "response contains no tool calls",
                );
            };
            let Ok(value) = serde_json::from_str::<serde_json::Value>(json_str) else {
                return VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    2,
                    "invalid tool call JSON envelope",
                );
            };
            let Some(calls) = value
                .get("tool_calls")
                .and_then(serde_json::Value::as_array)
            else {
                return VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    2,
                    "response did not emit any tool_calls",
                );
            };
            let Some(matched) = calls.iter().find(|c| {
                c.get("name").and_then(serde_json::Value::as_str) == Some(tool_name.as_str())
            }) else {
                return VerifierSignal::new(
                    id,
                    false,
                    -7_500,
                    2,
                    format!("expected tool call `{tool_name}` was not invoked"),
                );
            };
            if required_args.is_empty() {
                return VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    2,
                    format!("invoked tool `{tool_name}`"),
                );
            }
            let Some(args_obj) = matched
                .get("arguments")
                .and_then(serde_json::Value::as_object)
            else {
                return VerifierSignal::new(
                    id,
                    false,
                    -5_000,
                    2,
                    format!("tool `{tool_name}` arguments is not a JSON object"),
                );
            };
            let missing: Vec<&str> = required_args
                .iter()
                .filter(|k| !args_obj.contains_key(k.as_str()))
                .map(String::as_str)
                .collect();
            if missing.is_empty() {
                VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    2,
                    format!(
                        "invoked `{tool_name}` with all {} required args",
                        required_args.len()
                    ),
                )
            } else {
                let present = required_args.len() - missing.len();
                let score_bps =
                    ((present as i64 * 10_000) / (required_args.len() as i64)) as i32 - 5_000;
                VerifierSignal::new(
                    id,
                    false,
                    score_bps,
                    2,
                    format!("tool `{tool_name}` missing args: {}", missing.join(", ")),
                )
            }
        })
    }
}
