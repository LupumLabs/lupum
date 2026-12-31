//! Pluggable RLVR verifier hooks producing deterministic [`loup::VerifierSignal`]s.

use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};

mod external;
mod inline;
mod physics;

pub use external::{
    CargoVerifier, CargoVerifierConfig, CargoVerifyMode, LeanProofVerifier, LeanVerifierConfig,
    extract_lean_source, find_forbidden_lean_command, find_forbidden_lean_token,
    parse_libtest_counts,
};
pub use inline::{
    INLINE_VERIFIER_KINDS, InlineVerifierSpec, MAX_VERIFIER_CHILDREN, MAX_VERIFIER_NESTING_DEPTH,
    VerifyRule, WeightedVerifierRule, parse_verify_rules_json, split_verify_rules,
};
pub use physics::{
    MarcellusPhysicsConfig, MarcellusPhysicsReceipt, MarcellusPhysicsVerifier,
    PhysicsReceiptBounds, PhysicsSolverKind,
};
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
    opt_in_verifiers: BTreeMap<ValidatedName, Arc<dyn RlvrVerifier>>,
}

impl VerifierRegistry {
    /// Creates an empty verifier registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a default verifier under its [`RlvrVerifier::id`].
    pub fn register(&mut self, verifier: Arc<dyn RlvrVerifier>) {
        self.verifiers.insert(verifier.id().clone(), verifier);
    }

    /// Registers an opt-in verifier executed only when explicitly named in `selected`.
    pub fn register_opt_in(&mut self, verifier: Arc<dyn RlvrVerifier>) {
        self.opt_in_verifiers
            .insert(verifier.id().clone(), verifier);
    }

    fn get(&self, id: &ValidatedName) -> Option<&Arc<dyn RlvrVerifier>> {
        self.verifiers
            .get(id)
            .or_else(|| self.opt_in_verifiers.get(id))
    }

    /// Resolves the canonical ordered list of verifier IDs that will execute for `selected`.
    pub fn resolved_ids(&self, selected: &[ValidatedName]) -> Vec<ValidatedName> {
        if selected.is_empty() {
            self.verifiers.keys().cloned().collect()
        } else {
            selected.to_vec()
        }
    }

    /// Returns all default-enabled verifier IDs in canonical sorted order.
    pub fn default_ids(&self) -> Vec<ValidatedName> {
        self.verifiers.keys().cloned().collect()
    }

    /// Returns all opt-in verifier IDs in canonical sorted order.
    pub fn opt_in_ids(&self) -> Vec<ValidatedName> {
        self.opt_in_verifiers.keys().cloned().collect()
    }

    /// Returns descriptors for every registered default and opt-in verifier.
    pub fn list_descriptors(&self) -> Vec<VerifierDescriptor> {
        let mut out = Vec::with_capacity(self.verifiers.len() + self.opt_in_verifiers.len());
        for id in self.verifiers.keys() {
            out.push(VerifierDescriptor {
                id: id.as_str().to_owned(),
                default_enabled: true,
            });
        }
        for id in self.opt_in_verifiers.keys() {
            if !self.verifiers.contains_key(id) {
                out.push(VerifierDescriptor {
                    id: id.as_str().to_owned(),
                    default_enabled: false,
                });
            }
        }
        out
    }

    /// Runs a single named verifier (failing closed if unregistered).
    pub async fn run_one(
        &self,
        id: &ValidatedName,
        request: &ChatRequest,
        response: &ChatResponse,
    ) -> VerifierSignal {
        if let Some(verifier) = self.get(id) {
            verifier.verify(request, response).await
        } else {
            VerifierSignal::new(id.clone(), false, -10_000, 1, "verifier not registered")
        }
    }

    /// Runs either the explicitly requested verifier IDs (if non-empty) or all default verifiers.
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
                if let Some(verifier) = self.get(id) {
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

/// Discovery metadata describing one verifier registered in [`VerifierRegistry`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct VerifierDescriptor {
    /// Stable validated verifier identifier.
    pub id: String,
    /// Whether this verifier runs automatically when a request leaves `verifiers` empty.
    pub default_enabled: bool,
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

/// Extracts the first JSON object from a ```` ```json ```` fenced block or balanced `{ ... }` span.
pub fn extract_json_object(content: &str) -> Option<&str> {
    if let Some(start) = content.find("```json") {
        let after = &content[start + "```json".len()..];
        if let Some(nl) = after.find('\n') {
            let body = &after[nl + 1..];
            if let Some(end) = body.find("```") {
                return Some(body[..end].trim());
            }
        }
    }
    let bytes = content.as_bytes();
    let start = content.find('{')?;
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    for (idx, &b) in bytes[start..].iter().enumerate() {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' => depth += 1,
            b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(&content[start..=start + idx]);
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::Duration;

    use loup::{ModelMessage, RequestId, Role, SessionId, TokenUsage};

    use super::*;

    fn sample_req_resp(content: &str) -> (ChatRequest, ChatResponse) {
        let req = ChatRequest {
            session: SessionId(1),
            request_id: RequestId(0),
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, "prove it")],
            max_output_tokens: 128,
            max_cost_micro_usd: None,
            routing_seed: 0,
            task_group: None,
            prompt_tokens_upper_bound: Some(16),
        };
        let resp = ChatResponse {
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("stub").unwrap(),
            content: content.to_owned(),
            usage: TokenUsage {
                prompt_tokens: 8,
                completion_tokens: 8,
                cached_tokens: 0,
            },
            latency_us: 10,
        };
        (req, resp)
    }

    #[test]
    fn lean_source_extraction_and_nested_comment_sorry_scanner() {
        let fenced = "Here is the proof:\n```lean4\ntheorem id_eq (x : Nat) : x = x := rfl\n```\n";
        assert_eq!(
            extract_lean_source(fenced),
            "theorem id_eq (x : Nat) : x = x := rfl"
        );
        assert_eq!(find_forbidden_lean_token(extract_lean_source(fenced)), None);

        // `sorry` inside line comments or nested block comments must NOT trigger false positives.
        let commented = "-- sorry\n/- outer /- sorry -/ admit -/\ntheorem ok : True := trivial\n";
        assert_eq!(find_forbidden_lean_token(commented), None);

        // What looks like the start of a comment in a string hides nothing after it.
        for source in [
            "def a := \"/-\"\n#eval f sorry\ndef b := \"-/\"",
            "def a := \"--\" #eval f sorry",
            "def a := s!\"{\"/-\"}\"\n#eval f sorry\n-- -/",
            "def a := '\"' /- \" -/ #eval f sorry",
        ] {
            assert_eq!(find_forbidden_lean_token(source), Some("sorry"), "{source}");
            assert_eq!(
                find_forbidden_lean_command(source),
                Some("#eval"),
                "{source}"
            );
        }

        // Real `sorry`, `admit`, `axiom`, and `implemented_by` outside comments are caught.
        assert_eq!(
            find_forbidden_lean_token("theorem bad : False := by sorry"),
            Some("sorry")
        );
        assert_eq!(
            find_forbidden_lean_token("axiom cheat : False"),
            Some("axiom")
        );
        assert_eq!(
            find_forbidden_lean_token("theorem incomplete : True := by admit"),
            Some("admit")
        );

        // Dangerous metaprogramming/IO/FFI directives are caught outside comments only.
        assert_eq!(
            find_forbidden_lean_command(
                "-- #eval IO.Process.spawn\n/- unsafe -/\ntheorem ok : True := trivial"
            ),
            None
        );
        assert_eq!(
            find_forbidden_lean_command("#eval IO.println \"hello\""),
            Some("#eval")
        );
        assert_eq!(
            find_forbidden_lean_command("run_cmd do return ()"),
            Some("run_cmd")
        );
        assert_eq!(
            find_forbidden_lean_command("def x := IO.Process.output"),
            Some("IO.Process")
        );
        assert_eq!(
            find_forbidden_lean_command("def y := IO.FS.readFile"),
            Some("IO.FS")
        );
        assert_eq!(
            find_forbidden_lean_command("@[extern \"c_fn\"] opaque f : Nat"),
            Some("@[extern]")
        );
        for source in [
            "@[simp /-]-/, extern \"c_fn\"] opaque f : Nat",
            "@[deprecated \"]\", extern \"c_fn\"] opaque f : Nat",
            "attribute [extern \"c_fn\"] f",
        ] {
            let found = find_forbidden_lean_command(source);
            assert_eq!(found, Some("@[extern]"), "{source}");
        }
        // Lean takes each of these for another name.
        for name in [
            "extern₁",
            "extern'",
            "extern!",
            "extern?",
            "externᵢ",
            "externé",
            "extern℘",
            "℘extern",
            "αextern",
            "f'extern",
            "Foo.extern",
            "extern.foo",
            "Foo.«extern»",
            "«extern».foo",
            "«my extern name»",
            "«my—extern—name»",
            "«é.extern λ»",
        ] {
            let source = format!("def {name} : Nat := 1");
            assert_eq!(find_forbidden_lean_command(&source), None, "{name}");
        }
        // Quoted names after punctuation hit lean_code's conservative fallback and are refused.
        assert_eq!(
            find_forbidden_lean_command(
                "def «my extern name» : Nat := 1\nexample : Nat := («my extern name»)"
            ),
            Some("@[extern]")
        );
        assert_eq!(
            find_forbidden_lean_command("unsafe def bypass : Unit := ()"),
            Some("unsafe")
        );

        // Hardened P1-1 bypass checks: sorryAx, warn.sorry, multiline/commented #eval,
        // normalized IO.Process / IO.FS / open IO, and metaprogramming/elaborator entry points.
        assert_eq!(
            find_forbidden_lean_token("theorem f : False := sorryAx False false"),
            Some("sorryAx")
        );
        assert_eq!(
            find_forbidden_lean_token(
                "set_option warn.sorry false\ntheorem f : False := sorryAx False false"
            ),
            Some("warn.sorry")
        );
        assert_eq!(
            find_forbidden_lean_token("set_option warn.sorry false\ntheorem ok : True := trivial"),
            Some("warn.sorry")
        );
        assert_eq!(
            find_forbidden_lean_token(
                "set_option weak.«warn».«sorry» false\ntheorem ok : True := trivial"
            ),
            Some("warn.sorry")
        );
        assert_eq!(
            find_forbidden_lean_token(
                "set_option warn . sorry false\ntheorem ok : True := trivial"
            ),
            Some("warn.sorry")
        );
        assert_eq!(find_forbidden_lean_command("#\neval 1 + 1"), Some("#eval"));
        assert_eq!(
            find_forbidden_lean_command("# /- c -/ eval 1"),
            Some("#eval")
        );
        assert!(find_forbidden_lean_command("open IO\ndef f := Process.output").is_some());
        assert_eq!(
            find_forbidden_lean_command("def x := IO . Process.output"),
            Some("IO.Process")
        );
        assert_eq!(
            find_forbidden_lean_command("def x := «IO».Process.output"),
            Some("IO.Process")
        );
        assert_eq!(
            find_forbidden_lean_command("def y := FS.readFile"),
            Some("IO.FS")
        );
        assert_eq!(
            find_forbidden_lean_command("elab \"x\" : command => pure ()"),
            Some("elab")
        );
        assert_eq!(
            find_forbidden_lean_command("initialize pure ()"),
            Some("initialize")
        );
        assert_eq!(
            find_forbidden_lean_command("builtin_initialize pure ()"),
            Some("builtin_initialize")
        );
        assert_eq!(
            find_forbidden_lean_command("theorem t : True := by run_tac pure ()"),
            Some("run_tac")
        );
        assert_eq!(
            find_forbidden_lean_command("@[csimp] theorem t : 1 = 1 := rfl"),
            Some("csimp")
        );
    }

    #[test]
    fn a_name_in_quotes_is_only_forbidden_if_it_is_the_word() {
        for (name, word) in [
            ("«run cmd»", None),
            ("«implemented-by»", None),
            ("«extern—lib»", None),
            ("«a.sorry»", None),
            ("«run_cmd»", Some("run_cmd")),
            ("«implemented_by»", Some("implemented_by")),
            ("«extern_lib»", Some("extern_lib")),
            ("«sorry»", Some("sorry")),
        ] {
            let source = format!("def {name} : Nat := 1");
            let command = find_forbidden_lean_command(&source);
            let found = command.or(find_forbidden_lean_token(&source));
            assert_eq!(found, word, "{name}");
        }
    }

    #[test]
    fn documentation_counts_if_the_source_names_the_option_for_it() {
        for (start, is_code) in [
            ("set_option doc.verso true", true),
            ("set_option «doc».«verso» true", true),
            ("set_option weak.doc.verso true", true),
            ("set_option «weak».«doc».«verso» true", true),
            ("def verso : Nat := 1", false),
            ("def My.doc.verso : Nat := 1", false),
            ("def My.weak.doc.verso : Nat := 1", false),
            ("def doc.versor : Nat := 1", false),
            ("def mydoc.verso : Nat := 1", false),
            ("set_option doc.verso.module true", true),
            ("def versor : Nat := 1", false),
            ("def verso' : Nat := 1", false),
        ] {
            let source = format!("{start}\n/-- No sorry. -/\ntheorem a : True := trivial");
            let found = find_forbidden_lean_token(&source);
            assert_eq!(found, is_code.then_some("sorry"), "{start}");
        }
    }

    #[test]
    fn only_a_parser_of_the_proof_itself_can_read_a_comment_as_code() {
        let parser = "syntax \"a\" : command";
        for (start, is_code) in [
            (parser.to_owned(), true),
            (format!("import B\n{parser}"), true),
            ("@[ term_parser ] def a := b".to_owned(), true),
            ("@[ «term_parser» ] def a := b".to_owned(), true),
            ("@[ simp, «term_parser» 1 ] def a := b".to_owned(), true),
            ("@[ «simp» ] def a := b".to_owned(), false),
            // By `LeanVerifierConfig`, what can be imported is trusted.
            ("import B".to_owned(), false),
        ] {
            let source = format!("{start}\n-- sorry\ntheorem a : True := trivial");
            let found = find_forbidden_lean_token(&source);
            assert_eq!(found, is_code.then_some("sorry"), "{start}");
        }
    }

    #[test]
    fn many_attributes_are_soon_read() {
        let source = "f(a)--\n".to_owned() + &"@[a ".repeat(100_000);
        assert_eq!(find_forbidden_lean_command(&source), None);
    }

    #[tokio::test]
    async fn documentation_counts_unless_lean_surely_does_not_run_it() {
        let docs = "/-- See {lean}`(by run_cmd f)`. -/\ndef a := 1";
        let (request, response) = sample_req_resp(docs);
        for (command, args, is_code) in [
            ("/nonexistent/lean", &[][..], false),
            ("/nonexistent/lake", &["env", "lean"], false),
            ("/nonexistent/lean", &["-Ddoc.verso=true"], true),
            (
                "/nonexistent/lake",
                &["env", "lean", "-Ddoc.verso=true"],
                true,
            ),
            // Where something is does not say what it is told.
            (
                "/nonexistent/lake",
                &["env", "/opt/verso/bin/lean", "--root=/a/verso"],
                false,
            ),
            ("/nonexistent/verso/lean", &["-DmaxRecDepth=1"], false),
            ("/nonexistent/lean", &["--root=/tmp/doc.versor"], false),
            ("/nonexistent/lean", &["--root=/D/doc.verso"], false),
            ("/nonexistent/lean", &["-R", "doc.verso"], false),
            ("/nonexistent/lean", &["-R/D/doc.verso"], false),
            ("/nonexistent/lean", &["-Ddoc.versor=true"], false),
            ("/nonexistent/lean", &["-Dmy.doc.verso=true"], false),
            ("/nonexistent/lean", &["-D", "a=1", "doc.verso"], false),
            // Lean says that these set nothing.
            ("/nonexistent/lean", &["-Ddoc.verso"], false),
            ("/nonexistent/lean", &["-D=doc.verso=true"], false),
            // The value of another option is not taken for a `-D` that has this one as its own.
            ("/nonexistent/lean", &["-R/tmp/D", "-Ddoc.verso=true"], true),
            (
                "/nonexistent/lean",
                &["-o", "/tmp/D", "-qDdoc.verso=true"],
                true,
            ),
            ("/nonexistent/lean", &["-R/D", "-D", "doc.verso=true"], true),
            (
                "/nonexistent/lean",
                &["-DD.a=1", "-Dweak.doc.verso=true"],
                true,
            ),
            ("/nonexistent/lean", &["-qDdoc.verso=true"], true),
            ("/nonexistent/lean", &["-qD", "doc.verso=true"], true),
            (
                "/nonexistent/lean",
                &["-Da=1", "-Ddoc.verso.module=true"],
                true,
            ),
            (
                "/nonexistent/lean",
                &["-D", "-D", "-D", "doc.verso=true"],
                true,
            ),
            (
                "/nonexistent/lean",
                &["-D", "weak.«doc».«verso»=true"],
                true,
            ),
            ("/nonexistent/lean", &["--plugin=a.so"], true),
            ("/nonexistent/lean", &["--plug", "a.so"], true),
            ("/nonexistent/lean", &["--setup", "a.json"], true),
            ("/nonexistent/lake", &["lean"], true),
            ("/nonexistent/lake", &["env", "merci"], true),
            ("/nonexistent/lake", &["env"], true),
            // This one may add arguments of its own.
            ("/nonexistent/lean.sh", &[], true),
            ("/nonexistent/lean-with-docs", &[], true),
            ("/nonexistent/merci", &[], true),
        ] {
            let mut config = LeanVerifierConfig::new(ValidatedName::new("lean").unwrap());
            config.command = command.to_owned();
            config.args = args.iter().map(|&arg| arg.to_owned()).collect();
            let verifier = LeanProofVerifier::new(config);
            let detail = verifier.verify(&request, &response).await.detail;
            assert_eq!(
                detail.contains("'run_cmd'"),
                is_code,
                "{command} {args:?}: {detail}"
            );
        }
    }

    #[test]
    fn libtest_summary_parser_sums_multiple_test_binaries() {
        let out = "running 3 tests\ntest result: ok. 3 passed; 0 failed; 0 ignored;\nrunning 4 tests\ntest result: FAILED. 2 passed; 2 failed; 0 ignored;\n";
        assert_eq!(parse_libtest_counts(out), Some((5, 2)));
        assert_eq!(
            parse_libtest_counts("error[E0425]: cannot find value"),
            None
        );
    }

    #[tokio::test]
    async fn lean_verifier_classifies_certified_sorry_error_missing_and_timeout() {
        let id = ValidatedName::new("merci-lean").unwrap();

        // 1. Exit 0 + clean proof -> Certified (+10_000 bps).
        let ok_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/bin/sh"),
            args: vec![
                String::from("-c"),
                String::from("test -s \"$1\""),
                String::from("--"),
            ],
            working_dir: None,
            timeout: Duration::from_secs(5),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let (req, resp_ok) = sample_req_resp("```lean\ntheorem t : True := trivial\n```");
        let sig_ok = ok_verifier.verify(&req, &resp_ok).await;
        assert!(sig_ok.passed);
        assert_eq!(sig_ok.score_bps(), 10_000);

        // 2. Exit 0 + sorry -> Refuted (-2_500 bps partial signal).
        let (_, resp_sorry) = sample_req_resp("```lean\ntheorem t : True := by sorry\n```");
        let sig_sorry = ok_verifier.verify(&req, &resp_sorry).await;
        assert!(!sig_sorry.passed);
        assert_eq!(sig_sorry.score_bps(), -2_500);
        assert!(sig_sorry.detail.contains("sorry"));

        // 3. Non-zero exit -> Refuted (-10_000 bps) with diagnostic line.
        let fail_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/bin/sh"),
            args: vec![
                String::from("-c"),
                String::from("echo 'error: unsolved goals' >&2; exit 1"),
                String::from("--"),
            ],
            working_dir: None,
            timeout: Duration::from_secs(5),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_err = fail_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_err.passed);
        assert_eq!(sig_err.score_bps(), -10_000);
        assert!(sig_err.detail.contains("unsolved goals"));

        // 4. Missing binary -> Refused (detail contains "refused:").
        let missing_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/nonexistent-lupum-lean-bin"),
            args: Vec::new(),
            working_dir: None,
            timeout: Duration::from_secs(2),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_missing = missing_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_missing.passed);
        assert!(sig_missing.detail.contains("refused:"));

        // 4b. Disallowed IO/metaprogramming and `sorry` are rejected BEFORE spawning the binary.
        let (_, resp_eval) = sample_req_resp("```lean\n#eval IO.Process.output\n```");
        let sig_eval = missing_verifier.verify(&req, &resp_eval).await;
        assert!(!sig_eval.passed);
        assert_eq!(sig_eval.score_bps(), -10_000);
        assert!(sig_eval.detail.contains("disallowed Lean execution/IO"));

        let sig_pre_sorry = missing_verifier.verify(&req, &resp_sorry).await;
        assert!(!sig_pre_sorry.passed);
        assert_eq!(sig_pre_sorry.score_bps(), -2_500);
        assert!(sig_pre_sorry.detail.contains("forbidden token 'sorry'"));

        // 5. Timeout -> Refused and child killed promptly.
        let slow_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id,
            command: String::from("/bin/sh"),
            args: vec![
                String::from("-c"),
                String::from("sleep 10"),
                String::from("--"),
            ],
            working_dir: None,
            timeout: Duration::from_millis(120),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_timeout = slow_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_timeout.passed);
        assert!(sig_timeout.detail.contains("refused:"));
        assert!(sig_timeout.detail.contains("timed out"));
    }

    #[tokio::test]
    async fn cargo_verifier_scores_full_pass_and_partial_test_failure() {
        let id = ValidatedName::new("cargo-test-wolfgang").unwrap();
        let pkg = ValidatedName::new("wolfgang").unwrap();
        let (req, resp) = sample_req_resp("Applied patch");

        // Simulated passing test run.
        let pass_v = CargoVerifier::new(CargoVerifierConfig {
            id: id.clone(),
            mode: CargoVerifyMode::Test,
            manifest_path: PathBuf::from("Cargo.toml"),
            package: pkg.clone(),
            test_filter: None,
            cargo_bin: String::from("/bin/echo"),
            timeout: Duration::from_secs(5),
        });
        let sig_pass = pass_v.verify(&req, &resp).await;
        assert!(sig_pass.passed);
        assert_eq!(sig_pass.score_bps(), 10_000);

        // Simulated partial failure (3 passed, 1 failed) via tiny shell wrapper.
        let script_path =
            std::env::temp_dir().join(format!("lupum-mock-cargo-{}.sh", std::process::id()));
        std::fs::write(
            &script_path,
            "#!/bin/sh\necho 'test result: FAILED. 3 passed; 1 failed; 0 ignored;'\nexit 101\n",
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = std::fs::metadata(&script_path).unwrap().permissions();
            perms.set_mode(0o755);
            std::fs::set_permissions(&script_path, perms).unwrap();
        }
        let partial_v = CargoVerifier::new(CargoVerifierConfig {
            id,
            mode: CargoVerifyMode::Test,
            manifest_path: PathBuf::from("Cargo.toml"),
            package: pkg,
            test_filter: None,
            cargo_bin: script_path.to_string_lossy().into_owned(),
            timeout: Duration::from_secs(5),
        });
        let sig_partial = partial_v.verify(&req, &resp).await;
        let _ = std::fs::remove_file(&script_path);
        assert!(!sig_partial.passed);
        // 3/4 passed -> (3 * 14_000 / 4) - 9_000 = +1_500 bps (> -10_000 compile failure).
        assert_eq!(sig_partial.score_bps(), 1_500);
        assert!(sig_partial.detail.contains("3 passed, 1 failed"));
    }

    #[tokio::test]
    async fn marcellus_physics_verifier_checks_navier_max_and_mhd_receipts() {
        let navier_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-navier").unwrap(),
            solver: PhysicsSolverKind::Navier,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();
        let max_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-max").unwrap(),
            solver: PhysicsSolverKind::Max,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();
        let mhd_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-mhd").unwrap(),
            solver: PhysicsSolverKind::Mhd,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();

        // 1. Navier accepted periodic transport + Stokes step passes.
        let (req, resp) = sample_req_resp(
            r#"[lupum-hosted] {"solver":"navier","accepted":true,"dt_seconds":0.01,"mass_drift":1e-12,"divergence_residual":2e-9,"viscous_loss":0.04}"#,
        );
        let s = navier_v.verify(&req, &resp).await;
        assert!(s.passed, "navier failed: {}", s.detail);
        assert_eq!(s.score_bps(), 10_000);

        // 2. Max steady current + Ohmic heat certificate passes; negative Ohmic heat is refused.
        let (req, resp_max_ok) = sample_req_resp(
            r#"```json
{"solver":"max","accepted":true,"current_residual_amperes":0.0,"ohmic_heat":4.0,"energy_balance_defect":1e-11}
```"#,
        );
        assert!(max_v.verify(&req, &resp_max_ok).await.passed);
        let (_, resp_max_bad) = sample_req_resp(
            r#"{"solver":"max","accepted":true,"current_residual_amperes":0.0,"ohmic_heat":-0.5,"energy_balance_defect":0.0}"#,
        );
        let s_bad = max_v.verify(&req, &resp_max_bad).await;
        assert!(!s_bad.passed);
        assert!(s_bad.detail.contains("ohmic_heat"));

        // 3. MHD coupled step passes within tolerances and fails when energy ledger drifts.
        let (_, resp_mhd_ok) = sample_req_resp(
            r#"{"solver":"mhd","accepted":true,"dt_seconds":0.005,"momentum_residual":5e-9,"divergence_residual":1e-10,"current_residual_amperes":2e-10,"ohmic_heat":0.12,"viscous_loss":0.03,"energy_balance_defect":4e-9}"#,
        );
        assert!(mhd_v.verify(&req, &resp_mhd_ok).await.passed);

        let (_, resp_mhd_drift) = sample_req_resp(
            r#"{"solver":"mhd","accepted":true,"dt_seconds":0.005,"momentum_residual":5e-9,"divergence_residual":1e-10,"current_residual_amperes":2e-10,"ohmic_heat":0.12,"viscous_loss":0.03,"energy_balance_defect":2e-2}"#,
        );
        let s_drift = mhd_v.verify(&req, &resp_mhd_drift).await;
        assert!(!s_drift.passed);
        assert!(s_drift.detail.contains("energy_balance_defect"));

        // 4. Solver mismatch and refused steps fail closed.
        let s_mismatch = mhd_v.verify(&req, &resp).await;
        assert!(!s_mismatch.passed);
        assert!(s_mismatch.detail.contains("solver mismatch"));
    }
}
