//! In-memory Okapi BM25 search, with document ids breaking ties.
//!
//! [`Index`] and [`Query`] build fresh masked corpora per request. A query
//! retains only the top results for selection. The gateway uses its own
//! long-lived [`SearchEngine`] for incremental indexing and eviction.

mod component;
pub use component::{
    Document, Focus, Index, IndexRequest, IndexSummary, Query, QueryAction, QueryRequest, Ranking,
    ResultSet, ScoredDocument, SearchError,
};

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};
use beowulf::WolfgangInspector;
use beowulf::wolves::WolfgangConfig;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Maximum documents retained in the in-memory BM25 search index.
pub const MAX_SEARCH_DOCS: usize = 256;

/// Maximum UTF-8 bytes allowed for a single indexed document body.
pub const MAX_SEARCH_DOC_BYTES: usize = 32 * 1024;

/// Maximum search hits returned by one query.
pub const MAX_SEARCH_TOP_K: usize = 25;

/// Default number of hits returned when `top_k` is omitted.
pub const DEFAULT_SEARCH_TOP_K: usize = 5;

/// Count submitted tags before masking or deduplication to bound inspection work.
const MAX_TAGS: usize = 16;
const TAG_BYTES: usize = 48;
const TITLE_BYTES: usize = 240;

const BM25_K1: f64 = 1.2;
const BM25_B: f64 = 0.75;

/// One indexed knowledge-base document stored in [`SearchEngine`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SearchDocument {
    /// Stable unique document identifier.
    pub id: String,
    /// Document title (weighted 2x in BM25 term frequencies).
    pub title: String,
    /// Redacted plain-text or markdown body.
    pub body: String,
    /// Lowercase normalized tags for filtering and retrieval boost.
    pub tags: Vec<String>,
    /// True for built-in platform documentation shipped with the gateway.
    pub builtin: bool,
    /// SHA-256 hex digest of the stored redacted document body.
    pub body_sha256: String,
    /// Token count of the indexed document.
    pub token_count: usize,
}

/// Request body for `POST /v1/search/index`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SearchIndexRequest {
    /// Unique document identifier (1..=96 chars, `[a-zA-Z0-9._-]`).
    pub id: String,
    /// Human-readable document title.
    pub title: String,
    /// Raw document text (automatically masked via Wolfgang before storage).
    pub body: String,
    /// At most 16 classification tags, including duplicates.
    #[serde(default, deserialize_with = "crate::input::list::<_, _, MAX_TAGS>")]
    pub tags: Vec<String>,
}

/// Result returned after indexing a document into [`SearchEngine`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SearchIndexOutcome {
    /// Stored document identifier.
    pub id: String,
    /// True if an existing document with the same `id` was updated.
    pub replaced: bool,
    /// Number of sensitive spans redacted by Wolfgang before indexing.
    pub wolfgang_redactions: usize,
    /// Indexed token count.
    pub token_count: usize,
    /// Total documents now in the index.
    pub total_docs: usize,
    /// SHA-256 digest of the stored redacted body.
    pub body_sha256: String,
}

/// Request body for `POST /v1/search/query`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SearchQueryRequest {
    /// Natural-language or keyword search query.
    pub query: String,
    /// Optional exact tag filter (case-insensitive, up to 48 bytes, no masked labels).
    #[serde(default)]
    pub tag: Option<String>,
    /// Maximum hits to return (1..=25, default 5).
    #[serde(default = "default_top_k")]
    pub top_k: usize,
}

const fn default_top_k() -> usize {
    DEFAULT_SEARCH_TOP_K
}

/// Per-query-term inverse document frequency breakdown.
#[derive(Clone, Debug, Serialize)]
pub struct TermIdf {
    /// Normalized query token.
    pub term: String,
    /// Document frequency across the searched corpus.
    pub doc_freq: usize,
    /// Lucene-style non-negative BM25 IDF weight.
    pub idf: f64,
}

/// One ranked search hit returned by `POST /v1/search/query`.
#[derive(Clone, Debug, Serialize)]
pub struct SearchHit {
    /// Document identifier.
    pub id: String,
    /// Document title.
    pub title: String,
    /// Document tags.
    pub tags: Vec<String>,
    /// Okapi BM25 relevance score.
    pub score: f64,
    /// Query terms matched by this document.
    pub matched_terms: Vec<String>,
    /// Short excerpt centered on the first matching term.
    pub snippet: String,
    /// SHA-256 digest of the stored redacted body.
    pub body_sha256: String,
}

/// Complete response returned by `POST /v1/search/query`.
#[derive(Clone, Debug, Serialize)]
pub struct SearchQueryResponse {
    /// Original query string.
    pub query: String,
    /// Normalized query terms evaluated.
    pub query_terms: Vec<String>,
    /// Optional tag filter applied.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tag_filter: Option<String>,
    /// Number of documents considered after tag filtering.
    pub searched_docs: usize,
    /// Ranked BM25 hits.
    pub hits: Vec<SearchHit>,
    /// Term-level IDF statistics.
    pub term_idf: Vec<TermIdf>,
    /// Deterministic SHA-256 commitment over the current indexed corpus.
    pub corpus_sha256: String,
}

/// Aggregate snapshot returned by `GET /v1/search/stats`.
#[derive(Clone, Debug, Serialize)]
pub struct SearchStatsSnapshot {
    /// Total indexed documents.
    pub total_docs: usize,
    /// Built-in documentation count.
    pub builtin_docs: usize,
    /// User/runtime indexed document count.
    pub custom_docs: usize,
    /// Unique normalized vocabulary terms across all documents.
    pub unique_terms: usize,
    /// Average weighted document length in tokens.
    pub avg_doc_len: f64,
    /// Sorted list of available tags.
    pub tags: Vec<String>,
    /// Ordered list of document summaries (`id`, `title`, `tags`, `builtin`).
    pub documents: Vec<SearchDocSummary>,
    /// Deterministic SHA-256 commitment over all indexed documents.
    pub corpus_sha256: String,
}

/// Compact metadata summary of an indexed document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SearchDocSummary {
    /// Document identifier.
    pub id: String,
    /// Document title.
    pub title: String,
    /// Normalized tags.
    pub tags: Vec<String>,
    /// True if built-in.
    pub builtin: bool,
}

#[derive(Clone, Debug)]
struct IndexedEntry {
    doc: SearchDocument,
    weighted_tf: BTreeMap<String, f64>,
    weighted_len: f64,
    inserted_seq: u64,
}

/// Stateful in-memory Okapi BM25 search and RAG retrieval engine.
#[derive(Clone, Debug)]
pub struct SearchEngine {
    entries: BTreeMap<String, IndexedEntry>,
    next_seq: u64,
}

impl Default for SearchEngine {
    fn default() -> Self {
        Self::with_builtin_corpus()
    }
}

impl SearchEngine {
    /// Creates an empty search index with no pre-seeded documents.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            entries: BTreeMap::new(),
            next_seq: 1,
        }
    }

    /// Creates a search index pre-seeded with built-in Lupum platform documentation.
    #[must_use]
    pub fn with_builtin_corpus() -> Self {
        let mut engine = Self::empty();
        let seeds: [(&str, &str, &str, &[&str]); 10] = [
            (
                "lupum-router-rlvr",
                "Multi-Provider AI Routing and Lupo RLVR Policy Engine",
                "Lupum routes OpenAI-compatible chat completions across local and cloud LLM providers with circuit breakers, hedged retries, deterministic ExactSum64 GRPO/RLOO route optimization, and live server-sent event telemetry.",
                &["routing", "rlvr", "lupo", "gateway"],
            ),
            (
                "wolfgang-cybersecurity",
                "Wolfgang Cybersecurity Masking, Prompt-Injection, and Exploit Guard",
                "Wolfgang inspects ingress prompts and egress artifacts to redact API keys, JWTs, PEM private keys, Luhn payment cards, and SSNs, while flagging prompt-injection heuristics and positively identifiable exploit payloads such as Log4Shell, SQL injection, and SSRF metadata probes.",
                &["security", "wolfgang", "cybersecurity", "redaction"],
            ),
            (
                "polis-governance",
                "Polis Partition-Tolerant Coordination and Sovereign Data Governance",
                "Polis maintains causal dot-indexed CRDT threads that preserve concurrent contested dispositions without silent last-write-wins overwrite, supporting sovereign peer replication and cryptographic disagreement auditing.",
                &["governance", "polis", "crdt", "networking"],
            ),
            (
                "ethos-alignment",
                "Ethos Virtue-Ethics AI Misalignment and Decision Auditing",
                "Ethos evaluates autonomous decisions across virtue poles, dyadic reciprocity, and policy risk thresholds to surface misalignment, injustice, and unverified side effects with tamper-evident audit certificates.",
                &["ethics", "ethos", "alignment", "governance"],
            ),
            (
                "marcellus-physics-rlvr",
                "Marcellus Physics, Circuit, Navier-Stokes, and MHD RLVR Verifiers",
                "Marcellus couples Lupo RLVR training loops with deterministic Maxwell RLC circuit solvers, Navier-Stokes fluid verification, and magnetohydrodynamics checks so AI models iteratively refine physically valid designs.",
                &["physics", "marcellus", "circuits", "rlvr"],
            ),
            (
                "helena-audio-signaling",
                "Helena Acoustic Synthesis, Spectral DSP Verification, and Alerting",
                "Helena synthesizes deterministic PCM-16 WAV waveforms verified by Haar-4 wavelet profiles and multi-resolution STFT distance, delivering both urgent conflict alerts and pleasant non-warning user-interaction chimes.",
                &["audio", "helena", "dsp", "notifications"],
            ),
            (
                "plethos-r2-storage",
                "Plethos Pinax Archive, Slim S3 API, and Cloudflare R2 Hot Caching",
                "Plethos provides a capability-gated append-only Pinax event archive with order-independent multiset synopsis hashes, an S3-compatible object API, and write-through plus read-through caching backed by Cloudflare R2.",
                &["storage", "plethos", "s3", "r2", "caching"],
            ),
            (
                "kalos-media-documents",
                "Kalos Structural Image, Document, and MP4 Video Inspection",
                "Kalos performs zero-unsafe structural inspection of PNG, JPEG, WebP, GIF, BMP, SVG, ISO BMFF MP4 video tracks, and text documents, computing deterministic SHA-256 digests and optical preview telemetry.",
                &["media", "kalos", "video", "mp4", "documents"],
            ),
            (
                "atlantic-finance-fabric",
                "Atlantic Coastal Stations, Double-Entry Ledger, and RDMA Cluster Fabric",
                "Lupum integrates Atlantic irreversible coastal station actuation with in-doubt fencing and Stokes/buoy oceanography, a deterministic double-entry accounting ledger with Basel III LCR and VaR metrics, and shortest-path NVLink/PCIe/RDMA cluster routing.",
                &["finance", "atlantic", "fabric", "ledger", "rdma"],
            ),
            (
                "attest-ci-parliament-ops",
                "SLSA Attestation, CycloneDX SBOM, Proof CI, Parliament, ETL, and SRE Ops",
                "End-to-end engineering controls: HMAC-SHA256 SLSA provenance envelopes with SHA-256 Merkle proofs, CycloneDX 1.5 SBOM extraction, Lean 4 and Rust CI proof gates, multi-agent parliament voting, CSV ETL with PII pseudonymization, and SRE SLO burn-rate chaos drills.",
                &["attestation", "sbom", "ci", "etl", "sre", "parliament"],
            ),
        ];

        for (id, title, body, tags) in seeds {
            let _ = engine.insert_internal(
                id,
                title,
                body,
                tags.iter().map(|t| (*t).to_owned()).collect(),
                true,
            );
        }
        engine
    }

    /// Indexes or updates a document after masking any sensitive data via Wolfgang.
    ///
    /// # Errors
    /// Returns an error for invalid document fields or more than 16 submitted tags.
    pub fn index_document(
        &mut self,
        req: &SearchIndexRequest,
    ) -> Result<SearchIndexOutcome, String> {
        let id = req.id.trim();
        validate_doc_id(id)?;
        validate_doc_text(&req.title, &req.body)?;
        if req.tags.len() > MAX_TAGS {
            return Err(format!("document must contain at most {MAX_TAGS} tags"));
        }

        let inspector = WolfgangInspector::new(WolfgangConfig {
            mask_emails: true,
            ..WolfgangConfig::audit_preset()
        })
        .map_err(|_| "search masking configuration is invalid")?;
        let (redacted_title, title_report) = inspector.inspect_text(req.title.trim());
        let (redacted_body, body_report) = inspector.inspect_text(&req.body);
        validate_doc_text(&redacted_title, &redacted_body)?;
        let mut redaction_count = title_report.redactions.len() + body_report.redactions.len();

        let tags: Vec<String> = req
            .tags
            .iter()
            .filter_map(|raw| {
                let (tag, redactions) = InspectedTag::inspect(raw);
                redaction_count += redactions;
                tag.map(|tag| tag.label)
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();

        let (replaced, token_count, body_sha256) =
            self.insert_internal(id, redacted_title.trim(), &redacted_body, tags, false)?;

        Ok(SearchIndexOutcome {
            id: id.to_owned(),
            replaced,
            wolfgang_redactions: redaction_count,
            token_count,
            total_docs: self.entries.len(),
            body_sha256,
        })
    }

    fn insert_internal(
        &mut self,
        id: &str,
        title: &str,
        body: &str,
        tags: Vec<String>,
        builtin: bool,
    ) -> Result<(bool, usize, String), String> {
        let replaced = self.entries.contains_key(id);
        if !replaced && self.entries.len() >= MAX_SEARCH_DOCS {
            // Evict oldest non-builtin document so built-in docs stay pinned.
            let oldest_custom = self
                .entries
                .values()
                .filter(|e| !e.doc.builtin)
                .min_by_key(|e| e.inserted_seq)
                .map(|e| e.doc.id.clone());
            if let Some(evict_id) = oldest_custom {
                self.entries.remove(&evict_id);
            } else {
                return Err(format!(
                    "search index is full ({MAX_SEARCH_DOCS} documents)"
                ));
            }
        }

        let title_tokens = tokenize(title);
        let body_tokens = tokenize(body);
        let tag_tokens: Vec<String> = tags.iter().flat_map(|t| tokenize(t)).collect();

        let mut weighted_tf: BTreeMap<String, f64> = BTreeMap::new();
        for tok in &title_tokens {
            *weighted_tf.entry(tok.clone()).or_insert(0.0) += 2.0;
        }
        for tok in &body_tokens {
            *weighted_tf.entry(tok.clone()).or_insert(0.0) += 1.0;
        }
        for tok in &tag_tokens {
            *weighted_tf.entry(tok.clone()).or_insert(0.0) += 1.5;
        }

        let weighted_len: f64 = weighted_tf.values().sum();
        let token_count = title_tokens.len() + body_tokens.len() + tag_tokens.len();
        let body_sha256 = sha256_hex(body.as_bytes());

        let doc = SearchDocument {
            id: id.to_owned(),
            title: title.to_owned(),
            body: body.to_owned(),
            tags,
            builtin,
            body_sha256: body_sha256.clone(),
            token_count,
        };

        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);

        self.entries.insert(
            id.to_owned(),
            IndexedEntry {
                doc,
                weighted_tf,
                weighted_len: weighted_len.max(1.0),
                inserted_seq: seq,
            },
        );

        Ok((replaced, token_count, body_sha256))
    }

    /// Queries the index with exact Okapi BM25 ranking and optional tag filtering.
    ///
    /// # Errors
    /// Refuses missing search terms, excessive input or an ambiguous masked filter.
    pub fn query(&self, req: &SearchQueryRequest) -> Result<SearchQueryResponse, String> {
        if req.query.trim().is_empty() || req.query.len() > 2_048 {
            return Err("query must be 1..=2048 bytes".into());
        }
        let query_terms: Vec<String> = tokenize(&req.query)
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if query_terms.is_empty() {
            return Err("query must contain at least one alphanumeric token (len >= 2)".into());
        }

        if req.tag.as_ref().is_some_and(|tag| tag.len() > TAG_BYTES) {
            return Err("tag filter exceeds 48 bytes".into());
        }
        let tag_filter = req
            .tag
            .as_deref()
            .filter(|tag| !tag.trim().is_empty())
            .map(|tag| {
                let (tag, _) = InspectedTag::inspect(tag);
                tag.and_then(InspectedTag::into_filter)
                    .ok_or("masked tags cannot be filtered")
            })
            .transpose()?;

        let top_k = req.top_k.clamp(1, MAX_SEARCH_TOP_K);

        let candidates: Vec<&IndexedEntry> = self
            .entries
            .values()
            .filter(|e| {
                tag_filter
                    .as_ref()
                    .is_none_or(|tag| e.doc.tags.iter().any(|t| t == tag))
            })
            .collect();

        let n = candidates.len();
        let avg_dl = if n == 0 {
            1.0
        } else {
            candidates.iter().map(|e| e.weighted_len).sum::<f64>() / (n as f64)
        };

        let mut term_idf = Vec::with_capacity(query_terms.len());
        let mut idf_map: BTreeMap<&str, f64> = BTreeMap::new();
        for term in &query_terms {
            let df = candidates
                .iter()
                .filter(|e| e.weighted_tf.contains_key(term))
                .count();
            let idf = if n == 0 {
                0.0
            } else {
                libm::log(1.0 + ((n as f64 - df as f64 + 0.5) / (df as f64 + 0.5)))
            };
            let idf_rounded = round4(idf);
            idf_map.insert(term.as_str(), idf);
            term_idf.push(TermIdf {
                term: term.clone(),
                doc_freq: df,
                idf: idf_rounded,
            });
        }

        let mut scored: Vec<(f64, &IndexedEntry, Vec<String>)> = Vec::new();
        for entry in &candidates {
            let mut score = 0.0_f64;
            let mut matched = Vec::new();
            for term in &query_terms {
                if let Some(&tf) = entry.weighted_tf.get(term) {
                    let idf = idf_map.get(term.as_str()).copied().unwrap_or(0.0);
                    let denom =
                        tf + BM25_K1 * (1.0 - BM25_B + BM25_B * (entry.weighted_len / avg_dl));
                    score += idf * ((tf * (BM25_K1 + 1.0)) / denom);
                    matched.push(term.clone());
                }
            }
            if !matched.is_empty() && score > 0.0 {
                scored.push((score, entry, matched));
            }
        }

        scored.sort_by(|a, b| {
            b.0.total_cmp(&a.0)
                .then_with(|| a.1.doc.id.cmp(&b.1.doc.id))
        });

        let hits = scored
            .into_iter()
            .take(top_k)
            .map(|(score, entry, matched_terms)| SearchHit {
                id: entry.doc.id.clone(),
                title: entry.doc.title.clone(),
                tags: entry.doc.tags.clone(),
                score: round4(score),
                snippet: build_snippet(&entry.doc.body, &matched_terms),
                matched_terms,
                body_sha256: entry.doc.body_sha256.clone(),
            })
            .collect();

        Ok(SearchQueryResponse {
            query: req.query.clone(),
            query_terms,
            tag_filter,
            searched_docs: n,
            hits,
            term_idf,
            corpus_sha256: self.corpus_sha256(),
        })
    }

    /// Returns aggregate index statistics and document catalog metadata.
    #[must_use]
    pub fn stats(&self) -> SearchStatsSnapshot {
        let mut vocab = BTreeSet::new();
        let mut tags = BTreeSet::new();
        let mut builtin_docs = 0usize;
        let mut total_len = 0.0_f64;

        let mut documents = Vec::with_capacity(self.entries.len());
        for entry in self.entries.values() {
            if entry.doc.builtin {
                builtin_docs += 1;
            }
            total_len += entry.weighted_len;
            for k in entry.weighted_tf.keys() {
                vocab.insert(k.as_str());
            }
            for t in &entry.doc.tags {
                tags.insert(t.clone());
            }
            documents.push(SearchDocSummary {
                id: entry.doc.id.clone(),
                title: entry.doc.title.clone(),
                tags: entry.doc.tags.clone(),
                builtin: entry.doc.builtin,
            });
        }

        let total_docs = self.entries.len();
        let avg_doc_len = if total_docs == 0 {
            0.0
        } else {
            round4(total_len / (total_docs as f64))
        };

        SearchStatsSnapshot {
            total_docs,
            builtin_docs,
            custom_docs: total_docs.saturating_sub(builtin_docs),
            unique_terms: vocab.len(),
            avg_doc_len,
            tags: tags.into_iter().collect(),
            documents,
            corpus_sha256: self.corpus_sha256(),
        }
    }

    /// Deterministic SHA-256 commitment over all `(id, body_sha256)` pairs in sorted order.
    #[must_use]
    pub fn corpus_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"lupum.search.corpus.v1\n");
        for (id, entry) in &self.entries {
            hasher.update(id.as_bytes());
            hasher.update(b":");
            hasher.update(entry.doc.body_sha256.as_bytes());
            hasher.update(b"\n");
        }
        hex_encode(&hasher.finalize())
    }
}

fn validate_doc_text(title: &str, body: &str) -> Result<(), String> {
    if title.len() > TITLE_BYTES || title.trim().is_empty() {
        return Err(format!("document title must be 1..={TITLE_BYTES} bytes"));
    }
    if body.len() > MAX_SEARCH_DOC_BYTES {
        return Err(format!(
            "document body exceeds maximum size ({MAX_SEARCH_DOC_BYTES} bytes)"
        ));
    }
    if body.trim().is_empty() {
        return Err("document body must not be empty".into());
    }
    Ok(())
}

fn validate_doc_id(id: &str) -> Result<(), String> {
    if id.is_empty() || id.len() > 96 {
        return Err("document id must be 1..=96 characters".into());
    }
    if !id
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        return Err("document id may only contain [a-zA-Z0-9._-]".into());
    }
    Ok(())
}

fn tokenize(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch.to_ascii_lowercase());
        } else if !cur.is_empty() {
            if cur.len() >= 2 && !is_stopword(&cur) {
                out.push(core::mem::take(&mut cur));
            } else {
                cur.clear();
            }
        }
    }
    if cur.len() >= 2 && !is_stopword(&cur) {
        out.push(cur);
    }
    out
}

struct InspectedTag {
    label: String,
    bytes: usize,
}

impl InspectedTag {
    // A mask that expands past the cap still counts towards the gateway report.
    fn inspect(raw: &str) -> (Option<Self>, usize) {
        if raw.len() > TAG_BYTES || raw.trim().is_empty() {
            return (None, 0);
        }
        // Folding can both hide and introduce a case-sensitive key prefix.
        let trimmed = raw.trim();
        let source = beowulf::mask_sensitive_text(trimmed, true);
        let folded = beowulf::mask_sensitive_text(&source.redacted_text.to_ascii_lowercase(), true);
        let bytes =
            raw.len() - trimmed.len() + source.redacted_text.len().max(folded.redacted_text.len());
        let tag = (bytes <= TAG_BYTES).then(|| Self {
            label: folded.redacted_text.to_ascii_lowercase(),
            bytes,
        });
        (tag, source.redactions.len() + folded.redactions.len())
    }

    fn into_filter(self) -> Option<String> {
        // Distinct private labels can map to the same replacement.
        (!self.label.contains("[redacted:")).then_some(self.label)
    }
}

fn is_stopword(tok: &str) -> bool {
    matches!(
        tok,
        "the" | "and" | "for" | "with" | "that" | "this" | "from" | "into" | "are" | "was"
    )
}

fn build_snippet(body: &str, matched_terms: &[String]) -> String {
    const MAX_CHARS: usize = 180;
    let lower = body.to_ascii_lowercase();
    let first_byte = matched_terms
        .iter()
        .filter_map(|t| lower.find(t.as_str()))
        .min()
        .unwrap_or(0);

    // Prefer a whole word without advancing past the first match.
    let mut start = body.floor_char_boundary(first_byte.saturating_sub(40));
    if start > 0
        && let Some((offset, space)) = body[start..first_byte]
            .char_indices()
            .find(|(_, ch)| ch.is_whitespace())
    {
        start += offset + space.len_utf8();
    }

    let slice = &body[start..];
    let mut excerpt: String = slice.chars().take(MAX_CHARS).collect();
    let truncated_end = slice.chars().count() > MAX_CHARS;
    if start > 0 {
        excerpt = format!("...{excerpt}");
    }
    if truncated_end {
        excerpt.push_str("...");
    }
    excerpt
}

fn round4(v: f64) -> f64 {
    libm::round(v * 10_000.0) / 10_000.0
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    hex_encode(&h.finalize())
}

fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn builtin_corpus_ranks_r2_storage_first_for_r2_query() {
        let engine = SearchEngine::with_builtin_corpus();
        let res = engine
            .query(&SearchQueryRequest {
                query: "Cloudflare R2 Pinax S3 caching".into(),
                tag: None,
                top_k: 3,
            })
            .expect("query succeeds");
        assert!(!res.hits.is_empty());
        assert_eq!(res.hits[0].id, "plethos-r2-storage");
        assert!(res.hits[0].score > 0.0);
    }

    #[test]
    fn tag_filter_restricts_candidate_corpus() {
        let engine = SearchEngine::with_builtin_corpus();
        let res = engine
            .query(&SearchQueryRequest {
                query: "deterministic verification".into(),
                tag: Some("audio".into()),
                top_k: 5,
            })
            .expect("filtered query succeeds");
        assert_eq!(res.searched_docs, 1);
        assert_eq!(res.hits[0].id, "helena-audio-signaling");
    }

    #[test]
    fn indexing_masks_leaked_secrets_via_wolfgang() {
        let mut engine = SearchEngine::with_builtin_corpus();
        let outcome = engine
            .index_document(&SearchIndexRequest {
                id: "runbook-r2-incident".into(),
                title: "Incident Runbook".into(),
                body: "Rotated leaked token sk-proj-abcdefghijklmnopqrstuvwxyz0123456789 in vault."
                    .into(),
                tags: vec!["sre".into(), "runbook".into()],
            })
            .expect("index succeeds");
        assert!(!outcome.replaced);
        assert!(outcome.wolfgang_redactions >= 1);

        let query = engine
            .query(&SearchQueryRequest {
                query: "rotated leaked token vault".into(),
                tag: Some("runbook".into()),
                top_k: 3,
            })
            .expect("query custom doc");
        assert_eq!(query.hits[0].id, "runbook-r2-incident");
        assert!(!query.hits[0].snippet.contains("sk-proj-"));
        assert!(query.hits[0].snippet.contains("[REDACTED:API_KEY]"));
    }

    #[test]
    fn indexing_masks_secrets_in_title_and_tags() {
        let mut engine = SearchEngine::empty();
        let outcome = engine
            .index_document(&SearchIndexRequest {
                id: "secret-meta".into(),
                title: "Incident sk-proj-abcdefghijklmnopqrstuvwxyz0123456789 Notes".into(),
                body: "Operational procedure for vault rotation.".into(),
                tags: vec![
                    "sre".into(),
                    "sk-proj-0123456789abcdefghijklmnopqrstuvwxyz".into(),
                ],
            })
            .expect("index succeeds");
        assert_eq!(outcome.wolfgang_redactions, 2);

        let query = engine
            .query(&SearchQueryRequest {
                query: "vault rotation".into(),
                tag: Some("sre".into()),
                top_k: 3,
            })
            .expect("query succeeds");
        assert_eq!(query.hits.len(), 1);
        assert!(!query.hits[0].title.contains("sk-proj-"));
        assert!(query.hits[0].title.contains("[REDACTED:API_KEY]"));
        assert!(query.hits[0].tags.iter().all(|t| !t.contains("sk-proj-")));
        assert!(
            query.hits[0]
                .tags
                .iter()
                .any(|t| t.contains("[redacted:api_key]"))
        );
    }

    #[test]
    fn build_snippet_snaps_past_multibyte_whitespace() {
        let body = format!("{}partial\u{3000}clean vault target", "a".repeat(60));
        let snippet = build_snippet(&body, &["vault".into()]);
        assert_eq!(snippet, "...clean vault target");
    }

    #[test]
    fn rejects_invalid_doc_ids_and_empty_queries() {
        let mut engine = SearchEngine::empty();
        assert!(
            engine
                .index_document(&SearchIndexRequest {
                    id: "../escape".into(),
                    title: "Bad".into(),
                    body: "Hello".into(),
                    tags: vec![],
                })
                .is_err()
        );
        assert!(
            engine
                .query(&SearchQueryRequest {
                    query: "   ".into(),
                    tag: None,
                    top_k: 5,
                })
                .is_err()
        );
    }
}
