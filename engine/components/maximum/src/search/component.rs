//! A request owns its corpus. Only the bounded, masked results can survive a step.

use super::{
    MAX_SEARCH_DOC_BYTES, MAX_SEARCH_TOP_K, SearchEngine, SearchQueryRequest, default_top_k,
    tokenize, validate_doc_id,
};
use crate::input::Object;
use alloc::{collections::BTreeSet, string::String, sync::Arc, vec::Vec};
use beowulf::mask_sensitive_text;
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Serialize};

const MAX_BYTES: usize = 64 * 1024;
const MAX_DOCS: usize = 64;
const TITLE_BYTES: usize = 240;
const QUERY_BYTES: usize = 2_048;
const TAG_BYTES: usize = 48;
const MAX_TAGS: usize = 16;

/// Build and summarize a corpus without retaining its contents.
pub struct Index;

/// Search a fresh corpus. Select a ranked hit to display its masked excerpt.
pub struct Query;

/// A single document for one bounded indexing operation.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Document {
    /// Unique public ASCII identifier, also used to break relevance ties.
    pub id: String,
    /// Human readable title of up to 240 UTF-8 bytes.
    pub title: String,
    /// Text of up to 32 KiB.
    pub body: String,
    /// At most 16 labels, each up to 48 bytes.
    #[serde(default, deserialize_with = "crate::input::list::<_, _, MAX_TAGS>")]
    pub tags: Vec<String>,
}

/// One to 64 documents.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndexRequest {
    /// No built-in or previously indexed documents participate.
    #[serde(deserialize_with = "crate::input::list::<_, _, MAX_DOCS>")]
    pub documents: Vec<Object<Document>>,
}

/// Search input. Out-of-range limits are refused.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QueryRequest {
    /// One to 64 documents.
    #[serde(deserialize_with = "crate::input::list::<_, _, MAX_DOCS>")]
    pub documents: Vec<Object<Document>>,
    /// One to 32 searchable terms within 2,048 UTF-8 bytes.
    pub query: String,
    /// Exact ASCII case-insensitive public tag.
    pub tag: Option<String>,
    /// One to 25 results, default five.
    #[serde(default = "default_top_k")]
    pub top_k: usize,
}

/// Aggregate corpus measurements. No document contents are returned.
#[derive(Deserialize, Serialize)]
pub struct IndexSummary {
    /// Number of indexed documents.
    pub total_docs: usize,
    /// Vocabulary size after normalization.
    pub unique_terms: usize,
    /// Mean weighted length.
    pub avg_doc_len: f64,
    /// Gateway digest over sorted IDs and masked body hashes.
    pub corpus_sha256: String,
}

/// A public identifier and its rounded Okapi BM25 score.
#[derive(Clone, Deserialize, Serialize)]
pub struct ScoredDocument {
    /// Stable document identifier.
    pub id: String,
    /// Score rounded after ranking.
    pub score: f64,
}

/// Details for the currently selected result.
#[derive(Clone, Deserialize, Serialize)]
pub struct Focus {
    /// Zero-based position in the ranking.
    pub rank: u32,
    /// Masked document title.
    pub title: String,
    /// Masked excerpt of at most 180 characters plus ellipses.
    pub snippet: String,
}

/// The query and the rest of the corpus are omitted.
#[derive(Deserialize, Serialize)]
pub struct Ranking {
    /// Number of candidates after filtering.
    pub searched_docs: usize,
    /// Gateway digest over sorted IDs and masked body hashes.
    pub corpus_sha256: String,
    /// Hits in descending relevance order, breaking ties by public ID.
    pub hits: Vec<ScoredDocument>,
    /// Present exactly when at least one document matched.
    pub selected: Option<Focus>,
}

/// Session-local result pages shared across pending selections.
#[derive(Clone)]
pub struct ResultSet {
    searched_docs: usize,
    corpus_sha256: String,
    hits: Arc<[(ScoredDocument, Focus)]>,
}

/// Caps before and after masking are independent. A placeholder can be
/// longer than the matched text, or shorter than a value over the limit.
struct CorpusBudget {
    remaining: usize,
}

impl CorpusBudget {
    fn masked(&mut self, raw: &str, limit: usize) -> Result<String, SearchError> {
        if raw.len() > limit || raw.trim().is_empty() {
            return Err(SearchError::Field);
        }
        let text = mask_sensitive_text(raw, true).redacted_text;
        if text.len() > limit {
            return Err(SearchError::Field);
        }
        self.remaining = self
            .remaining
            .checked_sub(text.len())
            .ok_or(SearchError::Size)?;
        Ok(text)
    }

    fn build(&mut self, documents: &[Object<Document>]) -> Result<SearchEngine, SearchError> {
        if !(1..=MAX_DOCS).contains(&documents.len()) {
            return Err(SearchError::Size);
        }
        let mut engine = SearchEngine::empty();
        for Object(doc) in documents {
            if doc.tags.len() > MAX_TAGS {
                return Err(SearchError::Size);
            }
            validate_doc_id(&doc.id).map_err(|_| SearchError::Identifier)?;
            // Rewriting a private identifier could merge two documents.
            if engine.entries.contains_key(&doc.id) || self.masked(&doc.id, 96)? != doc.id {
                return Err(SearchError::Identifier);
            }
            let title = self.masked(&doc.title, TITLE_BYTES)?;
            let body = self.masked(&doc.body, MAX_SEARCH_DOC_BYTES)?;
            let tags = doc
                .tags
                .iter()
                .map(|tag| {
                    self.masked(tag, TAG_BYTES)
                        .map(|s| s.trim().to_ascii_lowercase())
                })
                .collect::<Result<BTreeSet<_>, _>>()?;
            engine
                .insert_internal(
                    &doc.id,
                    title.trim(),
                    &body,
                    tags.into_iter().collect(),
                    false,
                )
                .map_err(|_| SearchError::Size)?;
        }
        Ok(engine)
    }

    fn query(&mut self, input: &QueryRequest) -> Result<SearchQueryRequest, SearchError> {
        let query = self.masked(&input.query, QUERY_BYTES)?;
        if !(1..=MAX_SEARCH_TOP_K).contains(&input.top_k)
            || !(1..=32).contains(&tokenize(&query).len())
        {
            return Err(SearchError::Query);
        }
        let tag = input
            .tag
            .as_deref()
            .map(|tag| {
                self.masked(tag, TAG_BYTES)
                    .map(|s| s.trim().to_ascii_lowercase())
            })
            .transpose()?;
        // Distinct private labels can map to the same replacement.
        if tag
            .as_deref()
            .is_some_and(|label| label.contains("[redacted:"))
        {
            return Err(SearchError::Query);
        }
        Ok(SearchQueryRequest {
            query,
            tag,
            top_k: input.top_k,
        })
    }
}

fn manifest(name: &'static str) -> Result<Manifest, DefinitionError> {
    Ok(Manifest::new(
        name,
        CapabilitySet::EMPTY,
        Limits::new(64, 8 << 20, MAX_BYTES)?,
    )?
    .accept_masked_text(&[
        ("title", TITLE_BYTES),
        ("body", MAX_SEARCH_DOC_BYTES),
        ("tags", TAG_BYTES),
        ("query", QUERY_BYTES),
    ]))
}

fn reserve(work: &mut Work<'_>) -> Result<CorpusBudget, SearchError> {
    // Bound both the pass over the admitted packet and the indexed text.
    work.charge(2 * MAX_BYTES as u32)
        .map_err(|_| SearchError::Budget)?;
    Ok(CorpusBudget {
        remaining: MAX_BYTES,
    })
}

impl Component for Index {
    type State = ();
    type Input = Object<IndexRequest>;
    type Output = IndexSummary;
    type Error = SearchError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.search.index")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), IndexSummary>, SearchError> {
        let Event::Run(Object(input)) = event else {
            return Err(SearchError::Selection);
        };
        let stats = reserve(work)?.build(&input.documents)?.stats();
        let summary = IndexSummary {
            total_docs: stats.total_docs,
            unique_terms: stats.unique_terms,
            avg_doc_len: stats.avg_doc_len,
            corpus_sha256: stats.corpus_sha256,
        };
        Ok(Step::new((), summary))
    }

    fn view(summary: &IndexSummary, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Documents", summary.total_docs as f64)?;
        frame.metric("Unique terms", summary.unique_terms as f64)?;
        frame.metric("Average length", summary.avg_doc_len)
    }
}

impl ResultSet {
    fn run(input: &QueryRequest, work: &mut Work<'_>) -> Result<Self, SearchError> {
        let mut budget = reserve(work)?;
        let query = budget.query(input)?;
        let engine = budget.build(&input.documents)?;
        let result = engine.query(&query).map_err(|_| SearchError::Query)?;
        let hits = result
            .hits
            .into_iter()
            .enumerate()
            .map(|(rank, hit)| {
                (
                    ScoredDocument {
                        id: hit.id,
                        score: hit.score,
                    },
                    Focus {
                        rank: rank as u32,
                        title: hit.title,
                        snippet: hit.snippet,
                    },
                )
            })
            .collect();
        Ok(Self {
            searched_docs: result.searched_docs,
            corpus_sha256: result.corpus_sha256,
            hits,
        })
    }

    fn show(self, index: Option<u32>) -> Result<Step<Option<Self>, Ranking>, SearchError> {
        let selected = match index {
            None => self.hits.first().map(|(_, focus)| focus.clone()),
            Some(rank) => Some(
                self.hits
                    .get(rank as usize)
                    .ok_or(SearchError::Selection)?
                    .1
                    .clone(),
            ),
        };
        let output = Ranking {
            searched_docs: self.searched_docs,
            corpus_sha256: self.corpus_sha256.clone(),
            hits: self.hits.iter().map(|(hit, _)| hit.clone()).collect(),
            selected,
        };
        Ok(Step::new(Some(self), output))
    }
}

impl Component for Query {
    type State = Option<ResultSet>;
    type Input = Object<QueryRequest>;
    type Output = Ranking;
    type Error = SearchError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.search.query")
    }

    fn compute(
        current: &Self::State,
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<Self::State, Ranking>, SearchError> {
        match event {
            Event::Run(Object(input)) => ResultSet::run(input, work)?.show(None),
            Event::Select { control: 0, option } => current
                .clone()
                .ok_or(SearchError::Selection)?
                .show(Some(option)),
            Event::Select { .. } => Err(SearchError::Selection),
        }
    }

    fn view(visible: &Ranking, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Candidates", visible.searched_docs as f64)?;
        if let Some(focus) = &visible.selected {
            let scores: Vec<_> = visible.hits.iter().map(|hit| hit.score).collect();
            frame.plot("Relevance", Plot::Bars, &scores)?;
            frame.control("Hit", scores.len() as u32, focus.rank)?;
        }
        Ok(())
    }
}

/// Refusals contain no document contents or search terms.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SearchError {
    /// The corpus size is outside the component's bounds.
    Size,
    /// Identifiers must be unique, public and valid.
    Identifier,
    /// Blank or oversized text.
    Field,
    /// An invalid query, filter or result count.
    Query,
    /// Invalid result selection.
    Selection,
    /// Not enough work left to index a corpus.
    Budget,
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Size => "invalid corpus size",
            Self::Identifier => "invalid document identifier",
            Self::Field => "blank or oversized search field",
            Self::Query => "invalid search query",
            Self::Selection => "invalid result selection",
            Self::Budget => "insufficient search budget",
        })
    }
}

impl core::error::Error for SearchError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_documents_obey_the_same_tag_limit_as_json() {
        let doc = Object(Document {
            id: "a".into(),
            title: "Article".into(),
            body: "fox".into(),
            tags: alloc::vec!["tag".into(); MAX_TAGS + 1],
        });
        let mut budget = CorpusBudget {
            remaining: MAX_BYTES,
        };
        assert!(matches!(budget.build(&[doc]), Err(SearchError::Size)));
    }
}
