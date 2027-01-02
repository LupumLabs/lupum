//! A request owns its corpus. Only the bounded, masked results can survive a step.

use super::{
    InspectedTag, MAX_SEARCH_DOC_BYTES, MAX_SEARCH_TOP_K, MAX_TAGS, SearchEngine,
    SearchQueryRequest, TAG_BYTES, TITLE_BYTES, default_top_k, tokenize, validate_doc_id,
};
use crate::{
    input::Object,
    selection::{SelectionUpdate, bars},
};
use alloc::{boxed::Box, collections::BTreeSet, string::String, vec::Vec};
use beowulf::mask_sensitive_text;
use core::fmt;
use lupum::prelude::*;
use lupum::{Presentation, viewport::*};
use serde::{Deserialize, Serialize};

const MAX_BYTES: usize = 64 * 1024;
const MAX_DOCS: usize = 64;
const QUERY_BYTES: usize = 2_048;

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

/// Session-local result pages borrowed by selections.
pub struct ResultSet {
    selected: u32,
    searched_docs: usize,
    corpus_sha256: String,
    hits: Box<[(ScoredDocument, Focus)]>,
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
        self.charge(text.len())?;
        Ok(text)
    }

    fn tag(&mut self, raw: &str) -> Result<InspectedTag, SearchError> {
        let (tag, _) = InspectedTag::inspect(raw);
        let tag = tag.ok_or(SearchError::Field)?;
        self.charge(tag.bytes)?;
        Ok(tag)
    }

    fn charge(&mut self, bytes: usize) -> Result<(), SearchError> {
        self.remaining = self.remaining.checked_sub(bytes).ok_or(SearchError::Size)?;
        Ok(())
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
                .map(|raw| self.tag(raw).map(|tag| tag.label))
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
            .map(|tag| self.tag(tag)?.into_filter().ok_or(SearchError::Query))
            .transpose()?;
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
    work.charge(2 * MAX_BYTES as u64)
        .map_err(|_| SearchError::Budget)?;
    Ok(CorpusBudget {
        remaining: MAX_BYTES,
    })
}

impl Index {
    fn measure(input: &IndexRequest, work: &mut Work<'_>) -> Result<IndexSummary, SearchError> {
        let stats = reserve(work)?.build(&input.documents)?.stats();
        Ok(IndexSummary {
            total_docs: stats.total_docs,
            unique_terms: stats.unique_terms,
            avg_doc_len: stats.avg_doc_len,
            corpus_sha256: stats.corpus_sha256,
        })
    }
}

measurement!(Index, Object<IndexRequest>, IndexSummary, SearchError);

impl Operation for Index {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.search.index")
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
            selected: 0,
            searched_docs: result.searched_docs,
            corpus_sha256: result.corpus_sha256,
            hits,
        })
    }

    fn show(&self, index: Option<u32>) -> Result<Ranking, SearchError> {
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
        Ok(Ranking {
            searched_docs: self.searched_docs,
            corpus_sha256: self.corpus_sha256.clone(),
            hits: self.hits.iter().map(|(hit, _)| hit.clone()).collect(),
            selected,
        })
    }
}

/// A new request or a selection within the committed results.
pub enum QueryAction {
    /// Prepare a new result set.
    Run(QueryRequest),
    /// Select a zero-based hit without replacing the results.
    Hit(u32),
}

impl From<Object<QueryRequest>> for QueryAction {
    fn from(input: Object<QueryRequest>) -> Self {
        Self::Run(input.0)
    }
}

impl Environment for Query {
    type State = Option<ResultSet>;
    type Scratch = ();
    type Action = QueryAction;
    type Delta = SelectionUpdate<ResultSet>;
    type Observation = Ranking;
    type Certificate = ();
    type Refusal = lupum::NoRefusal;
    type Error = SearchError;

    fn step(
        current: &Self::State,
        action: &Self::Action,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        let (update, output) = match action {
            QueryAction::Run(input) => {
                let set = ResultSet::run(input, ctx.work())?;
                let output = set.show(None)?;
                (SelectionUpdate::Replace(set), output)
            }
            QueryAction::Hit(rank) => {
                let set = current.as_ref().ok_or(SearchError::Selection)?;
                (SelectionUpdate::Select(*rank), set.show(Some(*rank))?)
            }
        };
        Ok(Proposal::accept(update, output, ()))
    }

    fn commit(state: &mut Self::State, _: &mut (), update: Self::Delta) {
        match update {
            SelectionUpdate::Replace(next) => *state = Some(next),
            SelectionUpdate::Select(index) => {
                state.as_mut().expect("validated selection").selected = index
            }
        }
    }
}

impl Operation for Query {
    type Input = Object<QueryRequest>;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.search.query")
    }
}

impl Query {
    /// Extract public numbers only. No input text becomes a renderer label.
    pub fn extract(
        source: Presentation<'_, Self>,
        request: &ViewRequest,
        ctx: &mut StepContext<'_>,
    ) -> Result<SceneFrame, SearchError> {
        request
            .require_default_framing()
            .map_err(SearchError::Scene)?;
        let (data, selected) = match source {
            Presentation::Committed(current) => current.as_ref().map(|data| (data, data.selected)),
            Presentation::Refused { reason, .. } => match *reason {},
            Presentation::Pending { current, delta, .. } => delta.preview(current),
        }
        .ok_or(SearchError::Selection)?;
        ctx.work()
            .charge(1 + data.hits.len() as u64)
            .map_err(|_| SearchError::Budget)?;
        data.frame(selected).map_err(SearchError::Scene)
    }

    /// Host binding for the first control of the numeric view.
    pub fn choice() -> ControlBinding<QueryAction> {
        ControlBinding::Choice {
            name: "Hit",
            max_options: MAX_SEARCH_TOP_K as u32,
            map: Box::new(|index| Some(QueryAction::Hit(index))),
        }
    }
}

impl ResultSet {
    fn frame(&self, selected: u32) -> Result<SceneFrame, SceneError> {
        let mut scene = SceneBuilder::new(MeshSource::Screen);
        scene.add_layer(bars("Candidates", Box::new([self.searched_docs as f32])))?;
        if !self.hits.is_empty() {
            let mut scores = Vec::new();
            scores
                .try_reserve_exact(self.hits.len())
                .map_err(|_| SceneError::Storage)?;
            scores.extend(self.hits.iter().map(|(hit, _)| hit.score as f32));
            scene.add_layer(bars("Relevance", scores.into_boxed_slice()))?;
            scene.add_control(ViewportControl::Choice {
                name: "Hit".into(),
                options: self.hits.len() as u32,
                selected,
            })?;
        }
        scene.build()
    }
}

/// Refusals contain no document contents or search terms.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SearchError {
    /// Bounded scene construction failed.
    Scene(SceneError),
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
            Self::Scene(error) => return error.fmt(f),
            Self::Size => "invalid corpus size",
            Self::Identifier => "invalid document identifier",
            Self::Field => "blank or oversized search field",
            Self::Query => "invalid search query",
            Self::Selection => "invalid result selection",
            Self::Budget => "insufficient search budget",
        })
    }
}

impl core::error::Error for SearchError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Scene(error) => Some(error),
            _ => None,
        }
    }
}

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
