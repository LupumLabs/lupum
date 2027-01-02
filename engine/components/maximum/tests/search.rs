//! Bounded BM25 ranking through a revisioned native rollout.
#![cfg(feature = "search")]

mod selection;
mod support;

use lupum::{
    CancelSignal,
    viewport::{Action, SceneError},
};
use selection::{check_committed, publish};

use lupum::{Operation, RolloutError};
use maximum::search::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

fn interactive() -> lupum::Rollout<Query> {
    selection::session::<Query>(None, Query::extract, Query::choice())
}

fn document(id: &str, body: &str) -> Value {
    json!({"id":id,"title":"Article","body":body})
}

fn query(request: Value) -> Result<Value, RolloutError<SearchError>> {
    let mut session = rollout::<Query>(None);
    let receipt = session.prepare(&request.to_string())?.commit()?;
    Ok(serde_json::from_str(receipt.json()).unwrap())
}

#[test]
fn unsupported_framing_cannot_replace_a_committed_selection() {
    let input = json!({"documents":[document("a","fox"),document("b","fox fox")],"query":"fox"})
        .to_string();
    let mut run = interactive();
    let found = publish(run.prepare(&input).unwrap());
    let first = found.revision().clone();
    let ranking: Ranking = serde_json::from_str(found.json()).unwrap();
    let scene = run.displayed().unwrap();
    assert_eq!(selection::bars(scene, 0), &[ranking.searched_docs as f32]);
    let scores: Vec<_> = ranking.hits.iter().map(|hit| hit.score as f32).collect();
    assert_eq!(selection::bars(scene, 1), scores);
    for request in selection::unsupported_requests() {
        run = run.require_presentation(request);
        assert!(matches!(
            run.present(&request, &mut 33, CancelSignal::NEVER),
            Err(RolloutError::Compute(SearchError::Scene(
                SceneError::Unsupported
            )))
        ));
        let pending = run.interact(&first, 0, Action::Choice(1)).unwrap();
        assert!(matches!(
            pending.stage_presentation(&request, &mut 33, CancelSignal::NEVER),
            Err(RolloutError::Compute(SearchError::Scene(
                SceneError::Unsupported
            )))
        ));
        assert_eq!(run.receipt().unwrap().revision(), &first);
        check_committed(&run, 0);
    }
}

#[test]
fn documents_live_for_one_call_and_ties_use_id_order() {
    let documents = [document("b", "red fox"), document("a", "red fox")];
    let mut index = rollout::<Index>(());
    let snapshot = index
        .prepare(&json!({"documents":documents}).to_string())
        .unwrap()
        .commit()
        .unwrap();
    assert!(!snapshot.json().contains("fox"));
    let summary: IndexSummary = serde_json::from_str(snapshot.json()).unwrap();
    assert_eq!(summary.total_docs, 2);
    let mut session = interactive();
    let found = publish(
        session
            .prepare(&json!({"documents":documents,"query":"fox"}).to_string())
            .unwrap(),
    );
    let first = found.revision().clone();
    let result: Ranking = serde_json::from_str(found.json()).unwrap();
    assert_eq!(result.corpus_sha256, summary.corpus_sha256);
    assert_eq!(result.hits[0].id, "a");
    assert_eq!(result.hits[1].id, "b");
    assert_eq!(result.selected.unwrap().rank, 0);
    let other = json!({"documents":[document("c","blue sky")],"query":"fox"}).to_string();
    drop(session.prepare(&other).unwrap());
    drop(session.interact(&first, 0, Action::Choice(1)).unwrap());
    check_committed(&session, 0);
    let selected = publish(session.interact(&first, 0, Action::Choice(1)).unwrap());
    let second = selected.revision().clone();
    let result: Ranking = serde_json::from_str(selected.json()).unwrap();
    assert_eq!(result.selected.unwrap().rank, 1);
    check_committed(&session, 1);
    assert!(matches!(
        session.interact(&first, 0, Action::Choice(0)),
        Err(RolloutError::Stale)
    ));
    assert!(session.interact(&second, 0, Action::Choice(2)).is_err());
    let empty = publish(session.prepare(&other).unwrap());
    let current = empty.revision().clone();
    let result: Ranking = serde_json::from_str(empty.json()).unwrap();
    assert!(result.hits.is_empty() && result.selected.is_none());
    assert_eq!(result.searched_docs, 1);
    assert!(session.displayed().unwrap().frame().controls.is_empty());
    assert!(session.interact(&current, 0, Action::Choice(0)).is_err());
}

#[test]
fn no_raw_spans_or_derived_hashes_survive_ranking_or_selection() {
    let probe = |email: &str| {
        let mut run = interactive();
        let documents = ["a", "b"].map(|id| {
            json!({
                "id":id, "title":format!("Fox {email}"),
                "body":format!("fox {email} 4111 1111 1111 1111"),"tags":[email]
            })
        });
        let args = json!({"documents":documents,"query":format!("fox {email}")});
        let found = publish(run.prepare(&args.to_string()).unwrap());
        let first = found.revision().clone();
        let visible = found.json().to_owned();
        let second = publish(run.interact(&first, 0, Action::Choice(1)).unwrap())
            .json()
            .to_owned();
        let scene = run.displayed().unwrap();
        assert_eq!(
            scene.labels().collect::<Vec<_>>(),
            ["Candidates", "1", "1", "Relevance", "1", "1", "Hit"]
        );
        for out in [&visible, &second] {
            assert!(!out.contains("4111"));
            assert!(!out.contains("mailbox"));
            assert!(!out.contains("example."));
            assert!(out.contains("[REDACTED:"));
        }
        (visible, second)
    };
    assert_eq!(probe("mailbox1@example.net"), probe("mailbox2@example.org"));
    let mut index = rollout::<Index>(());
    let private_id = json!({"documents":[document("4111111111111111","fox")]});
    assert!(index.prepare(&private_id.to_string()).is_err());
    assert!(index.receipt().is_none());
}

#[test]
fn overlapping_email_and_card_spans_are_masked_before_indexing() {
    let probe = |email: &str| {
        let documents = ["a", "b"].map(|id| json!({
            "id":id, "title":format!("Fox {email}"), "body":format!("fox {email}"), "tags":[email]
        }));
        let mut index = rollout::<Index>(());
        let summary = index
            .prepare(&json!({"documents":documents}).to_string())
            .unwrap()
            .commit()
            .unwrap()
            .json()
            .to_owned();
        let mut run = interactive();
        let request = json!({"documents":documents,"query":format!("fox {email}")})
            .to_string()
            .replace('@', "\\u0040");
        let first = publish(run.prepare(&request).unwrap());
        let revision = first.revision().clone();
        let ranked = first.json().to_owned();
        let selected = publish(run.interact(&revision, 0, Action::Choice(1)).unwrap())
            .json()
            .to_owned();
        for output in [&ranked, &selected] {
            let result: Ranking = serde_json::from_str(output).unwrap();
            let focus = result.selected.unwrap();
            assert_eq!(focus.title, "Fox [REDACTED:PAYMENT_CARD]");
            assert_eq!(focus.snippet, "fox [REDACTED:PAYMENT_CARD]");
        }
        (summary, ranked, selected)
    };
    let expected = probe("[REDACTED:PAYMENT_CARD]");
    assert_eq!(probe("alice+4111111111111111@example.org"), expected);
    assert_eq!(probe("bob+4111111111111111@domain.net"), expected);
}

#[test]
fn a_masked_numeric_body_is_still_the_wrong_type() {
    let mut run = rollout::<Index>(());
    let body = r#"{"documents":[{"id":"a","title":"Fox","body":4111111111111111}]}"#;
    assert!(run.prepare_with_schema(body, |_| true).is_err());
    assert!(run.receipt().is_none());
}

#[test]
fn masking_cannot_admit_numbers_or_shorten_oversized_fields() {
    let mut index = rollout::<Index>(());
    let doc = document("a", "fox");
    let revision = index
        .prepare(&json!({"documents":[doc]}).to_string())
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    let key = |bytes: usize| format!("sk-proj-{}", "a".repeat(bytes - 8));
    let number = json!(4_111_111_111_111_111_u64);
    for (field, value) in [
        ("title", json!(key(241))),
        ("body", json!(key(MAX_SEARCH_DOC_BYTES + 1))),
        ("tags", json!([key(49)])),
        ("body", number.clone()),
        ("title", number.clone()),
        ("tags", json!([number])),
    ] {
        let mut bad = doc.clone();
        bad[field] = value;
        let packet = json!({"documents":[bad]}).to_string();
        assert!(index.prepare(&packet).is_err(), "{field}");
        assert_eq!(index.receipt().unwrap().revision(), &revision);
        assert!(query(json!({"documents":[bad],"query":"fox"})).is_err());
    }
    for value in [json!(key(2049)), number] {
        assert!(query(json!({"documents":[doc],"query":value})).is_err());
    }
    for (bytes, valid) in [(240, true), (241, false)] {
        let title = format!("é {}", key(bytes - 3));
        let packet = json!({"documents":[{"id":"a","title":title,"body":"fox"}]})
            .to_string()
            .replace('é', "\\u00e9");
        assert_eq!(index.prepare(&packet).is_ok(), valid);
    }
}

#[test]
fn a_sensitive_filter_cannot_match_another_masked_tag() {
    let docs = json!([
        {"id":"a","title":"Fox one@example.org","body":"red one@example.org",
         "tags":["one@example.org","north"]},
        {"id":"b","title":"Fox","body":"blue","tags":["two@example.org","south"]}
    ]);
    let mut engine = SearchEngine::empty();
    for doc in docs.as_array().unwrap() {
        engine
            .index_document(&serde_json::from_value(doc.clone()).unwrap())
            .unwrap();
    }
    let search = |tag: &str| {
        engine.query(&SearchQueryRequest {
            query: "fox".into(),
            tag: Some(tag.into()),
            top_k: 2,
        })
    };
    let result = search(" NoRtH ").unwrap();
    assert_eq!(result.searched_docs, 1);
    assert_eq!(result.hits[0].title, "Fox [REDACTED:EMAIL]");
    assert_eq!(result.hits[0].tags, ["[redacted:email]", "north"]);
    let hits = serde_json::to_string(&result.hits).unwrap();
    assert!(!hits.contains("example.org"));
    let stats = serde_json::to_string(&engine.stats()).unwrap();
    assert!(!stats.contains("example.org"));
    for tag in ["one@example.org", "[REDACTED:EMAIL]", "4111 1111 1111 1111"] {
        assert!(search(tag).is_err());
        assert!(query(json!({"documents":docs,"query":"fox","tag":tag})).is_err());
    }
    let result = query(json!({"documents":docs,"query":"fox","tag":" NoRtH "})).unwrap();
    assert_eq!(result["searched_docs"], 1);
    assert_eq!(result["hits"][0]["id"], "a");
    assert!(!result.to_string().contains("example.org"));
}

#[test]
fn tags_are_masked_before_and_after_ascii_folding() {
    let folded_only = "SK-REGIONAL-DOCUMENTATION";
    let source_only = format!("AKIA{}", "A".repeat(16));
    let mut doc = document("a", "fox");
    doc["tags"] = json!([
        folded_only,
        source_only,
        format!("{folded_only} {source_only}")
    ]);
    let mut engine = SearchEngine::empty();
    let request = serde_json::from_value(doc.clone()).unwrap();
    let outcome = engine.index_document(&request).unwrap();
    assert_eq!(outcome.wolfgang_redactions, 4);
    assert_eq!(
        engine.stats().tags,
        [
            "[redacted:api_key]",
            "[redacted:api_key] [redacted:api_key]"
        ]
    );
    for tag in [folded_only, "sk-regional-documentation", &source_only] {
        assert!(
            engine
                .query(&SearchQueryRequest {
                    query: "fox".into(),
                    tag: Some(tag.into()),
                    top_k: 1,
                })
                .is_err()
        );
        assert!(query(json!({"documents":[doc],"query":"fox","tag":tag})).is_err());
    }
    let result = query(json!({"documents":[doc],"query":"regional"})).unwrap();
    assert_eq!(result["hits"], json!([]));
}

#[test]
fn masks_are_counted_even_if_expansion_drops_the_tag() {
    let mut doc = document("a", "fox");
    doc["tags"] = json!([format!("{} a@b.co", "x".repeat(41))]);
    let mut engine = SearchEngine::empty();
    let outcome = engine
        .index_document(&serde_json::from_value(doc.clone()).unwrap())
        .unwrap();
    assert_eq!(outcome.wolfgang_redactions, 1);
    assert!(engine.stats().tags.is_empty());
    assert!(query(json!({"documents":[doc],"query":"fox"})).is_err());
}

#[test]
fn expanding_masks_cannot_replace_an_indexed_document() {
    let original = document("a", "original");
    let mut engine = SearchEngine::empty();
    let request = serde_json::from_value(original.clone()).unwrap();
    engine.index_document(&request).unwrap();
    let before = engine.stats();
    for (field, limit) in [("title", 240), ("body", MAX_SEARCH_DOC_BYTES)] {
        let mut doc = original.clone();
        let suffix = " one@example.org";
        let text = format!("{}{suffix}", "x".repeat(limit - suffix.len()));
        assert_eq!(text.len(), limit);
        doc[field] = json!(text);
        let request = serde_json::from_value(doc.clone()).unwrap();
        assert!(engine.index_document(&request).is_err(), "{field}");
        let after = engine.stats();
        assert_eq!(after.corpus_sha256, before.corpus_sha256);
        assert_eq!(after.documents, before.documents);
        assert!(query(json!({"documents":[doc],"query":"fox"})).is_err());
    }
}

#[test]
fn excess_duplicate_tags_cannot_replace_an_indexed_document() {
    let mut doc = document("a", "original");
    doc["tags"] = json!(vec!["team"; 16]);
    let mut request: SearchIndexRequest = serde_json::from_value(doc).unwrap();
    let mut engine = SearchEngine::empty();
    engine.index_document(&request).unwrap();
    let before = engine.stats();
    assert_eq!(before.tags, ["team"]);

    request.body = "replacement".into();
    for count in [17, 4096] {
        request.tags = vec!["other".into(); count];
        let packet = serde_json::to_value(&request).unwrap();
        assert!(serde_json::from_value::<SearchIndexRequest>(packet).is_err());
        assert!(engine.index_document(&request).is_err());
        let after = engine.stats();
        assert_eq!(after.corpus_sha256, before.corpus_sha256);
        assert_eq!(after.documents, before.documents);
    }
}

#[test]
fn multibyte_whitespace_after_the_only_match_keeps_it_in_the_snippet() {
    let body = format!("{}-vault\u{3000}tail", "a".repeat(60));
    let result = query(json!({"documents":[document("a", &body)],"query":"vault"})).unwrap();
    let snippet = result["selected"]["snippet"].as_str().unwrap();
    assert!(snippet.contains("vault\u{3000}tail"));
}

#[test]
fn malformed_or_excess_input_is_refused_instead_of_dropped_or_clamped() {
    let doc = document("id", "fox");
    let docs: Vec<_> = (0..65).map(|i| document(&format!("d{i}"), "fox")).collect();
    let mut invalid_tag = doc.clone();
    invalid_tag["tags"] = json!(vec!["tag"; 17]);
    let mut extra = doc.clone();
    extra["typo"] = json!(true);
    let mut blank = doc.clone();
    blank["title"] = json!(" ");
    for documents in [
        json!([["a", "fox", "body", []]]),
        json!([]),
        json!(docs),
        json!([doc, doc]),
        json!([extra]),
        json!([invalid_tag]),
        json!([blank]),
        json!([document(" space ", "fox")]),
        json!([document("id", &"x".repeat(MAX_SEARCH_DOC_BYTES + 1))]),
    ] {
        let mut run = rollout::<Index>(());
        assert!(
            run.prepare(&json!({"documents":documents}).to_string())
                .is_err()
        );
        assert!(query(json!({"documents":documents,"query":"fox"})).is_err());
    }
    for invalid in [
        json!({"documents":[doc],"query":"fox","top_k":0}),
        json!({"documents":[doc],"query":"fox","top_k":MAX_SEARCH_TOP_K+1}),
        json!({"documents":[doc],"query":"fox","top_k":1,"sort":"asc"}),
        json!({"documents":[doc],"query":"the and for"}),
        json!({"documents":[doc],"query":"fox ".repeat(33)}),
        json!({"documents":[doc],"query":"x".repeat(2049)}),
    ] {
        assert!(query(invalid).is_err());
    }
}

#[test]
fn padding_and_masking_cannot_bypass_the_packet_limit() {
    let mut run = rollout::<Index>(());
    let cap = Index::manifest().unwrap().limits().bytes();
    let short = json!({"documents":[document("a","fox")]}).to_string();
    let exact = " ".repeat(cap - short.len()) + &short;
    run.prepare(&exact).unwrap().commit().unwrap();
    assert!(matches!(
        run.prepare(&(exact + " ")),
        Err(RolloutError::Size)
    ));
    let expanded = "a@b.co ".repeat(1600);
    assert!(expanded.len() < MAX_SEARCH_DOC_BYTES);
    let docs = ["a", "b", "c"].map(|id| document(id, &expanded));
    let raw = json!({"documents":docs}).to_string();
    assert!(raw.len() < cap);
    assert!(run.prepare(&raw).is_err());
    assert_eq!(run.receipt().unwrap().revision().number(), 1);
}

#[test]
fn dense_wire_input_cannot_create_an_unbounded_index_or_result() {
    let mut run = rollout::<Index>(());
    let many = json!({"documents":vec![document("x","fox");1000]}).to_string();
    assert!(many.len() < Index::manifest().unwrap().limits().bytes());
    assert!(run.prepare(&many).is_err());
    let docs: Vec<_> = (0..64)
        .map(|i| document(&format!("d{i:02}"), &"fox ".repeat(230)))
        .collect();
    let request = json!({"documents":docs,"query":"fox","top_k":25});
    assert!(request.to_string().len() < 64 * 1024);
    let result = query(request).unwrap();
    assert_eq!(result["hits"].as_array().unwrap().len(), MAX_SEARCH_TOP_K);
    assert_eq!(result["searched_docs"], 64);
    assert_eq!(result["hits"][24]["id"], "d24");
    assert!(result.to_string().len() < 64 * 1024);
}

proptest! {
    #[test]
    fn public_tag_spellings_round_trip_through_both_filters(raw in "[Pp][a-zA-Z]{0,47}") {
        let mut doc = document("a", "fox");
        doc["tags"] = json!([raw]);
        let mut engine = SearchEngine::empty();
        engine.index_document(&serde_json::from_value(doc.clone()).unwrap()).unwrap();
        let public = engine.stats().tags.pop().unwrap();
        prop_assert_eq!(&public, &raw.to_ascii_lowercase());
        for tag in [raw, public] {
            let hit = engine.query(&SearchQueryRequest {
                query: "fox".into(), tag: Some(tag.clone()), top_k: 1,
            }).unwrap();
            prop_assert_eq!(hit.searched_docs, 1);
            let result = query(json!({"documents":[doc],"query":"fox","tag":tag})).unwrap();
            prop_assert_eq!(&result["searched_docs"], &json!(1));
        }
    }

    #[test]
    fn tag_limits_use_decoded_bytes_on_both_sides_of_masking(
        prefix in "[éa{}\\[\\] ,:]{0,48}",
        shrink in any::<bool>(),
    ) {
        let address = if shrink { "long.mailbox.with.dots@example.org" } else { "a@b.co" };
        let tag = format!("{prefix} {address}");
        let admitted = format!("{prefix} [REDACTED:EMAIL]");
        let request = json!({"documents":[document("a","fox"),
            {"id":"b","title":"Fox","body":"fox","tags":["red",tag]}]});
        let raw = serde_json::to_string_pretty(&request).unwrap()
            .replace("tags", "ta\\u0067s").replace('é', "\\u00e9");
        let mut run = rollout::<Index>(());
        prop_assert_eq!(run.prepare(&raw).is_ok(), tag.len().max(admitted.len()) <= 48);
    }

    #[test]
    fn corpus_order_and_utf8_snippet_boundaries_do_not_change_ranking(
        prefix in ".{0,80}",
        suffix in ".{0,240}",
        limit in 1usize..=MAX_SEARCH_TOP_K
    ) {
        let body=format!("{prefix} fox {suffix}");
        let a=document("a",&body);
        let b=document("b",&body);
        let search = |docs:[Value;2]|query(json!({"documents":docs,"query":"fox","top_k":limit}));
        let forward=search([a.clone(),b.clone()]);
        let reverse=search([b,a]);
        prop_assert_eq!(&forward,&reverse);
        if let Ok(result)=forward {
            let hits=result["hits"].as_array().unwrap();
            prop_assert!(hits.len()<=limit);
            if !hits.is_empty(){
                prop_assert_eq!(&hits[0]["id"],"a");
                let snippet = result["selected"]["snippet"].as_str().unwrap();
                prop_assert!(snippet.chars().count() <= 186);
                prop_assert!(snippet.to_ascii_lowercase().contains("fox"));
            }
        }
    }

    #[test]
    fn idf_rounding_matches_the_gateway(corpus in 1usize..=MAX_SEARCH_DOCS, count in 1usize..=MAX_SEARCH_DOCS) {
        let count=count.min(corpus);
        let mut engine=SearchEngine::empty();
        for i in 0..corpus {
            engine.index_document(&SearchIndexRequest {
                id:format!("d{i}"),title:"Article".to_string(),
                body:if i<count {"fox"}else{"bird"}.to_string(),tags:vec![]
            }).unwrap();
        }
        let report=engine.query(&SearchQueryRequest{query:"fox".to_string(),tag:None,top_k:1}).unwrap();
        let expected=(1.0+((corpus-count) as f64+0.5)/(count as f64+0.5)).ln();
        prop_assert_eq!(report.term_idf[0].idf,(expected * 10_000.0).round()/10_000.0);
    }
}
