//! Bounded BM25 ranking through a revisioned native rollout.
#![cfg(feature = "search")]

mod support;

use lupum::{Component, RolloutError};
use maximum::search::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

fn document(id: &str, body: &str) -> Value {
    json!({"id":id,"title":"Article","body":body})
}

fn query(request: Value) -> Result<Value, RolloutError<SearchError>> {
    let mut session = rollout::<Query>(None);
    let receipt = session.prepare(&request.to_string())?.commit();
    Ok(serde_json::from_str(receipt.json()).unwrap())
}

#[test]
fn documents_live_for_one_call_and_ties_use_id_order() {
    let documents = [document("b", "red fox"), document("a", "red fox")];
    let mut index = rollout::<Index>(());
    let snapshot = index
        .prepare(&json!({"documents":documents}).to_string())
        .unwrap()
        .commit();
    assert!(!snapshot.json().contains("fox"));
    let summary: IndexSummary = serde_json::from_str(snapshot.json()).unwrap();
    assert_eq!(summary.total_docs, 2);
    let mut session = rollout::<Query>(None);
    let found = session
        .prepare(&json!({"documents":documents,"query":"fox"}).to_string())
        .unwrap()
        .commit();
    let first = found.revision().clone();
    let result: Ranking = serde_json::from_str(found.json()).unwrap();
    assert_eq!(result.corpus_sha256, summary.corpus_sha256);
    assert_eq!(result.hits[0].id, "a");
    assert_eq!(result.hits[1].id, "b");
    assert_eq!(result.selected.unwrap().rank, 0);
    let other = json!({"documents":[document("c","blue sky")],"query":"fox"}).to_string();
    drop(session.prepare(&other).unwrap());
    drop(session.select(&first, 0, 1).unwrap());
    assert_eq!(session.scene().controls()[0].selected, 0);
    let selected = session.select(&first, 0, 1).unwrap().commit();
    let second = selected.revision().clone();
    let result: Ranking = serde_json::from_str(selected.json()).unwrap();
    assert_eq!(result.selected.unwrap().rank, 1);
    assert!(matches!(
        session.select(&first, 0, 0),
        Err(RolloutError::Stale)
    ));
    assert!(session.select(&second, 0, 2).is_err());
    let empty = session.prepare(&other).unwrap().commit();
    let current = empty.revision().clone();
    let result: Ranking = serde_json::from_str(empty.json()).unwrap();
    assert!(result.hits.is_empty() && result.selected.is_none());
    assert_eq!(result.searched_docs, 1);
    assert!(session.scene().controls().is_empty());
    assert!(session.select(&current, 0, 0).is_err());
}

#[test]
fn no_raw_spans_or_derived_hashes_survive_ranking_or_selection() {
    let probe = |email: &str| {
        let mut run = rollout::<Query>(None);
        let documents = ["a", "b"].map(|id| {
            json!({
                "id":id, "title":format!("Fox {email}"),
                "body":format!("fox {email} 4111 1111 1111 1111"),"tags":[email]
            })
        });
        let args = json!({"documents":documents,"query":format!("fox {email}")});
        let found = run.prepare(&args.to_string()).unwrap().commit();
        let first = found.revision().clone();
        let visible = found.json().to_owned();
        let second = run.select(&first, 0, 1).unwrap().commit().json().to_owned();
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
            .json()
            .to_owned();
        let mut run = rollout::<Query>(None);
        let request = json!({"documents":documents,"query":format!("fox {email}")})
            .to_string()
            .replace('@', "\\u0040");
        let first = run.prepare(&request).unwrap().commit();
        let revision = first.revision().clone();
        let ranked = first.json().to_owned();
        let selected = run
            .select(&revision, 0, 1)
            .unwrap()
            .commit()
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
        {"id":"a","title":"Fox","body":"red","tags":["one@example.org","north"]},
        {"id":"b","title":"Fox","body":"blue","tags":["two@example.org","south"]}
    ]);
    for tag in ["one@example.org", "[REDACTED:EMAIL]", "4111 1111 1111 1111"] {
        assert!(query(json!({"documents":docs,"query":"fox","tag":tag})).is_err());
    }
    let result = query(json!({"documents":docs,"query":"fox","tag":" NoRtH "})).unwrap();
    assert_eq!(result["searched_docs"], 1);
    assert_eq!(result["hits"][0]["id"], "a");
    assert!(!result.to_string().contains("example.org"));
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
    run.prepare(&exact).unwrap().commit();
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
                prop_assert!(result["selected"]["snippet"].as_str().unwrap().chars().count()<=186);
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
