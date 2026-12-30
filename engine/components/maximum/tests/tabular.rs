//! The interactive projection shares the gateway kernel and returns no raw cells.
#![cfg(feature = "tabular")]

mod support;

use lupum::view::Layer;
use lupum::{Component, Limits, RolloutError};
use maximum::tabular::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

#[test]
fn selection_and_cancellation_retain_only_statistics() {
    let mut run = rollout::<Profile>(None);
    assert_eq!(Profile::manifest().unwrap().name(), "lupum.tabular.profile");
    let input = json!({
        "csv": "id,region,units\n48151623,east,2\n10815421,west,7\n99263170,east,4",
        "filter_equals": ["region","east"],
        "anonymize_columns":["id"]
    });
    let receipt = run.prepare(&input.to_string()).unwrap().commit();
    let first = receipt.revision().clone();
    let public: Value = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!(
        public,
        json!({
            "rows":3,"matched":2,"columns":3,"column":0,"present":2,
            "missing":0,"distinct":2,"min":null,"max":null,"mean":null
        })
    );
    assert_eq!(run.scene().layers()[0], Layer::Metric("Matched rows", 2.0));
    drop(run.prepare(r#"{"csv":"elsewhere\nfresh"}"#).unwrap());
    let numeric = run.select(&first, 0, 2).unwrap().commit();
    for private in [
        "48151623", "10815421", "99263170", "region", "units", "east", "west",
    ] {
        assert!(!numeric.json().contains(private));
    }
    let column: ColumnSummary = serde_json::from_str(numeric.json()).unwrap();
    assert_eq!(column.mean, Some(3.0));
    assert_eq!(column.min, Some(2.0));
    assert_eq!(column.max, Some(4.0));
    assert!(matches!(run.select(&first, 0, 0), Err(RolloutError::Stale)));
}

#[test]
fn sparse_thirty_gigabyte_shape_is_refused_before_building_a_profile() {
    let rows = MAX_TABULAR_ROWS;
    let columns = (MAX_TABULAR_BYTES - 2 * rows) / 2;
    let csv = "a,".repeat(columns - 1) + "b\n" + &"1\n".repeat(rows);
    assert_eq!(csv.len(), MAX_TABULAR_BYTES);
    assert_eq!(rows as u64 * columns as u64 * 24, 30_857_280_000);
    let mut run = rollout::<Profile>(None);
    assert!(matches!(
        run.prepare(&json!({"csv":csv}).to_string()),
        Err(RolloutError::Compute(ProfileError::Header))
    ));
    assert!(run.receipt().is_none());
    let exact = "x,".repeat(MAX_PROFILE_COLUMNS - 1) + "x\n1";
    let receipt = run
        .prepare(&json!({"csv":exact}).to_string())
        .unwrap()
        .commit();
    let pid = receipt.revision().clone();
    let final_cell = run
        .select(&pid, 0, (MAX_PROFILE_COLUMNS - 1) as u32)
        .unwrap()
        .commit();
    let result: ColumnSummary = serde_json::from_str(final_cell.json()).unwrap();
    assert_eq!(result.missing, 1);
}

#[test]
fn decimal_summaries_settle_under_serde_json_feature_unification() {
    let mut run = rollout::<Profile>(None);
    let receipt = run.prepare(r#"{"csv":"n\n1.25\n2.5"}"#).unwrap().commit();
    let summary: ColumnSummary = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!(
        (summary.min, summary.max, summary.mean),
        (Some(1.25), Some(2.5), Some(1.875))
    );
    let wire: Value = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!(wire["mean"], 1.875);
    assert!(wire.get("stats").is_none());
}

#[test]
fn empty_anonymization_names_still_consume_work() {
    let input = json!({"csv":",","anonymize_columns":vec!["";MAX_PROFILE_COLUMNS]}).to_string();
    let limited = |work| {
        let limits = Limits::new(1, work, 1 << 20).unwrap();
        support::rollout_with_limits::<Profile>(None, limits)
    };
    let mut small = limited(2);
    assert!(matches!(small.prepare(&input), Err(RolloutError::Budget)));
    assert!(small.receipt().is_none());
    let mut enough = limited(2 + MAX_PROFILE_COLUMNS as u32);
    let receipt = enough.prepare(&input).unwrap().commit();
    let summary: ColumnSummary = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!((summary.columns, summary.rows), (2, 0));
}

#[test]
fn bound_exclusion_list_before_admitting_arrays_and_preserve_the_last_result() {
    let mut run = rollout::<Profile>(None);
    let exact = json!({"csv":"id\n1","anonymize_columns":vec!["id";MAX_PROFILE_COLUMNS]});
    let current = run
        .prepare(&exact.to_string())
        .unwrap()
        .commit()
        .revision()
        .clone();
    for bad in [
        json!(["id\n1", null, []]),
        json!({"csv":"id\n1","anonymize_columns":vec!["id";MAX_PROFILE_COLUMNS+1]}),
        json!({"csv":"id\n1","anonymize_column":["id"]}),
        json!({"csv":"id\n1","anonymize_columns":["wrong"]}),
        json!({"csv":"x,id\n1,2\n3","anonymize_columns":["id"],"filter_equals":["x","1"]}),
        json!({"csv":"id,x\n2,3,4"}),
        json!({"csv":"id\n\"1\"x"}),
    ] {
        assert!(run.prepare(&bad.to_string()).is_err());
        assert_eq!(run.receipt().unwrap().revision(), &current);
    }

    let large = run
        .prepare(&json!({"csv":"id\n1e308\n1e308"}).to_string())
        .unwrap()
        .commit();
    let summary: ColumnSummary = serde_json::from_str(large.json()).unwrap();
    assert_eq!(summary.min, Some(1e308));
    assert_eq!(summary.max, Some(1e308));
    assert_eq!(summary.mean, Some(1e308));
}

proptest! {
    #[test]
    fn statistics_follow_the_gateway_for_sparse_rows(rows in prop::collection::vec((0..100u16,prop::option::of(-50..50i32)),0..20)) {
        let mut csv=String::from("key,n\n");
        for (k,v) in &rows {
            csv.push_str(&k.to_string());
            if let Some(n)=v { csv.push_str(&format!(",{n}")); }
            csv.push('\n');
        }
        let result = analyze_tabular(&TabularAnalyzeRequest {csv:csv.clone(),group_by:None,metric_column:None,filter_equals:None,anonymize_columns:vec![]}).unwrap();
        let mut run=rollout::<Profile>(None);
        let rev=run.prepare(&json!({"csv":csv}).to_string()).unwrap().commit().revision().clone();
        let shown=run.select(&rev,0,1).unwrap().commit();
        let column:ColumnSummary=serde_json::from_str(shown.json()).unwrap();
        let legacy=&result.columns[1];
        let numbers: Vec<i32> = rows.iter().filter_map(|(_, n)| *n).collect();
        let expected = (!numbers.is_empty()).then(|| {
            let mean = f64::from(numbers.iter().sum::<i32>()) / numbers.len() as f64;
            (mean * 10_000.0).round() / 10_000.0
        });
        prop_assert_eq!(column.present, numbers.len());
        prop_assert_eq!(column.missing, rows.len() - numbers.len());
        prop_assert_eq!(column.distinct, numbers.iter().collect::<std::collections::BTreeSet<_>>().len());
        prop_assert_eq!(column.min, numbers.iter().min().copied().map(f64::from));
        prop_assert_eq!(column.max, numbers.iter().max().copied().map(f64::from));
        prop_assert_eq!(column.mean, expected);
        prop_assert_eq!(column.present,legacy.non_null_count);
        prop_assert_eq!(column.missing,legacy.null_count);
        prop_assert_eq!(column.distinct,legacy.distinct_count);
        prop_assert_eq!(column.mean,legacy.mean);
    }

    #[test]
    fn gateway_rounding_remains_bit_exact(bits in any::<u64>()) {
        let n=f64::from_bits(bits);
        prop_assume!(n.is_finite());
        let req=TabularAnalyzeRequest {
             csv:format!("n\n{n}"),group_by:None,metric_column:None,filter_equals:None,anonymize_columns:vec![]
        };
        let column=&analyze_tabular(&req).unwrap().columns[0];
        let expected = if n.abs() >= (1_u64 << 52) as f64 {
            n
        } else {
            (n*10_000.).round()/10_000.
        };
        prop_assert_eq!(column.min.unwrap().to_bits(), expected.to_bits());
    }
}
