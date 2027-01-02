//! The interactive projection shares the gateway kernel and returns no raw cells.
#![cfg(feature = "tabular")]

mod selection;
mod support;

use lupum::{
    CancelSignal,
    viewport::{Action, SceneError},
};
use selection::{check_committed, publish};

use lupum::{Limits, Operation, RolloutError};
use maximum::tabular::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

fn interactive() -> lupum::Rollout<Profile> {
    selection::session::<Profile>(None, Profile::extract, Profile::choice())
}

#[test]
fn unsupported_framing_cannot_replace_a_committed_selection() {
    let input = json!({"csv":"x,y\n3,4"}).to_string();
    let mut run = interactive();
    let first = publish(run.prepare(&input).unwrap()).revision().clone();
    for request in selection::unsupported_requests() {
        run = run.require_presentation(request);
        assert!(matches!(
            run.present(&request, &mut 33, CancelSignal::NEVER),
            Err(RolloutError::Compute(ProfileError::Scene(
                SceneError::Unsupported
            )))
        ));
        let pending = run.interact(&first, 0, Action::Choice(1)).unwrap();
        assert!(matches!(
            pending.stage_presentation(&request, &mut 33, CancelSignal::NEVER),
            Err(RolloutError::Compute(ProfileError::Scene(
                SceneError::Unsupported
            )))
        ));
        assert_eq!(run.receipt().unwrap().revision(), &first);
        check_committed(&run, 0);
    }
}

#[test]
fn selection_and_cancellation_retain_only_statistics() {
    let mut run = interactive();
    assert_eq!(Profile::manifest().unwrap().name(), "lupum.tabular.profile");
    let input = json!({
        "csv": "id,region,units\n48151623,east,2\n10815421,west,7\n99263170,east,4\n77554499,east,",
        "filter_equals": ["region","east"],
        "anonymize_columns":["id"]
    });
    let receipt = publish(run.prepare(&input.to_string()).unwrap());
    let first = receipt.revision().clone();
    let public: Value = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!(
        public,
        json!({
            "rows":4,"matched":3,"columns":3,"column":0,"present":3,
            "missing":0,"distinct":3,"min":null,"max":null,"mean":null
        })
    );
    check_committed(&run, 0);
    let scene = run.displayed().unwrap();
    assert_eq!(
        scene.labels().collect::<Vec<_>>(),
        [
            "Present / missing",
            "1",
            "1",
            "Matched / distinct",
            "1",
            "1",
            "Column"
        ]
    );
    assert!(matches!(
        run.prepare(r#"{"Column":2}"#),
        Err(RolloutError::Input)
    ));
    drop(run.prepare(r#"{"csv":"elsewhere\nfresh"}"#).unwrap());
    let numeric = publish(run.interact(&first, 0, Action::Choice(2)).unwrap());
    for private in [
        "48151623", "10815421", "99263170", "77554499", "region", "units", "east", "west",
    ] {
        assert!(!numeric.json().contains(private));
    }
    let column: ColumnSummary = serde_json::from_str(numeric.json()).unwrap();
    check_committed(&run, 2);
    let scene = run.displayed().unwrap();
    assert_eq!(
        selection::bars(scene, 0),
        &[column.present as f32, column.missing as f32]
    );
    assert_eq!(
        selection::bars(scene, 1),
        &[column.matched as f32, column.distinct as f32]
    );
    assert_eq!((column.present, column.missing, column.distinct), (2, 1, 2));
    assert_eq!(column.mean, Some(3.0));
    assert_eq!(column.min, Some(2.0));
    assert_eq!(column.max, Some(4.0));
    assert!(matches!(
        run.interact(&first, 0, Action::Choice(0)),
        Err(RolloutError::Stale)
    ));
}

#[test]
fn sparse_thirty_gigabyte_shape_is_refused_before_building_a_profile() {
    let rows = MAX_TABULAR_ROWS;
    let columns = (MAX_TABULAR_BYTES - 2 * rows) / 2;
    let csv = "a,".repeat(columns - 1) + "b\n" + &"1\n".repeat(rows);
    assert_eq!(csv.len(), MAX_TABULAR_BYTES);
    assert_eq!(rows as u64 * columns as u64 * 24, 30_857_280_000);
    let mut run = interactive();
    assert!(matches!(
        run.prepare(&json!({"csv":csv}).to_string()),
        Err(RolloutError::Compute(ProfileError::Header))
    ));
    assert!(run.receipt().is_none());
    let exact = "x,".repeat(MAX_PROFILE_COLUMNS - 1) + "x\n1";
    let receipt = publish(run.prepare(&json!({"csv":exact}).to_string()).unwrap());
    let pid = receipt.revision().clone();
    let final_cell = publish(
        run.interact(&pid, 0, Action::Choice((MAX_PROFILE_COLUMNS - 1) as u32))
            .unwrap(),
    );
    let result: ColumnSummary = serde_json::from_str(final_cell.json()).unwrap();
    assert_eq!(result.missing, 1);
}

#[test]
fn decimal_summaries_settle_under_serde_json_feature_unification() {
    let mut run = rollout::<Profile>(None);
    let receipt = run
        .prepare(r#"{"csv":"n\n1.25\n2.5"}"#)
        .unwrap()
        .commit()
        .unwrap();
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
    let mut enough = limited(2 + MAX_PROFILE_COLUMNS as u64);
    let receipt = enough.prepare(&input).unwrap().commit().unwrap();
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
        .unwrap()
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
        .commit()
        .unwrap();
    let summary: ColumnSummary = serde_json::from_str(large.json()).unwrap();
    assert_eq!(summary.min, Some(1e308));
    assert_eq!(summary.max, Some(1e308));
    assert_eq!(summary.mean, Some(1e308));
}

fn grouped_metric(values: &[f64]) -> TabularAnalyzeRequest {
    use std::fmt::Write;

    let mut csv = String::from("group,n\n");
    for value in values {
        writeln!(csv, "a,{value:e}").unwrap();
    }
    TabularAnalyzeRequest {
        csv,
        group_by: Some("group".into()),
        metric_column: Some("n".into()),
        filter_equals: None,
        anonymize_columns: vec![],
    }
}

#[test]
fn extreme_cancellation_preserves_group_totals_and_column_means() {
    let large = 1e308;
    for small in [None, Some(-7.0), Some(7.0)] {
        let mut values = vec![large, large, large, -large, -large, -large];
        if let Some(value) = small {
            values.insert(1, value);
        }
        let remainder = small.unwrap_or_default();
        let report = analyze_tabular(&grouped_metric(&values)).unwrap();
        let group = &report.groups[0];
        assert_eq!(group.sum, Some(remainder));
        assert_eq!(group.avg, Some(remainder / values.len() as f64));
        assert_eq!(report.columns[1].mean, group.avg);
    }
}

#[test]
fn overflowing_group_sum_is_refused_even_when_the_column_mean_is_finite() {
    for value in [f64::MAX, f64::MIN] {
        let mut request = grouped_metric(&[value; 3]);
        assert_eq!(analyze_tabular(&request).unwrap_err(), "group sum overflow");
        request.group_by = None;
        let report = analyze_tabular(&request).unwrap();
        assert_eq!(report.columns[1].mean, Some(value));
    }
}

#[test]
fn grouped_overflow_rounds_once_regardless_of_row_order() {
    // MAX plus half an ulp rounds to infinity. Any negative residual breaks the tie.
    let half_ulp = f64::from_bits((1023 + 970) << 52);
    let small = f64::from_bits((1023 + 917) << 52);
    let least = f64::from_bits(1);
    for sign in [1.0, -1.0] {
        for residual in [-small, -least, 0.0, least, small] {
            let [a, b, c] = [sign * f64::MAX, sign * half_ulp, sign * residual];
            for permutation in [
                [a, b, c],
                [a, c, b],
                [b, a, c],
                [b, c, a],
                [c, a, b],
                [c, b, a],
            ] {
                let report = analyze_tabular(&grouped_metric(&permutation));
                if residual < 0.0 {
                    let report = report.expect("below the overflow threshold");
                    assert_eq!(report.groups[0].sum, Some(a));
                    assert_eq!(report.groups[0].avg, report.columns[1].mean);
                } else {
                    assert_eq!(report.unwrap_err(), "group sum overflow");
                }
            }
        }
    }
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
        let mut run=interactive();
        let rev=publish(run.prepare(&json!({"csv":csv}).to_string()).unwrap()).revision().clone();
        let shown=publish(run.interact(&rev, 0, Action::Choice(1)).unwrap());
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
