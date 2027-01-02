//! Exact schedules and floating-point statement checks are separate operations.
#![cfg(feature = "finance")]

mod support;

use lupum::RolloutError;
use maximum::finance::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

#[test]
fn discounts_each_cash_flow_for_its_own_term_and_rounds_only_the_total() {
    for (flows, bps, expected, rounded) in [
        (vec![11_000_i64, 12_100], 1_000, 20_000_i64, false),
        (vec![3], 2_000, 2, true),
        (vec![9], 2_000, 8, true),
        (vec![-3], 2_000, -2, true),
        (vec![-9], 2_000, -8, true),
        (vec![3, -3], 2_000, 0, true),
        (vec![99_999_999_999; 5], 0, 499_999_999_995, false),
        (vec![-99_999_999_999; 5], 0, -499_999_999_995, false),
    ] {
        let mut session = rollout::<PresentValue>(());
        let input = json!({"cash_flows_minor":flows,"discount_bps":bps}).to_string();
        let receipt = session.prepare(&input).unwrap().commit().unwrap();
        let actual: Discounted = serde_json::from_str(receipt.json()).unwrap();
        assert_eq!(
            actual,
            Discounted {
                present_value_minor: expected,
                rounded
            }
        );
    }
}

#[test]
fn fractional_minor_units_out_of_range_rates_and_extra_years_are_refused() {
    let mut session = rollout::<PresentValue>(());
    let prior = session
        .prepare(r#"{"cash_flows_minor":[1],"discount_bps":0}"#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    for args in [
        json!([[11_000], 1_000]),
        json!({"cash_flows_minor":[1.1],"discount_bps":3}),
        json!({"cash_flows_minor":[],"discount_bps":1}),
        json!({"cash_flows_minor":[1],"discount_bps":4001}),
        json!({"cash_flows_minor":[1],"discount_bps":-1}),
        json!({"cash_flows_minor":[1],"discount_bps":0.25}),
        json!({"cash_flows_minor":[100_000_000_000_i64],"discount_bps":0}),
        json!({"cash_flows_minor":[i64::MIN],"discount_bps":0}),
        json!({"cash_flows_minor":[1,2,3,4,5,6],"discount_bps":0}),
        json!({"cash_flows_minor":vec![0;25_000],"discount_bps":1}),
        json!({"cash_flows_minor":[1],"discount_bps":0,"rounding":"down"}),
    ] {
        assert!(session.prepare(&args.to_string()).is_err());
        assert_eq!(session.receipt().unwrap().revision(), &prior);
    }
    assert_eq!(present_value(&[0; 6], 0), Err(FinanceError::Horizon));
    assert_eq!(present_value(&[i64::MIN], 0), Err(FinanceError::Amount));
    assert_eq!(present_value(&[1], 4_001), Err(FinanceError::Rate));
}

fn analyze(input: &Value) -> Result<Value, RolloutError<FinanceError>> {
    let mut session = rollout::<Analyze>(());
    let receipt = session.prepare(&input.to_string())?.commit()?;
    Ok(serde_json::from_str(receipt.json()).unwrap())
}

#[test]
fn builtin_statements_reproduce_the_original_gateway_valuation() {
    let result = analyze(&json!(builtin_financial_sample())).unwrap();
    assert_eq!(result["ratios"]["revenue_cagr"], 0.2296);
    assert_eq!(result["dcf_enterprise_value"], 3_454.462);
    assert_eq!(result["dcf_equity_value"], 3_609.462);
    assert_eq!(result["dcf_per_share"], 70.774);
    assert_eq!(result["residual_income_per_share"], 44.164);
    assert_eq!(result["blended_intrinsic_per_share"], 57.469);
    assert_eq!(result["margin_of_safety"], 0.2692);
    assert_eq!(
        result["valuation_certificate_sha256"],
        "b12f083b6ef0d1ef3df8d6f6409deae99edc60b41da00bd75254358ce6004c99"
    );
}

#[test]
fn residual_income_floor_distinguishes_finite_losses_from_overflow() {
    let mut request = builtin_financial_sample();
    request.periods.truncate(1);
    request.periods[0].net_income = -1e304;
    let report = analyze_financials(&request).expect("representable loss");
    assert_eq!(report.residual_income_per_share, 0.0);

    for income in [1e308, -1e308] {
        request.periods[0].net_income = income;
        assert!(analyze_financials(&request).is_err(), "{income}");
    }
}

#[test]
fn invested_capital_overflow_cannot_be_hidden_by_the_roic_divisor() {
    let mut request = builtin_financial_sample();
    request.periods.truncate(1);
    for amount in [1e308, -1e308] {
        request.periods[0].total_debt = amount;
        request.periods[0].total_equity = amount;
        assert!(analyze_financials(&request).is_err(), "{amount}");
    }
}

#[test]
fn optional_share_price_must_be_finite_when_provided() {
    let mut request = builtin_financial_sample();
    request.current_share_price = None;
    let report = analyze_financials(&request).unwrap();
    assert!(report.margin_of_safety.is_none());
    for price in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        request.current_share_price = Some(price);
        assert!(analyze_financials(&request).is_err(), "{price}");
    }
}

#[test]
fn the_statement_model_preserves_the_gateway_report_and_checks_annual_spacing() {
    let request = builtin_financial_sample();
    let trusted = analyze_financials(&request).unwrap();
    let input = json!(request);
    let result = analyze(&input).unwrap();
    assert_eq!(result, json!(trusted));
    for year in [0, 2023, 2025, 2026, 65535] {
        let mut invalid = input.clone();
        invalid["periods"][1]["fiscal_year"] = json!(year);
        assert!(matches!(
            analyze(&invalid),
            Err(RolloutError::Compute(FinanceError::Year))
        ));
    }
    let mut years = input;
    years["periods"] = Value::Array(
        (0..20)
            .map(|i| {
                let mut p = json!(request.periods[0]);
                p["fiscal_year"] = json!(2000 + i);
                p
            })
            .collect(),
    );
    let report = analyze(&years).unwrap();
    assert_eq!(report["accounting_checks"].as_array().unwrap().len(), 20);
    let mut next = json!(request.periods[0]);
    next["fiscal_year"] = json!(2020);
    years["periods"].as_array_mut().unwrap().push(next);
    assert!(analyze(&years).is_err());
}

#[test]
fn expenses_are_nonnegative_in_every_year_and_refusal_preserves_the_valuation() {
    let mut session = rollout::<Analyze>(());
    let sample = json!(builtin_financial_sample());
    for year in 0..sample["periods"].as_array().unwrap().len() {
        for field in ["capex", "interest_expense"] {
            let mut input = sample.clone();
            input["periods"][year][field] = json!(0);
            let receipt = session
                .prepare(&input.to_string())
                .unwrap()
                .commit()
                .unwrap();
            let revision = receipt.revision().clone();
            input["periods"][year][field] = json!(-0.01);
            assert!(matches!(
                session.prepare(&input.to_string()),
                Err(RolloutError::Compute(FinanceError::Amount))
            ));
            assert_eq!(session.receipt().unwrap().revision(), &revision);
        }
    }
}

#[test]
fn no_masked_entity_nonfinite_valuation_or_unknown_nested_setting_is_accepted() {
    let sample = json!(builtin_financial_sample());
    let mut positional = sample.clone();
    positional["periods"][0] = json!([
        2023, 420, 96, 88, 4.5, 66, 94, 18, 115, 540, 190, 350, 95, 50
    ]);
    assert!(matches!(analyze(&positional), Err(RolloutError::Input)));
    for (name, value) in [
        ("entity_name", json!("test@example.org")),
        ("entity_name", json!("4111 1111 1111 1111")),
        ("wacc", json!(0.0349)),
        ("terminal_growth", json!(0.12)),
        ("tax_rate", json!(0.61)),
        ("current_share_price", json!(0.0)),
    ] {
        let mut invalid = sample.clone();
        invalid[name] = value;
        assert!(analyze(&invalid).is_err(), "{name}");
    }
    for (name, value) in [
        ("revenue", json!(1e-250)),
        ("diluted_shares", json!(1e-250)),
        ("operating_cash_flow", json!(f64::MAX)),
        ("total_assets", Value::Null),
        ("extra", json!(false)),
    ] {
        let mut invalid = sample.clone();
        invalid["periods"][0][name] = value;
        assert!(analyze(&invalid).is_err(), "{name}");
    }
    let mut session = rollout::<Analyze>(());
    let mut template = sample;
    template["wacc"] = json!("RATE");
    for token in ["1e400", "NaN", "Infinity", "-Infinity"] {
        let raw = template.to_string().replace(r#""RATE""#, token);
        assert!(session.prepare(&raw).is_err());
    }
    for value in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        let mut model = builtin_financial_sample();
        model.periods[0].revenue = value;
        assert_eq!(
            Statements(model).analyze().unwrap_err(),
            FinanceError::Amount
        );
    }
}

proptest! {
    #[test]
    fn nearest_minor_unit_matches_the_sum_of_individually_discounted_fractions(
        flows in prop::collection::vec(-99_999_999_999_i64..=99_999_999_999,1..=5),
        bps in 0_u16..=4000,
    ) {
        const BASIS:i128=10_000;
        let rate = BASIS + i128::from(bps);
        let count = flows.len() as u32;
        let den = rate.pow(count);
        let exact: i128 = flows.iter().enumerate().map(|(i,v)| {
            let year = i as u32 + 1;
            i128::from(*v) * BASIS.pow(year) * rate.pow(count-year)
        }).sum();
        let result = present_value(&flows,bps).unwrap();
        let error = (den * i128::from(result.present_value_minor) - exact).abs();
        prop_assert!(2 * error <= den);
        if 2 * error == den {
            prop_assert_eq!(result.present_value_minor%2,0);
        }
        prop_assert_eq!(result.rounded,error>0);
    }
}
