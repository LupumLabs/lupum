//! Bounded cash-flow schedules and checked annual statement inputs.

use super::{
    FinancialAnalysisReport, FinancialAnalysisRequest, FinancialPeriod, analyze_financials,
    default_stage1_growth, default_tax_rate, default_terminal_growth, default_wacc,
};
use crate::input::Object;
use alloc::{string::String, vec::Vec};
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Deserializer, Serialize};

/// Discount a signed schedule and round once at the end.
pub struct PresentValue;

/// Run the five-year statement model on one to twenty consecutive years.
pub struct Analyze;

/// A schedule of year-end payments in one currency's minor units.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CashFlows {
    /// One to five signed payments, earliest first.
    #[serde(deserialize_with = "crate::input::list::<_, _, 5>")]
    pub cash_flows_minor: Vec<i64>,
    /// Annual rate in the inclusive range 0 through 4,000 basis points.
    pub discount_bps: u16,
}

/// Final aggregate value in the same units as the payments.
#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Discounted {
    /// Present value rounded to nearest, with ties to even.
    pub present_value_minor: i64,
    /// Whether the exact total had a fractional minor unit.
    pub rounded: bool,
}

const BASIS: i128 = 10_000;
// Even the largest undiscounted total has fewer than 13 digits, so it
// cannot be mistaken for a payment card by the host's output policy.
const MAX_FLOW: u64 = 99_999_999_999;

/// Discount up to five payments of at most 99,999,999,999 minor units each.
/// All additions use rational values with a shared denominator. Negative
/// half units use the same nearest-even rule as positive half units.
pub fn present_value(flows: &[i64], discount_bps: u16) -> Result<Discounted, FinanceError> {
    if !(1..=5).contains(&flows.len()) {
        return Err(FinanceError::Horizon);
    }
    if discount_bps > 4_000 {
        return Err(FinanceError::Rate);
    }
    if flows.iter().any(|v| v.unsigned_abs() > MAX_FLOW) {
        return Err(FinanceError::Amount);
    }

    // Each reverse step moves the remaining sum and this payment back
    // one year. No intermediate cash flow is rounded.
    let rate = BASIS + i128::from(discount_bps);
    let (mut num, mut den) = (0_i128, 1_i128);
    for &flow in flows.iter().rev() {
        num = i128::from(flow)
            .checked_mul(den)
            .and_then(|payment| num.checked_add(payment))
            .and_then(|sum| sum.checked_mul(BASIS))
            .ok_or(FinanceError::Overflow)?;
        den = den.checked_mul(rate).ok_or(FinanceError::Overflow)?;
    }
    let floor = num.div_euclid(den);
    let rem = num.rem_euclid(den);
    let round_up = rem > den - rem || (rem == den - rem && floor % 2 != 0);
    let value = floor + i128::from(round_up);
    Ok(Discounted {
        present_value_minor: i64::try_from(value).map_err(|_| FinanceError::Overflow)?,
        rounded: rem != 0,
    })
}

impl Component for PresentValue {
    type State = ();
    type Input = Object<CashFlows>;
    type Output = Discounted;
    type Error = FinanceError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.finance.present_value",
            CapabilitySet::EMPTY,
            Limits::new(32, 192, 1024)?,
        )
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Discounted>, FinanceError> {
        let Event::Run(Object(input)) = event else {
            return Err(FinanceError::Control);
        };
        work.charge(5).map_err(|_| FinanceError::Budget)?;
        let value = present_value(&input.cash_flows_minor, input.discount_bps)?;
        Ok(Step::new((), value))
    }

    fn view(value: &Discounted, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        // Five bounded payments fit exactly in the f64 significand.
        frame.metric(
            "Present value in minor units",
            value.present_value_minor as f64,
        )?;
        frame.metric("Rounded", u8::from(value.rounded).into())
    }
}

/// The component rejects unknown fields and surplus periods on decode.
/// The existing gateway request continues to accept extension fields.
#[derive(Deserialize)]
#[serde(transparent)]
pub struct Statements(#[serde(with = "ClosedRequest")] pub FinancialAnalysisRequest);

#[derive(Deserialize)]
#[serde(remote = "FinancialAnalysisRequest", deny_unknown_fields)]
struct ClosedRequest {
    entity_name: String,
    #[serde(deserialize_with = "periods")]
    periods: Vec<FinancialPeriod>,
    #[serde(default = "default_wacc")]
    wacc: f64,
    #[serde(default = "default_stage1_growth")]
    stage1_growth: f64,
    #[serde(default = "default_terminal_growth")]
    terminal_growth: f64,
    #[serde(default = "default_tax_rate")]
    tax_rate: f64,
    current_share_price: Option<f64>,
}

fn periods<'de, D: Deserializer<'de>>(de: D) -> Result<Vec<FinancialPeriod>, D::Error> {
    #[derive(Deserialize)]
    #[serde(transparent)]
    struct Period(#[serde(with = "ClosedPeriod")] FinancialPeriod);

    #[derive(Deserialize)]
    #[serde(remote = "FinancialPeriod", deny_unknown_fields)]
    struct ClosedPeriod {
        fiscal_year: u16,
        revenue: f64,
        cogs: f64,
        ebit: f64,
        interest_expense: f64,
        net_income: f64,
        operating_cash_flow: f64,
        capex: f64,
        cash: f64,
        total_assets: f64,
        total_liabilities: f64,
        total_equity: f64,
        total_debt: f64,
        diluted_shares: f64,
    }

    Ok(crate::input::list::<_, Object<Period>, 20>(de)?
        .into_iter()
        .map(|Object(Period(row))| row)
        .collect())
}

const MAX_AMOUNT: f64 = 1e12;
const MIN_DIVISOR: f64 = 1e-6;

impl Statements {
    /// Check model assumptions before running the floating-point valuation.
    pub fn analyze(&self) -> Result<FinancialAnalysisReport, FinanceError> {
        let request = &self.0;
        if !(1..=20).contains(&request.periods.len()) {
            return Err(FinanceError::Horizon);
        }
        if request.entity_name.len() > 80
            || request.entity_name.trim().is_empty()
            || !beowulf::mask_sensitive_text(&request.entity_name, true)
                .redactions
                .is_empty()
        {
            return Err(FinanceError::Entity);
        }
        if request
            .current_share_price
            .is_some_and(|p| !p.is_finite() || p <= 0.0 || p > MAX_AMOUNT)
            || request.periods.iter().any(|p| {
                p.values()
                    .into_iter()
                    .any(|v| !v.is_finite() || v.abs() > MAX_AMOUNT)
                    || p.capex < 0.0
                    || p.interest_expense < 0.0
                    || p.revenue < MIN_DIVISOR
                    || p.total_assets < MIN_DIVISOR
                    || p.diluted_shares < MIN_DIVISOR
            })
        {
            return Err(FinanceError::Amount);
        }
        // CAGR uses the number of periods, so missing years change its exponent.
        if request
            .periods
            .iter()
            .any(|p| !(1..=9999).contains(&p.fiscal_year))
            || request
                .periods
                .windows(2)
                .any(|pair| pair[0].fiscal_year + 1 != pair[1].fiscal_year)
        {
            return Err(FinanceError::Year);
        }
        analyze_financials(request).map_err(|_| FinanceError::Model)
    }
}

impl Component for Analyze {
    type State = ();
    type Input = Object<Statements>;
    type Output = FinancialAnalysisReport;
    type Error = FinanceError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.finance.analyze",
            CapabilitySet::EMPTY,
            Limits::new(16, 1280, 64 * 1024)?,
        )
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), FinancialAnalysisReport>, FinanceError> {
        let Event::Run(Object(request)) = event else {
            return Err(FinanceError::Control);
        };
        // At most 20 statements and eleven five-year projections including the grid.
        work.charge(75).map_err(|_| FinanceError::Budget)?;
        Ok(Step::new((), request.analyze()?))
    }

    fn view(value: &FinancialAnalysisReport, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("DCF per share", value.dcf_per_share)?;
        frame.metric("Residual income per share", value.residual_income_per_share)?;
        let flows: Vec<_> = value
            .accounting_checks
            .iter()
            .map(|p| p.free_cash_flow)
            .collect();
        frame.plot("Annual free cash flow", Plot::Bars, &flows)
    }
}

/// Redacted financial input and arithmetic refusals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FinanceError {
    /// Empty or excessive schedule.
    Horizon,
    /// Out-of-range rate.
    Rate,
    /// Invalid issuer label.
    Entity,
    /// Invalid or nonconsecutive years.
    Year,
    /// Nonfinite, out-of-range or invalid monetary input.
    Amount,
    /// Invalid floating-point model parameters.
    Model,
    /// Checked integer operation could not be represented.
    Overflow,
    /// Financial reports have no mutable controls.
    Control,
    /// Insufficient work to complete the calculation.
    Budget,
}

impl fmt::Display for FinanceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Horizon => "invalid financial horizon",
            Self::Rate => "invalid discount rate",
            Self::Entity => "invalid entity name",
            Self::Year => "invalid fiscal year sequence",
            Self::Amount => "invalid financial amount",
            Self::Model => "invalid valuation parameters",
            Self::Overflow => "financial arithmetic overflow",
            Self::Control => "unexpected control",
            Self::Budget => "insufficient valuation budget",
        })
    }
}

impl core::error::Error for FinanceError {}
