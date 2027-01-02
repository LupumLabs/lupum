//! Annual financial statement checks, ratios and five-year valuation models.
//! [`Analyze`] uses the gateway's floating-point model. [`PresentValue`]
//! keeps exact integer fractions through final rounding to minor units.

use alloc::{borrow::ToOwned, format, string::String, vec, vec::Vec};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

mod component;
pub use component::{
    Analyze, CashFlows, Discounted, FinanceError, PresentValue, Statements, present_value,
};

/// One annual reporting period of simplified GAAP/IFRS financial statements (in USD millions).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FinancialPeriod {
    /// Fiscal year label (for example `2025`).
    pub fiscal_year: u16,
    /// Total revenue (USD millions).
    pub revenue: f64,
    /// Cost of goods sold / cost of revenue (USD millions).
    pub cogs: f64,
    /// Operating income / EBIT (USD millions).
    pub ebit: f64,
    /// Interest expense (USD millions, `>= 0`).
    pub interest_expense: f64,
    /// Net income (USD millions).
    pub net_income: f64,
    /// Operating cash flow (USD millions).
    pub operating_cash_flow: f64,
    /// Capital expenditures (USD millions, `>= 0`).
    pub capex: f64,
    /// Cash and marketable securities (USD millions).
    pub cash: f64,
    /// Total assets (USD millions).
    pub total_assets: f64,
    /// Total liabilities (USD millions).
    pub total_liabilities: f64,
    /// Total shareholders' equity (USD millions).
    pub total_equity: f64,
    /// Total financial debt (short-term + long-term, USD millions).
    pub total_debt: f64,
    /// Diluted shares outstanding (millions).
    pub diluted_shares: f64,
}

impl FinancialPeriod {
    fn values(&self) -> [f64; 13] {
        [
            self.revenue,
            self.cogs,
            self.ebit,
            self.interest_expense,
            self.net_income,
            self.operating_cash_flow,
            self.capex,
            self.cash,
            self.total_assets,
            self.total_liabilities,
            self.total_equity,
            self.total_debt,
            self.diluted_shares,
        ]
    }
}

/// Request body for `POST /v1/finance/analyze`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FinancialAnalysisRequest {
    /// Issuer ticker or company identifier (for example `"LUPM"`).
    pub entity_name: String,
    /// Ordered annual financial periods (at least 1 period, most recent last).
    pub periods: Vec<FinancialPeriod>,
    /// Weighted average cost of capital (decimal, for example `0.095` = 9.5%).
    #[serde(default = "default_wacc")]
    pub wacc: f64,
    /// Explicit Stage-1 free-cash-flow growth rate (decimal, for example `0.12` = 12%).
    #[serde(default = "default_stage1_growth")]
    pub stage1_growth: f64,
    /// Perpetual Stage-2 terminal growth rate (decimal, must be `< wacc`).
    #[serde(default = "default_terminal_growth")]
    pub terminal_growth: f64,
    /// Effective corporate tax rate for NOPAT/ROIC (decimal, default `0.21`).
    #[serde(default = "default_tax_rate")]
    pub tax_rate: f64,
    /// Optional current share price (USD) for margin-of-safety calculation.
    #[serde(default)]
    pub current_share_price: Option<f64>,
}

const fn default_wacc() -> f64 {
    0.095
}
const fn default_stage1_growth() -> f64 {
    0.12
}
const fn default_terminal_growth() -> f64 {
    0.03
}
const fn default_tax_rate() -> f64 {
    0.21
}

/// Accounting identity and red-flag check for one fiscal period.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct AccountingCheck {
    /// Fiscal year audited.
    pub fiscal_year: u16,
    /// Balance-sheet discrepancy `|Assets - (Liabilities + Equity)|`.
    pub balance_sheet_gap: f64,
    /// True when discrepancy is within `0.05` (50k USD rounding tolerance).
    pub balance_sheet_balanced: bool,
    /// Accrual ratio `(Net Income - Operating Cash Flow) / Total Assets`.
    pub accrual_ratio: f64,
    /// Free cash flow (`Operating Cash Flow - CapEx`).
    pub free_cash_flow: f64,
    /// Any accounting quality warnings for this period.
    pub warnings: Vec<String>,
}

/// Core fundamental financial ratios for the latest reporting period.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FundamentalRatios {
    /// Gross margin `(Revenue - COGS) / Revenue`.
    pub gross_margin: f64,
    /// Operating (EBIT) margin `EBIT / Revenue`.
    pub operating_margin: f64,
    /// Net profit margin `Net Income / Revenue`.
    pub net_margin: f64,
    /// Free cash flow margin `FCF / Revenue`.
    pub fcf_margin: f64,
    /// Return on Invested Capital `NOPAT / (Total Debt + Total Equity - Cash)`.
    pub roic: f64,
    /// Return on Equity `Net Income / Total Equity`.
    pub roe: f64,
    /// Return on Assets `Net Income / Total Assets`.
    pub roa: f64,
    /// Asset turnover `Revenue / Total Assets` (DuPont factor 2).
    pub asset_turnover: f64,
    /// Equity multiplier `Total Assets / Total Equity` (DuPont factor 3).
    pub equity_multiplier: f64,
    /// Net debt (`Total Debt - Cash`).
    pub net_debt: f64,
    /// Interest coverage `EBIT / Interest Expense` (`None` if zero interest expense).
    pub interest_coverage: Option<f64>,
    /// Multi-year revenue CAGR when 2+ periods are supplied.
    pub revenue_cagr: Option<f64>,
}

/// One cell of the `WACC x terminal_growth` intrinsic-value sensitivity matrix.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ValuationSensitivityCell {
    /// WACC assumption (decimal).
    pub wacc: f64,
    /// Terminal growth assumption (decimal).
    pub terminal_growth: f64,
    /// Implied intrinsic equity value per diluted share (USD).
    pub intrinsic_per_share: f64,
}

/// Complete deterministic fundamental analysis & intrinsic-value report.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FinancialAnalysisReport {
    /// Entity analyzed.
    pub entity_name: String,
    /// Latest fiscal year analyzed.
    pub latest_fiscal_year: u16,
    /// Per-period accounting identity & quality checks.
    pub accounting_checks: Vec<AccountingCheck>,
    /// True iff every period's balance sheet balanced within tolerance.
    pub all_statements_balanced: bool,
    /// Latest-period fundamental ratios and DuPont components.
    pub ratios: FundamentalRatios,
    /// 5-year two-stage DCF enterprise value (USD millions).
    pub dcf_enterprise_value: f64,
    /// 5-year two-stage DCF equity value (`EV - Net Debt`, USD millions).
    pub dcf_equity_value: f64,
    /// DCF intrinsic value per diluted share (USD).
    pub dcf_per_share: f64,
    /// 5-year Residual Income intrinsic equity value per diluted share (USD).
    pub residual_income_per_share: f64,
    /// Blended intrinsic value per share (50% DCF + 50% Residual Income).
    pub blended_intrinsic_per_share: f64,
    /// Margin of safety `(blended - price) / blended` when `current_share_price` is provided.
    pub margin_of_safety: Option<f64>,
    /// `3 x 3` sensitivity matrix around `(wacc, terminal_growth)`.
    pub sensitivity: Vec<ValuationSensitivityCell>,
    /// SHA-256 over `lupum.finance.valuation.v2\0`, the trimmed UTF-8 entity, the
    /// latest year (big-endian u16) and the unrounded blend formatted to six decimals.
    /// Both strings carry a big-endian u64 byte length. Historical v1 digests used
    /// the v1 prefix and omitted lengths, so identical inputs yield different digests.
    pub valuation_certificate_sha256: String,
}

/// Runs fundamental accounting validation, ratio computation, and intrinsic valuation.
///
/// # Errors
/// Refuses empty periods, invalid rates, non-positive revenue/assets/shares,
/// non-finite inputs or arithmetic overflow.
pub fn analyze_financials(
    req: &FinancialAnalysisRequest,
) -> Result<FinancialAnalysisReport, String> {
    let entity = req.entity_name.trim();
    if entity.is_empty() || entity.len() > 80 {
        return Err("entity_name must be 1..=80 characters".into());
    }
    if req.periods.is_empty() || req.periods.len() > 20 {
        return Err("periods must contain 1..=20 fiscal periods".into());
    }
    if !req.wacc.is_finite() || !(0.02..=0.40).contains(&req.wacc) {
        return Err("wacc must be in [0.02, 0.40]".into());
    }
    if !req.terminal_growth.is_finite() || !(-0.02..=0.10).contains(&req.terminal_growth) {
        return Err("terminal_growth must be in [-0.02, 0.10]".into());
    }
    if req.wacc <= req.terminal_growth + 0.005 {
        return Err("wacc must exceed terminal_growth by at least 0.5% (50 bps)".into());
    }
    if !req.stage1_growth.is_finite() || !(-0.50..=1.00).contains(&req.stage1_growth) {
        return Err("stage1_growth must be in [-0.50, 1.00]".into());
    }
    if !req.tax_rate.is_finite() || !(0.0..=0.60).contains(&req.tax_rate) {
        return Err("tax_rate must be in [0.0, 0.60]".into());
    }
    if req.current_share_price.is_some_and(|px| !px.is_finite()) {
        return Err("current_share_price must be finite".into());
    }

    let mut checks = Vec::with_capacity(req.periods.len());
    for p in &req.periods {
        let vals = p.values();
        if vals.iter().any(|v| !v.is_finite()) {
            return Err(format!("nonfinite number in fiscal year {}", p.fiscal_year));
        }
        if p.revenue <= 0.0 || p.total_assets <= 0.0 || p.diluted_shares <= 0.0 {
            return Err(format!(
                "revenue, total_assets, and diluted_shares must be strictly positive in {}",
                p.fiscal_year
            ));
        }
        let gap = (p.total_assets - (p.total_liabilities + p.total_equity)).abs();
        let balanced = gap <= 0.05;
        let fcf = p.operating_cash_flow - p.capex;
        let accrual = (p.net_income - p.operating_cash_flow) / p.total_assets;
        let mut warnings = Vec::new();
        if !balanced {
            warnings.push(format!(
                "balance sheet gap of {gap:.3}M exceeds tolerance (Assets != Liabilities + Equity)"
            ));
        }
        if accrual > 0.10 {
            warnings.push(format!(
                "elevated positive accruals ({accrual:.3}); earnings significantly outpace cash flow"
            ));
        }
        if p.total_equity <= 0.0 {
            warnings.push("non-positive shareholders equity".into());
        }
        checks.push(AccountingCheck {
            fiscal_year: p.fiscal_year,
            balance_sheet_gap: round4(gap),
            balance_sheet_balanced: balanced,
            accrual_ratio: round4(accrual),
            free_cash_flow: round3(fcf),
            warnings,
        });
    }

    let all_balanced = checks.iter().all(|c| c.balance_sheet_balanced);
    let latest = req.periods.last().expect("non-empty checked");
    let latest_fcf = latest.operating_cash_flow - latest.capex;
    let nopat = latest.ebit * (1.0 - req.tax_rate);
    let invested_capital = finite(latest.total_debt + latest.total_equity - latest.cash)
        .ok_or("non-finite invested capital")?;
    let roic = nopat / invested_capital.max(1.0);
    let roe = if latest.total_equity.abs() > 1e-6 {
        latest.net_income / latest.total_equity
    } else {
        0.0
    };
    let roa = latest.net_income / latest.total_assets;
    let asset_turnover = latest.revenue / latest.total_assets;
    let equity_multiplier = if latest.total_equity.abs() > 1e-6 {
        latest.total_assets / latest.total_equity
    } else {
        0.0
    };
    let net_debt = latest.total_debt - latest.cash;
    let interest_coverage = if latest.interest_expense > 1e-6 {
        Some(round3(latest.ebit / latest.interest_expense))
    } else {
        None
    };
    let revenue_cagr = if req.periods.len() >= 2 {
        let first = &req.periods[0];
        let years = (req.periods.len() - 1) as f64;
        Some(round4(
            libm::pow(latest.revenue / first.revenue, 1.0 / years) - 1.0,
        ))
    } else {
        None
    };

    let ratios = FundamentalRatios {
        gross_margin: round4((latest.revenue - latest.cogs) / latest.revenue),
        operating_margin: round4(latest.ebit / latest.revenue),
        net_margin: round4(latest.net_income / latest.revenue),
        fcf_margin: round4(latest_fcf / latest.revenue),
        roic: round4(roic),
        roe: round4(roe),
        roa: round4(roa),
        asset_turnover: round4(asset_turnover),
        equity_multiplier: round4(equity_multiplier),
        net_debt: round3(net_debt),
        interest_coverage,
        revenue_cagr,
    };

    let dcf_ev =
        compute_two_stage_dcf_ev(latest_fcf, req.stage1_growth, req.wacc, req.terminal_growth);
    let dcf_eq = (dcf_ev - net_debt).max(0.0);
    let dcf_per_share = dcf_eq / latest.diluted_shares;

    let ri_eq = compute_residual_income_eq(
        latest.total_equity.max(0.0),
        latest.net_income,
        req.stage1_growth,
        req.wacc,
        req.terminal_growth,
    )
    .ok_or("non-finite residual income valuation")?;
    let ri_per_share = ri_eq / latest.diluted_shares;
    let blended = 0.5 * (dcf_per_share + ri_per_share);

    let margin_of_safety = req.current_share_price.and_then(|px| {
        if px > 0.0 && blended > 1e-6 {
            Some(round4((blended - px) / blended))
        } else {
            None
        }
    });

    let mut sensitivity = Vec::with_capacity(9);
    for dw in [-0.01_f64, 0.0, 0.01] {
        for dg in [-0.005_f64, 0.0, 0.005] {
            let w = (req.wacc + dw).max(0.025);
            let g = (req.terminal_growth + dg).min(w - 0.01);
            let ev = compute_two_stage_dcf_ev(latest_fcf, req.stage1_growth, w, g);
            let eq = (ev - net_debt).max(0.0);
            sensitivity.push(ValuationSensitivityCell {
                wacc: round4(w),
                terminal_growth: round4(g),
                intrinsic_per_share: round3(eq / latest.diluted_shares),
            });
        }
    }

    let dcf_enterprise_value = round3(dcf_ev);
    let dcf_equity_value = round3(dcf_eq);
    let dcf_per_share = round3(dcf_per_share);
    let residual_income_per_share = round3(ri_per_share);
    let blended_intrinsic_per_share = round3(blended);

    let report_values_finite = checks.iter().all(|c| {
        c.balance_sheet_gap.is_finite()
            && c.accrual_ratio.is_finite()
            && c.free_cash_flow.is_finite()
    }) && [
        ratios.gross_margin,
        ratios.operating_margin,
        ratios.net_margin,
        ratios.fcf_margin,
        ratios.roic,
        ratios.roe,
        ratios.roa,
        ratios.asset_turnover,
        ratios.equity_multiplier,
        ratios.net_debt,
        dcf_ev,
        dcf_eq,
        dcf_enterprise_value,
        dcf_equity_value,
        dcf_per_share,
        ri_eq,
        residual_income_per_share,
        blended,
        blended_intrinsic_per_share,
    ]
    .into_iter()
    .all(f64::is_finite)
        && ratios.interest_coverage.is_none_or(f64::is_finite)
        && ratios.revenue_cagr.is_none_or(f64::is_finite)
        && margin_of_safety.is_none_or(f64::is_finite)
        && sensitivity.iter().all(|cell| {
            cell.wacc.is_finite()
                && cell.terminal_growth.is_finite()
                && cell.intrinsic_per_share.is_finite()
        });
    if !report_values_finite {
        return Err("valuation produced a non-finite number".into());
    }

    let cert = valuation_certificate_sha256(entity, latest.fiscal_year, blended);

    Ok(FinancialAnalysisReport {
        entity_name: entity.to_owned(),
        latest_fiscal_year: latest.fiscal_year,
        accounting_checks: checks,
        all_statements_balanced: all_balanced,
        ratios,
        dcf_enterprise_value,
        dcf_equity_value,
        dcf_per_share,
        residual_income_per_share,
        blended_intrinsic_per_share,
        margin_of_safety,
        sensitivity,
        valuation_certificate_sha256: cert,
    })
}

fn valuation_certificate_sha256(entity: &str, fiscal_year: u16, blended: f64) -> String {
    let blended_str = format!("{blended:.6}");
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.finance.valuation.v2\0");
    hasher.update((entity.len() as u64).to_be_bytes());
    hasher.update(entity.as_bytes());
    hasher.update(fiscal_year.to_be_bytes());
    hasher.update((blended_str.len() as u64).to_be_bytes());
    hasher.update(blended_str.as_bytes());
    let digest = hasher.finalize();
    let mut cert = String::with_capacity(64);
    for b in digest {
        use core::fmt::Write as _;
        let _ = write!(&mut cert, "{b:02x}");
    }
    cert
}

// Successive powers of a common discount base, with the same order of
// multiplication as integer exponentiation by squaring.
fn discount_factors(rate: f64) -> [f64; 5] {
    let base = 1.0 + rate;
    let square = base * base;
    let fourth = square * square;
    [base, square, base * square, fourth, base * fourth]
}

fn compute_two_stage_dcf_ev(base_fcf: f64, g1: f64, wacc: f64, g_term: f64) -> f64 {
    let mut pv = 0.0;
    let mut cf = base_fcf.max(0.0);
    let discounts = discount_factors(wacc);
    for discount in discounts {
        cf *= 1.0 + g1;
        pv += cf / discount;
    }
    let terminal_value = (cf * (1.0 + g_term)) / (wacc - g_term);
    pv + terminal_value / discounts[4]
}

// A floor or division by infinity can turn a failed projection into a finite value.
fn finite(value: f64) -> Option<f64> {
    value.is_finite().then_some(value)
}

fn compute_residual_income_eq(
    book_equity: f64,
    base_ni: f64,
    g1: f64,
    coe: f64,
    g_term: f64,
) -> Option<f64> {
    let mut bv = book_equity;
    let mut ni = base_ni;
    let mut pv_ri = 0.0;
    let retention = 0.65;
    let discounts = discount_factors(coe);
    for discount in discounts {
        ni = finite(ni * (1.0 + g1))?;
        let ri = finite(ni - coe * bv)?;
        pv_ri = finite(pv_ri + ri / discount)?;
        bv = finite(bv + (ni * retention).max(0.0))?;
    }
    let terminal_ri = finite(ni * (1.0 + g_term) - coe * bv)?.max(0.0);
    let pv_term = (terminal_ri / (coe - g_term)) / discounts[4];
    finite(book_equity + pv_ri + pv_term).map(|equity| equity.max(0.0))
}

/// Returns a built-in realistic 3-year software/cloud issuer fixture for quick console evaluation.
#[must_use]
pub fn builtin_financial_sample() -> FinancialAnalysisRequest {
    FinancialAnalysisRequest {
        entity_name: "Lupum Systems (Synthetic 3Y Model)".into(),
        periods: vec![
            FinancialPeriod {
                fiscal_year: 2023,
                revenue: 420.0,
                cogs: 96.0,
                ebit: 88.0,
                interest_expense: 4.5,
                net_income: 66.0,
                operating_cash_flow: 94.0,
                capex: 18.0,
                cash: 115.0,
                total_assets: 540.0,
                total_liabilities: 190.0,
                total_equity: 350.0,
                total_debt: 95.0,
                diluted_shares: 50.0,
            },
            FinancialPeriod {
                fiscal_year: 2024,
                revenue: 515.0,
                cogs: 112.0,
                ebit: 118.0,
                interest_expense: 4.2,
                net_income: 89.5,
                operating_cash_flow: 124.0,
                capex: 21.0,
                cash: 168.0,
                total_assets: 635.0,
                total_liabilities: 205.0,
                total_equity: 430.0,
                total_debt: 90.0,
                diluted_shares: 50.5,
            },
            FinancialPeriod {
                fiscal_year: 2025,
                revenue: 635.0,
                cogs: 132.0,
                ebit: 158.0,
                interest_expense: 3.8,
                net_income: 121.0,
                operating_cash_flow: 162.0,
                capex: 24.0,
                cash: 240.0,
                total_assets: 755.0,
                total_liabilities: 215.0,
                total_equity: 540.0,
                total_debt: 85.0,
                diluted_shares: 51.0,
            },
        ],
        wacc: 0.095,
        stage1_growth: 0.14,
        terminal_growth: 0.03,
        tax_rate: 0.21,
        current_share_price: Some(42.0),
    }
}

// Scaling an already integral binary64 value at or above 2^52 risks overflow.
const INTEGRAL_THRESHOLD: f64 = (1_u64 << 52) as f64;

fn round3(v: f64) -> f64 {
    if !v.is_finite() || v.abs() >= INTEGRAL_THRESHOLD {
        return v;
    }
    libm::round(v * 1000.0) / 1000.0
}

fn round4(v: f64) -> f64 {
    if !v.is_finite() || v.abs() >= INTEGRAL_THRESHOLD {
        return v;
    }
    libm::round(v * 10_000.0) / 10_000.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn analyzes_balanced_three_year_statements_and_dupont_identity() {
        let req = builtin_financial_sample();
        let rep = analyze_financials(&req).expect("builtin financial sample succeeds");
        assert!(rep.all_statements_balanced);
        assert_eq!(rep.latest_fiscal_year, 2025);
        assert!(rep.ratios.roic > 0.25);
        assert!(rep.ratios.revenue_cagr.unwrap() > 0.20);
        // DuPont identity: ROE == NetMargin * AssetTurnover * EquityMultiplier
        let dupont =
            rep.ratios.net_margin * rep.ratios.asset_turnover * rep.ratios.equity_multiplier;
        assert!((dupont - rep.ratios.roe).abs() < 0.002);
        assert!(rep.blended_intrinsic_per_share > 30.0);
        assert_eq!(rep.sensitivity.len(), 9);
    }

    #[test]
    fn flags_unbalanced_sheet_and_refuses_invalid_wacc() {
        let mut req = builtin_financial_sample();
        req.periods[2].total_assets += 25.0;
        let rep = analyze_financials(&req).expect("unbalanced still reports warning");
        assert!(!rep.all_statements_balanced);
        assert!(!rep.accounting_checks[2].warnings.is_empty());

        req.wacc = 0.03;
        req.terminal_growth = 0.03;
        assert!(analyze_financials(&req).is_err());
    }

    #[test]
    fn valuation_certificate_does_not_collide_across_field_boundaries() {
        assert_ne!(
            valuation_certificate_sha256("A", 8481, 10.0),
            valuation_certificate_sha256("A!", 8497, 0.0)
        );
    }

    #[test]
    fn large_finite_values_stay_finite_in_rounding_and_overflow_is_rejected() {
        assert_eq!(round3(1e305), 1e305);
        assert_eq!(round4(1e305), 1e305);

        let mut finite_large = builtin_financial_sample();
        finite_large.periods.truncate(1);
        finite_large.periods[0].revenue = 1e304;
        finite_large.periods[0].cogs = 2e303;
        finite_large.periods[0].ebit = 1e304;
        finite_large.periods[0].interest_expense = 0.0;
        finite_large.periods[0].net_income = 1e304;
        finite_large.periods[0].operating_cash_flow = 1e304;
        finite_large.periods[0].capex = 0.0;
        finite_large.periods[0].cash = 1e304;
        finite_large.periods[0].total_assets = 1e304;
        finite_large.periods[0].total_liabilities = 0.0;
        finite_large.periods[0].total_equity = 1e304;
        finite_large.periods[0].total_debt = 0.0;
        finite_large.periods[0].diluted_shares = 1e10;
        let rep = analyze_financials(&finite_large).expect("large finite period stays finite");
        assert!(rep.dcf_enterprise_value.is_finite());
        assert!(rep.blended_intrinsic_per_share.is_finite());
        assert!(
            rep.sensitivity
                .iter()
                .all(|c| c.intrinsic_per_share.is_finite())
        );

        let mut overflowing = finite_large;
        overflowing.periods[0].operating_cash_flow = 1e308;
        overflowing.periods[0].diluted_shares = 1.0;
        assert!(analyze_financials(&overflowing).is_err());
    }
}
