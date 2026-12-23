//! Clean-room tabular ETL, schema inference, SQL-style group-by aggregation, and
//! privacy-preserving PII pseudonymization for `lupum` (`MIT OR Apache-2.0`).

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Maximum tabular payload bytes accepted (512 KiB).
pub const MAX_TABULAR_BYTES: usize = 512 * 1024;

/// Maximum rows parsed in one tabular analysis request.
pub const MAX_TABULAR_ROWS: usize = 5_000;

/// Request body for `POST /api/v1/data/analyze`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct TabularAnalyzeRequest {
    /// CSV text (first line header) to profile, query, and optionally anonymize.
    pub csv: String,
    /// Optional column name to group by (for example `"region"`).
    #[serde(default)]
    pub group_by: Option<String>,
    /// Optional numeric column to aggregate (`sum`, `avg`, `min`, `max`).
    #[serde(default)]
    pub metric_column: Option<String>,
    /// Optional equality filter `[column, value]` (for example `["tier", "enterprise"]`).
    #[serde(default)]
    pub filter_equals: Option<[String; 2]>,
    /// Column names to pseudonymize via keyed SHA-256 (for example `["email", "customer_id"]`).
    #[serde(default)]
    pub anonymize_columns: Vec<String>,
}

/// Inferred schema and statistical profile for one column.
#[derive(Clone, Debug, Serialize)]
pub struct ColumnProfile {
    /// Column header name.
    pub name: String,
    /// Inferred data type (`"integer"`, `"float"`, `"boolean"`, `"string"`, or `"empty"`).
    pub inferred_type: String,
    /// Number of non-empty values.
    pub non_null_count: usize,
    /// Number of null/empty values.
    pub null_count: usize,
    /// Distinct non-null value count.
    pub distinct_count: usize,
    /// Numeric minimum (when column is numeric).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min: Option<f64>,
    /// Numeric maximum (when column is numeric).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max: Option<f64>,
    /// Numeric mean (when column is numeric).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mean: Option<f64>,
}

/// One aggregated group row returned when `group_by` is requested.
#[derive(Clone, Debug, Serialize)]
pub struct GroupAggregateRow {
    /// Group key value.
    pub group_key: String,
    /// Row count in this group.
    pub count: usize,
    /// Sum of `metric_column` values in this group.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sum: Option<f64>,
    /// Mean of `metric_column` values in this group.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub avg: Option<f64>,
    /// Minimum of `metric_column` values in this group.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min: Option<f64>,
    /// Maximum of `metric_column` values in this group.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max: Option<f64>,
}

/// Complete tabular profiling, aggregation, and anonymization report.
#[derive(Clone, Debug, Serialize)]
pub struct TabularAnalyzeReport {
    /// Total rows in input (excluding header).
    pub total_rows: usize,
    /// Rows retained after optional `filter_equals`.
    pub matched_rows: usize,
    /// Column schema profiles.
    pub columns: Vec<ColumnProfile>,
    /// Optional group-by aggregation rows.
    pub groups: Vec<GroupAggregateRow>,
    /// Columns pseudonymized in `anonymized_preview_csv`.
    pub anonymized_columns: Vec<String>,
    /// First up to 10 matched rows rendered as CSV (with PII columns pseudonymized if requested).
    pub anonymized_preview_csv: String,
    /// SHA-256 digest of the input CSV dataset.
    pub dataset_sha256: String,
}

/// Returns a realistic built-in multi-region SaaS usage CSV fixture.
#[must_use]
pub fn builtin_tabular_sample() -> TabularAnalyzeRequest {
    TabularAnalyzeRequest {
        csv: "\
region,tier,customer_email,tokens_k,cost_usd,latency_ms\n\
us-east,enterprise,alice@acme.example,1420,18.40,112\n\
us-east,enterprise,bob@northstar.example,980,12.10,104\n\
us-east,pro,carol@indie.example,310,4.20,128\n\
eu-west,enterprise,dave@berlin.example,1650,21.80,136\n\
eu-west,pro,erin@dublin.example,450,5.90,141\n\
ap-south,enterprise,frank@tokyo.example,1190,15.30,155\n"
            .into(),
        group_by: Some("region".into()),
        metric_column: Some("cost_usd".into()),
        filter_equals: None,
        anonymize_columns: vec!["customer_email".into()],
    }
}

/// Profiles, filters, aggregates, and optionally pseudonymizes a bounded CSV dataset.
///
/// # Errors
/// Refuses empty/oversized CSVs or missing headers.
pub fn analyze_tabular(req: &TabularAnalyzeRequest) -> Result<TabularAnalyzeReport, String> {
    if req.csv.trim().is_empty() {
        return Err("csv payload must not be empty".into());
    }
    if req.csv.len() > MAX_TABULAR_BYTES {
        return Err(format!(
            "csv exceeds maximum size ({MAX_TABULAR_BYTES} bytes)"
        ));
    }

    let mut lines = req.csv.lines().filter(|l| !l.trim().is_empty());
    let header_line = lines
        .next()
        .ok_or_else(|| "csv missing header line".to_owned())?;
    let headers: Vec<String> = split_csv_line(header_line);
    if headers.is_empty() {
        return Err("csv header has no columns".into());
    }

    let mut all_rows: Vec<Vec<String>> = Vec::new();
    for line in lines {
        if all_rows.len() >= MAX_TABULAR_ROWS {
            return Err(format!(
                "csv exceeds maximum row limit ({MAX_TABULAR_ROWS})"
            ));
        }
        let mut cells = split_csv_line(line);
        cells.resize(headers.len(), String::new());
        all_rows.push(cells);
    }
    let total_rows = all_rows.len();

    // Optional equality filter.
    let filtered: Vec<Vec<String>> = if let Some([col, want]) = &req.filter_equals {
        let idx = headers
            .iter()
            .position(|h| h == col)
            .ok_or_else(|| format!("filter column `{col}` not found"))?;
        all_rows
            .into_iter()
            .filter(|r| r.get(idx).is_some_and(|v| v == want))
            .collect()
    } else {
        all_rows
    };
    let matched_rows = filtered.len();

    // Column profiling.
    let mut columns = Vec::with_capacity(headers.len());
    for (ci, name) in headers.iter().enumerate() {
        let mut non_null = 0usize;
        let mut null_count = 0usize;
        let mut distinct = BTreeSet::new();
        let mut all_int = true;
        let mut all_float = true;
        let mut all_bool = true;
        let mut nums = Vec::new();

        for row in &filtered {
            let v = row[ci].trim();
            if v.is_empty() {
                null_count += 1;
                continue;
            }
            non_null += 1;
            distinct.insert(v.to_owned());
            if v.parse::<i64>().is_err() {
                all_int = false;
            }
            if let Ok(f) = v.parse::<f64>()
                && f.is_finite()
            {
                nums.push(f);
            } else {
                all_float = false;
            }
            if !matches!(v.to_ascii_lowercase().as_str(), "true" | "false") {
                all_bool = false;
            }
        }
        let inferred_type = if non_null == 0 {
            "empty"
        } else if all_int {
            "integer"
        } else if all_float {
            "float"
        } else if all_bool {
            "boolean"
        } else {
            "string"
        };
        let (min, max, mean) =
            if (inferred_type == "integer" || inferred_type == "float") && !nums.is_empty() {
                let mn = nums.iter().copied().fold(f64::INFINITY, f64::min);
                let mx = nums.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                let avg = nums.iter().sum::<f64>() / (nums.len() as f64);
                (Some(round4(mn)), Some(round4(mx)), Some(round4(avg)))
            } else {
                (None, None, None)
            };
        columns.push(ColumnProfile {
            name: name.clone(),
            inferred_type: inferred_type.into(),
            non_null_count: non_null,
            null_count,
            distinct_count: distinct.len(),
            min,
            max,
            mean,
        });
    }

    // Group-by aggregation.
    let mut groups = Vec::new();
    if let Some(gb) = req
        .group_by
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        let g_idx = headers
            .iter()
            .position(|h| h == gb)
            .ok_or_else(|| format!("group_by column `{gb}` not found"))?;
        let m_idx = match req
            .metric_column
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            Some(mc) => Some(
                headers
                    .iter()
                    .position(|h| h == mc)
                    .ok_or_else(|| format!("metric_column `{mc}` not found"))?,
            ),
            None => None,
        };
        let mut buckets: BTreeMap<String, (usize, Vec<f64>)> = BTreeMap::new();
        for row in &filtered {
            let key = row[g_idx].trim().to_owned();
            let entry = buckets.entry(key).or_insert_with(|| (0, Vec::new()));
            entry.0 += 1;
            if let Some(mi) = m_idx
                && let Ok(v) = row[mi].trim().parse::<f64>()
                && v.is_finite()
            {
                entry.1.push(v);
            }
        }
        for (group_key, (count, vals)) in buckets {
            let (sum, avg, min, max) = if vals.is_empty() {
                (None, None, None, None)
            } else {
                let s: f64 = vals.iter().sum();
                let mn = vals.iter().copied().fold(f64::INFINITY, f64::min);
                let mx = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                (
                    Some(round4(s)),
                    Some(round4(s / (vals.len() as f64))),
                    Some(round4(mn)),
                    Some(round4(mx)),
                )
            };
            groups.push(GroupAggregateRow {
                group_key,
                count,
                sum,
                avg,
                min,
                max,
            });
        }
    }

    // PII column pseudonymization preview.
    let anon_set: BTreeSet<String> = req
        .anonymize_columns
        .iter()
        .map(|s| s.trim().to_owned())
        .filter(|s| !s.is_empty())
        .collect();
    let mut preview = String::new();
    preview.push_str(&headers.join(","));
    preview.push('\n');
    for row in filtered.iter().take(10) {
        let mut rendered = Vec::with_capacity(headers.len());
        for (ci, val) in row.iter().enumerate() {
            if anon_set.contains(&headers[ci]) && !val.trim().is_empty() {
                rendered.push(pseudonymize_value(&headers[ci], val.trim()));
            } else {
                rendered.push(val.clone());
            }
        }
        preview.push_str(&rendered.join(","));
        preview.push('\n');
    }

    let dataset_sha256 = sha256_hex(req.csv.as_bytes());
    Ok(TabularAnalyzeReport {
        total_rows,
        matched_rows,
        columns,
        groups,
        anonymized_columns: anon_set.into_iter().collect(),
        anonymized_preview_csv: preview,
        dataset_sha256,
    })
}

fn split_csv_line(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_quotes = false;
    for ch in line.chars() {
        match ch {
            '"' => in_quotes = !in_quotes,
            ',' if !in_quotes => {
                out.push(cur.trim().to_owned());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    out.push(cur.trim().to_owned());
    out
}

fn pseudonymize_value(col: &str, val: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"lupum.pii.pseudonym.v1\0");
    h.update(col.as_bytes());
    h.update(b"\0");
    h.update(val.as_bytes());
    let d = h.finalize();
    format!(
        "anon_{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        d[0], d[1], d[2], d[3], d[4], d[5]
    )
}

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in d {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn round4(v: f64) -> f64 {
    (v * 10_000.0).round() / 10_000.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profiles_aggregates_and_pseudonymizes_builtin_csv() {
        let rep = analyze_tabular(&builtin_tabular_sample()).expect("csv analyzes");
        assert_eq!(rep.total_rows, 6);
        assert_eq!(rep.matched_rows, 6);
        assert_eq!(rep.groups.len(), 3);
        assert!(!rep.anonymized_preview_csv.contains("alice@acme.example"));
        assert!(rep.anonymized_preview_csv.contains("anon_"));
    }
}
