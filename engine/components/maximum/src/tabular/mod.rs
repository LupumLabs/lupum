//! Clean-room tabular ETL, schema inference, SQL-style group-by aggregation, and pseudonyms for the
//! columns that you name (`MIT OR Apache-2.0`).

mod component;
pub use component::{
    ColumnSummary, MAX_PROFILE_COLUMNS, Profile, ProfileAction, ProfileError, ProfileRequest,
    TableState,
};

use serde::{Deserialize, Serialize};

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use hce::ExactSum64;
use sha2::{Digest, Sha256};

/// Maximum tabular payload bytes accepted (512 KiB).
pub const MAX_TABULAR_BYTES: usize = 512 * 1024;

/// Maximum rows parsed in one tabular analysis request.
pub const MAX_TABULAR_ROWS: usize = 5_000;

/// Table to profile with optional filtering, grouping and pseudonyms.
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
    /// Columns whose values are only shown as pseudonyms, also as group keys, and without minimum,
    /// maximum and mean (for example `["email", "customer_id"]`). A pseudonym is the start of a SHA-256
    /// of the column and the value, with no secret in it: whoever guesses a value can check it.
    #[serde(default)]
    pub anonymize_columns: Vec<String>,
}

/// Inferred schema and statistical profile for one column.
#[derive(Clone, Debug, Serialize)]
pub struct ColumnProfile {
    /// Column header name.
    pub name: String,
    /// Inferred data type (`"integer"`, `"float"`, `"boolean"`, `"string"`, or `"empty"`). That of an
    /// anonymized column is `"string"` or `"empty"`.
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
    /// First up to 10 matched rows as CSV, with pseudonyms in the anonymized columns.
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
/// Refuses a CSV that is empty, has more than [`MAX_TABULAR_BYTES`] or [`MAX_TABULAR_ROWS`], or no
/// header, a column to filter, group or anonymize by that it does not have, and a `metric_column` that
/// is to be anonymized, or that it does not have if there are groups. With a name to anonymize, also a
/// blank first line, a row that has not one cell for each column, a quote where RFC 4180 has none, and a
/// line break within a value, which RFC 4180 has. Blank lines after the first are passed over. An empty
/// name to anonymize is a column without a name, and is passed over if there is none.
/// Refuses a grouped metric whose sum overflows binary64.
pub fn analyze_tabular(req: &TabularAnalyzeRequest) -> Result<TabularAnalyzeReport, String> {
    let Table {
        headers,
        anon_set,
        total_rows,
        filtered,
        columns,
    } = profile(
        &req.csv,
        &req.anonymize_columns,
        req.filter_equals.as_ref(),
        req.metric_column.as_deref(),
        InputMode::Gateway,
    )
    .map_err(|error| match (&error, &req.filter_equals) {
        (ProfileError::Filter, Some([name, _])) => format!("filter column `{name}` not found"),
        (ProfileError::BlankHeader, _) => {
            "the first line is blank, so no column can be anonymized".into()
        }
        (ProfileError::Header, _) => {
            "the header is not one row, so no column can be anonymized".into()
        }
        (ProfileError::Row(row), _) => {
            format!("row {row} does not fit the header, so no column can be anonymized")
        }
        _ => error.to_string(),
    })?;
    let matched_rows = filtered.len();

    // Group-by aggregation.
    let group_column = req
        .group_by
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let mut groups = Vec::new();
    if let Some(gb) = group_column {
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
            let key = cell(row, g_idx).to_owned();
            let entry = buckets.entry(key).or_insert_with(|| (0, Vec::new()));
            entry.0 += 1;
            if let Some(mi) = m_idx
                && let Ok(v) = cell(row, mi).parse::<f64>()
                && v.is_finite()
            {
                entry.1.push(v);
            }
        }
        for (group_key, (count, vals)) in buckets {
            let (sum, avg, min, max) = if vals.is_empty() {
                (None, None, None, None)
            } else {
                let mn = vals.iter().copied().fold(f64::INFINITY, f64::min);
                let mx = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                let (sum, avg) = sum_and_mean(&vals, mn, mx).map_err(|e| e.to_string())?;
                (
                    Some(round4(sum.ok_or("group sum overflow")?)),
                    Some(round4(avg)),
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

    // Only now, as two values can have the same pseudonym, and in a new order, as that of the values
    // would tell of them.
    if let Some(gb) = group_column.filter(|gb| anon_set.contains(*gb)) {
        let pseudonym = pseudonyms(gb);
        for group in groups.iter_mut().filter(|it| !it.group_key.is_empty()) {
            group.group_key = pseudonym(&group.group_key);
        }
        groups.sort_by(|a, b| a.group_key.cmp(&b.group_key));
    }

    // Preview, with pseudonyms.
    let mut preview = String::new();
    push_row(&mut preview, &headers);
    for row in filtered.iter().take(10) {
        let mut rendered = Vec::with_capacity(headers.len());
        for (ci, name) in headers.iter().enumerate() {
            let val = cell(row, ci);
            if anon_set.contains(name) && !val.is_empty() {
                rendered.push(pseudonyms(name)(val));
            } else {
                rendered.push(val.to_owned());
            }
        }
        push_row(&mut preview, &rendered);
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

struct Table {
    headers: Vec<String>,
    anon_set: BTreeSet<String>,
    total_rows: usize,
    filtered: Vec<Vec<String>>,
    columns: Vec<ColumnProfile>,
}

#[derive(Clone, Copy)]
enum InputMode {
    // Preserve permissive parsing for legacy requests without anonymization.
    Gateway,
    Component,
}

fn profile(
    input: &str,
    anonymize: &[String],
    filter: Option<&[String; 2]>,
    metric: Option<&str>,
    mode: InputMode,
) -> Result<Table, ProfileError> {
    use ProfileError as E;
    if input.len() > MAX_TABULAR_BYTES {
        return Err(E::Size);
    }
    if input.trim().is_empty() {
        return Err(E::Empty);
    }
    let csv = input.strip_prefix('\u{feff}').unwrap_or(input);
    let anonymizes = !anonymize.is_empty();
    let is_blank = |line: &str| line.trim().is_empty();
    let component = matches!(mode, InputMode::Component);
    if (anonymizes || component) && csv.lines().next().is_some_and(is_blank) {
        return Err(E::BlankHeader);
    }
    let mut lines = csv.lines().filter(|l| !is_blank(l));
    let header_line = lines.next().ok_or(E::MissingHeader)?;
    // A misplaced quote or cell can move a value under a different name.
    let cells_of = |line: &str| {
        if component {
            strict_row(line, MAX_PROFILE_COLUMNS)
        } else {
            strict_row(line, usize::MAX).or_else(|| (!anonymizes).then(|| split_csv_line(line)))
        }
    };
    let headers = cells_of(header_line).ok_or(E::Header)?;
    let known: BTreeSet<&str> = headers.iter().map(String::as_str).collect();
    let anon_set: BTreeSet<String> = anonymize
        .iter()
        .map(|s| s.trim().to_owned())
        .filter(|s| component || !s.is_empty() || known.contains(""))
        .collect();
    if anon_set.iter().any(|name| !known.contains(&**name)) {
        return Err(E::UnknownColumn);
    }
    if metric
        .map(str::trim)
        .is_some_and(|name| !name.is_empty() && anon_set.contains(name))
    {
        return Err(E::PrivateMetric);
    }
    let mut filtered = Vec::new();
    let mut total_rows = 0;
    for line in lines {
        if total_rows == MAX_TABULAR_ROWS {
            return Err(E::Rows);
        }
        total_rows += 1;
        let mut cells = cells_of(line).ok_or(E::Row(total_rows))?;
        if (anonymizes && cells.len() != headers.len())
            || (component && cells.len() > headers.len())
        {
            return Err(E::Row(total_rows));
        }
        // A sparse row costs its own cells, never the width of the header.
        cells.truncate(headers.len());
        filtered.push(cells);
    }
    // Reject malformed rows even when the query would discard them.
    if let Some([column, want]) = filter {
        let index = headers.iter().position(|h| h == column).ok_or(E::Filter)?;
        filtered.retain(|cells| cell(cells, index) == want);
    }
    let matched_rows = filtered.len();
    // Column profiling, by the values that there are.
    let mut values = vec![Vec::new(); headers.len()];
    for row in &filtered {
        for (of_column, v) in values.iter_mut().zip(row) {
            if !v.is_empty() {
                of_column.push(&**v);
            }
        }
    }
    let mut columns = Vec::with_capacity(headers.len());
    for (name, values) in headers.iter().zip(values) {
        let non_null = values.len();
        let mut distinct = BTreeSet::new();
        let mut all_int = true;
        let mut all_float = true;
        let mut all_bool = true;
        let mut nums = Vec::new();

        for v in values {
            distinct.insert(v);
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
        } else if anon_set.contains(name) {
            "string" // As its pseudonyms are.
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
                let (_, avg) = sum_and_mean(&nums, mn, mx)?;
                (Some(round4(mn)), Some(round4(mx)), Some(round4(avg)))
            } else {
                (None, None, None)
            };
        columns.push(ColumnProfile {
            name: name.clone(),
            inferred_type: inferred_type.into(),
            non_null_count: non_null,
            null_count: matched_rows - non_null,
            distinct_count: distinct.len(),
            min,
            max,
            mean,
        });
    }

    Ok(Table {
        headers,
        anon_set,
        total_rows,
        filtered,
        columns,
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

/// A cell of a row, which is empty if the row is too short to have it.
fn cell(row: &[String], at: usize) -> &str {
    row.get(at).map_or("", |cell| cell)
}

/// The cells of a line that everybody reads as the same one row (RFC 4180): with quotes only around a
/// cell, or doubled within such a one, and with no line break, which a carriage return is for some.
fn strict_row(line: &str, max_columns: usize) -> Option<Vec<String>> {
    let (mut cells, mut rest) = (Vec::new(), line);
    loop {
        if cells.len() >= max_columns {
            return None;
        }
        let mut cell = String::new();
        if let Some(mut quoted) = rest.strip_prefix('"') {
            rest = loop {
                let (part, after) = quoted.split_once('"')?;
                cell.push_str(part);
                match after.strip_prefix('"') {
                    Some(more) => quoted = more,
                    None => break after,
                }
                cell.push('"');
            };
        } else {
            let (plain, after) = rest.split_at(rest.find(',').unwrap_or(rest.len()));
            cell.push_str(plain);
            if plain.contains('"') {
                return None;
            }
            rest = after;
        }
        if cell.contains('\r') {
            return None;
        }
        cells.push(cell.trim().to_owned());
        match rest.strip_prefix(',') {
            Some(next) => rest = next,
            None => return rest.is_empty().then_some(cells),
        }
    }
}

/// Adds a line that [`strict_row`] reads as these cells.
fn push_row(csv: &mut String, cells: &[String]) {
    for (at, cell) in cells.iter().enumerate() {
        if at > 0 {
            csv.push(',');
        }
        // Without quotes, an empty cell alone would be an empty line, and a byte order mark no part of
        // the first name.
        let is_lost = cells.len() == 1 && cell.is_empty() || cell.starts_with('\u{feff}');
        if is_lost || cell.contains([',', '"', '\r', '\n']) {
            csv.push('"');
            csv.push_str(&cell.replace('"', "\"\""));
            csv.push('"');
        } else {
            csv.push_str(cell);
        }
    }
    csv.push('\n');
}

/// The pseudonym for each value of a column, whose name is hashed once.
fn pseudonyms(col: &str) -> impl Fn(&str) -> String {
    let mut column = Sha256::new();
    column.update(b"lupum.pii.pseudonym.v1\0");
    column.update(col.as_bytes());
    column.update(b"\0");
    move |val| {
        let d = column.clone().chain_update(val.as_bytes()).finalize();
        format!(
            "anon_{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
            d[0], d[1], d[2], d[3], d[4], d[5]
        )
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in d {
        use core::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// A nonempty finite column has a finite mean even if its rounded sum overflows.
fn sum_and_mean(nums: &[f64], min: f64, max: f64) -> Result<(Option<f64>, f64), ProfileError> {
    let mut total = ExactSum64::new();
    total.add_slice(nums).map_err(|_| ProfileError::NonFinite)?;
    let sum = total.to_f64();
    let n = nums.len() as f64;
    if sum.is_finite() {
        return Ok((Some(sum), (sum / n).clamp(min, max)));
    }

    // A power of two leaves room for every row. Scale inside the exact product
    // so even the smallest binary64 residual participates in the reduction.
    const SCALE: f64 = MAX_TABULAR_ROWS.next_power_of_two() as f64;
    let mut scaled = ExactSum64::new();
    for &value in nums {
        scaled
            .add_product(value, 1.0 / SCALE)
            .map_err(|_| ProfileError::NonFinite)?;
    }
    Ok((None, (scaled.to_f64() / n * SCALE).clamp(min, max)))
}

fn round4(v: f64) -> f64 {
    // Scaling an already integral binary64 value at or above 2^52 risks overflow.
    if !v.is_finite() || v.abs() >= (1_u64 << 52) as f64 {
        return v;
    }
    let scaled = v * 10_000.0;
    // Also guard `scaled` so `scaled as i64` never saturates when 2^52 / 10_000 <= |v| < 2^52.
    if scaled.abs() >= (1_u64 << 52) as f64 {
        return scaled / 10_000.0;
    }
    let whole = scaled as i64 as f64;
    let step = if (scaled - whole).abs() < 0.5 {
        0.0
    } else {
        1.0
    };
    (whole.abs() + step).copysign(scaled) / 10_000.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bom_only_csv_preserves_the_gateway_missing_header_diagnostic() {
        let mut request = TabularAnalyzeRequest {
            csv: "\u{feff}".into(),
            anonymize_columns: vec![],
            ..builtin_tabular_sample()
        };
        for names in [vec![], vec!["id".into()]] {
            request.anonymize_columns = names;
            assert_eq!(
                analyze_tabular(&request).unwrap_err(),
                "csv missing header line"
            );
        }
        request.csv = "\"unclosed".into();
        assert_eq!(
            analyze_tabular(&request).unwrap_err(),
            "the header is not one row, so no column can be anonymized"
        );
    }

    #[test]
    fn profiles_aggregates_and_pseudonymizes_builtin_csv() {
        let rep = analyze_tabular(&builtin_tabular_sample()).expect("csv analyzes");
        assert_eq!(rep.total_rows, 6);
        assert_eq!(rep.matched_rows, 6);
        assert_eq!(rep.groups.len(), 3);
        assert!(!rep.anonymized_preview_csv.contains("alice@acme.example"));
        assert!(rep.anonymized_preview_csv.contains("anon_"));
    }

    #[test]
    fn large_finite_floats_do_not_overflow_round4_or_mean() {
        for (csv, expected) in [("x\n1e306\n", 1e306), ("x\n1e308\n1e308\n", 1e308)] {
            let rep = analyze_tabular(&TabularAnalyzeRequest {
                csv: csv.into(),
                group_by: None,
                metric_column: None,
                filter_equals: None,
                anonymize_columns: vec![],
            })
            .expect("large finite column analyzes");
            let col = &rep.columns[0];
            assert_eq!(col.min, Some(expected));
            assert_eq!(col.max, Some(expected));
            assert_eq!(col.mean, Some(expected));
            assert!(col.min.unwrap().is_finite());
            assert!(col.max.unwrap().is_finite());
            assert!(col.mean.unwrap().is_finite());
        }
    }

    /// Filled up, these rows would take some gigabytes.
    #[test]
    fn a_row_takes_the_memory_of_its_own_cells_and_lacks_no_answer() {
        let mut request = TabularAnalyzeRequest {
            csv: format!(
                "a{}\n{}2,x\n",
                ",".repeat(100_000),
                "1\n".repeat(MAX_TABULAR_ROWS - 1)
            ),
            anonymize_columns: vec![],
            group_by: None,
            metric_column: None,
            filter_equals: None,
        };
        let report = analyze_tabular(&request).unwrap();
        let nulls = |at: usize| report.columns[at].null_count;
        assert_eq!((nulls(0), nulls(1), nulls(2)), (0, 4_999, 5_000));

        request.csv = "a,b,c\n1\n2,x\n3,,4,5\n".into();
        request.filter_equals = Some(["b".into(), String::new()]);
        request.group_by = Some("c".into());
        request.metric_column = Some("a".into());
        let report = analyze_tabular(&request).unwrap();
        assert_eq!(report.anonymized_preview_csv, "a,b,c\n1,,\n3,,4\n");
        let sums = report
            .groups
            .iter()
            .map(|group| (&*group.group_key, group.sum));
        assert!(sums.eq([("", Some(1.0)), ("4", Some(3.0))]));
    }

    #[test]
    fn an_anonymized_value_is_shown_nowhere() {
        let ids = ["48151623", "10815421", "99263170"];
        let mut request = TabularAnalyzeRequest {
            csv: format!("id,city\n{},ulm\n{},rom\n{},ulm\n", ids[0], ids[1], ids[2]),
            anonymize_columns: vec!["id".into()],
            ..builtin_tabular_sample()
        };
        request.metric_column = None;
        for group_by in ["id", "city"] {
            request.group_by = Some(group_by.into());
            let shown = serde_json::to_string(&analyze_tabular(&request).unwrap()).unwrap();
            assert!(ids.iter().all(|id| !shown.contains(id)), "{shown}");
        }
        // Neither does the order of the groups tell which is which.
        request.group_by = Some("id".into());
        let groups = analyze_tabular(&request).unwrap().groups;
        assert!(groups.is_sorted_by(|a, b| a.group_key < b.group_key) && groups.len() == 3);
        assert!(
            groups
                .iter()
                .all(|group| group.group_key.starts_with("anon_"))
        );
        let shown = analyze_tabular(&request).unwrap().anonymized_preview_csv;
        assert!(groups.iter().all(|group| shown.contains(&group.group_key)));
        // As it was published.
        assert_eq!(pseudonyms("email")("a@x.de"), "anon_a9af54656658");

        // Not even what follows from the values, which other columns still have.
        let extremes = |request: &_| {
            let column = &analyze_tabular(request).unwrap().columns[0];
            [column.min, column.max, column.mean].map(|it| it.is_some())
        };
        assert_eq!(extremes(&request), [false; 3]);
        for group_by in [Some("city".into()), None] {
            request.group_by = group_by;
            request.metric_column = Some("id".into());
            analyze_tabular(&request).unwrap_err();
        }
        request.metric_column = None;
        request.anonymize_columns = vec!["idd".into()];
        analyze_tabular(&request).unwrap_err();

        // What is not quoted as it should be moves to another column, or to a row of its own.
        for (csv, fits) in [
            ("name,city\nDoe, John,ulm\n", false),
            ("city,name\nulm,\"Doe\nJohn,x\"\n", false),
            ("city,name\nulm\n", false),
            ("city,name\na\"a,John\"b,c\n", false),
            ("city,name\n\"a\" ,John\n", false),
            ("city,name\n\"a \"\"b\"\"\",\"John\"\n", true),
            ("name,city\rJohn,ulm\rJohn,rom", false),
            ("name,city\n   \nJohn,ulm\n", true),
            ("name,city\n\"John\r\",ulm\n", false),
            ("name,city\n\r\r\nJohn,ulm\n", true),
            ("name,city\n\nJohn,ulm\n", true),
            ("name,city\r\nJohn,ulm\r\n", true),
            ("name,city\n\"Doe, John\",ulm\n", true),
        ] {
            request.csv = csv.into();
            request.anonymize_columns = vec!["name".into()];
            match analyze_tabular(&request) {
                Ok(report) => assert!(fits && !format!("{report:?}").contains("John"), "{csv}"),
                Err(why) => assert!(!fits, "{csv}: {why}"),
            }
            request.anonymize_columns.clear();
            analyze_tabular(&request).unwrap();
        }

        request.csv = "id,city\n48151623,ulm\n10815421,rom\n99263170,ulm\n".into();
        // A column without a name has an empty one, which without such a column asks for nothing.
        request.anonymize_columns = vec![" ".into()];
        assert_eq!(extremes(&request), [true; 3]);
        assert!(
            analyze_tabular(&request)
                .unwrap()
                .anonymized_columns
                .is_empty()
        );
        request.csv = request.csv.replacen("id", "", 1);
        let shown = serde_json::to_string(&analyze_tabular(&request).unwrap()).unwrap();
        assert!(ids.iter().all(|id| !shown.contains(id)), "{shown}");
        // If that is the only one, its header can be a blank line.
        request.group_by = None;
        for (header, names, is_taken) in [("", 1, false), (" ", 1, false), ("", 0, true)] {
            request.csv = format!("{header}\nAlice\nBob\n");
            request.anonymize_columns.truncate(names);
            let shown = analyze_tabular(&request).map(|report| format!("{report:?}"));
            assert_eq!(shown.is_ok(), is_taken);
            assert!(names == 0 || !shown.unwrap_or_default().contains("Alice"));
        }
        // Whoever takes the names from a report gets the same columns, groups and rows with them, and
        // can read its preview again.
        request.csv =
            "\"\"\"\",\"b,\"\"c\"\"\"\n48151623,\"x \"\"y\"\"\"\n10815421,x y\n48151623,\"p,q\"\n"
                .into();
        request.anonymize_columns.clear();
        let plain = analyze_tabular(&request).unwrap();
        request.group_by = Some(plain.columns[1].name.clone());
        let plain = analyze_tabular(&request).unwrap();
        request.anonymize_columns = vec![plain.columns[0].name.clone()];
        let hidden = analyze_tabular(&request).unwrap();
        assert!(!format!("{hidden:?}").contains("48151623"));
        assert_eq!(hidden.columns[0].inferred_type, "string");
        let keys = |report: &TabularAnalyzeReport| -> Vec<String> {
            let groups = report.groups.iter();
            groups.map(|group| group.group_key.clone()).collect()
        };
        assert_eq!(keys(&hidden), keys(&plain));
        request.anonymize_columns.clear();
        request.group_by = None;
        for csv in [
            &*plain.anonymized_preview_csv,
            "\"\u{feff}id\",id\n1,2\n",
            "\"\"\n1\n",
        ] {
            request.csv = csv.into();
            let preview = analyze_tabular(&request).unwrap().anonymized_preview_csv;
            assert_eq!(preview, csv);
        }
        // Which rows there are does not depend on what is anonymized.
        request.csv = "id\n1\n   \n\"\"\n2\n".into();
        request.group_by = Some("id".into());
        let counts = [vec![], vec![String::new()], vec!["id".into()]].map(|names| {
            request.anonymize_columns = names;
            let report = analyze_tabular(&request).unwrap();
            let nulls = report.columns[0].null_count;
            (report.total_rows, nulls, report.groups.len())
        });
        assert_eq!(counts, [(3, 1, 3); 3]);
        // With the mark that spreadsheets put first, and with quotes in a name and in the values.
        for (header, name) in [
            ("\u{feff}", ""),
            ("\u{feff}id", "id"),
            ("\"a \"\"b\"\"\"", "a \"b\""),
        ] {
            request.csv =
                format!("{header},city\n48151623,ulm\n\"10815421\"\"\",ulm\n10815421,rom\n");
            request.anonymize_columns = vec![name.into()];
            request.group_by = (!name.is_empty()).then(|| name.into());
            let report = analyze_tabular(&request).unwrap();
            assert!(
                ids.iter().all(|id| !format!("{report:?}").contains(id)),
                "{header}"
            );
            assert_eq!(report.groups.len(), if name.is_empty() { 0 } else { 3 });
        }
    }
}
