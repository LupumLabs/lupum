//! A selected column's statistics, without publishing headers or preview rows.

use super::{InputMode, MAX_TABULAR_BYTES, MAX_TABULAR_ROWS, profile};
use crate::input::Object;
use alloc::{string::String, sync::Arc, vec::Vec};
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Serialize};

/// Maximum columns in a selectable table and names in its exclusion list.
pub const MAX_PROFILE_COLUMNS: usize = 4096;

/// Filter and profile one table. Select a column by zero-based ordinal.
pub struct Profile;

/// Strict CSV input for [`Profile`]. Ragged trailing cells count as missing
/// unless any column is anonymized, in which case every row must align.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileRequest {
    /// One header and up to 5,000 data rows.
    pub csv: String,
    /// Optional exact header and cell value.
    pub filter_equals: Option<[String; 2]>,
    /// Omit numerical summaries of these columns.
    #[serde(
        default,
        deserialize_with = "crate::input::list::<_, _, MAX_PROFILE_COLUMNS>"
    )]
    pub anonymize_columns: Vec<String>,
}

struct ColumnStats {
    present: usize,
    missing: usize,
    distinct: usize,
    min: Option<f64>,
    max: Option<f64>,
    mean: Option<f64>,
}

/// Compact selection state. A pending selection and its predecessor share
/// only the immutable numerical summaries.
#[derive(Clone)]
pub struct TableState {
    rows: usize,
    matched: usize,
    columns: Arc<[ColumnStats]>,
}

/// Public result for one column. Numeric extrema and mean are absent for
/// anonymized, nonnumeric and empty columns.
#[derive(Deserialize, Serialize)]
pub struct ColumnSummary {
    /// Data rows before filtering.
    pub rows: usize,
    /// Data rows after filtering.
    pub matched: usize,
    /// Available columns.
    pub columns: u32,
    /// Selected zero-based index.
    pub column: u32,
    // Deserialize numbers directly. Serde's flatten buffer can turn decimals
    // into maps when a downstream crate enables serde_json/arbitrary_precision.
    /// Nonempty cells.
    pub present: usize,
    /// Empty or absent cells.
    pub missing: usize,
    /// Distinct nonempty values.
    pub distinct: usize,
    /// Smallest public numeric value.
    pub min: Option<f64>,
    /// Largest public numeric value.
    pub max: Option<f64>,
    /// Mean of public numeric values.
    pub mean: Option<f64>,
}

impl Component for Profile {
    type State = Option<TableState>;
    type Input = Object<ProfileRequest>;
    type Output = ColumnSummary;
    type Error = ProfileError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.tabular.profile",
            CapabilitySet::EMPTY,
            Limits::new(64, 4 << 20, 1 << 20)?,
        )
    }

    fn compute(
        current: &Self::State,
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<Self::State, Self::Output>, Self::Error> {
        let (table, column) = match event {
            Event::Run(Object(input)) => (input.profile(work)?, 0),
            Event::Select { control: 0, option } => {
                (current.clone().ok_or(ProfileError::Selection)?, option)
            }
            Event::Select { .. } => return Err(ProfileError::Selection),
        };
        let stats = table
            .columns
            .get(column as usize)
            .ok_or(ProfileError::Selection)?;
        let result = ColumnSummary {
            rows: table.rows,
            matched: table.matched,
            columns: table.columns.len() as u32,
            column,
            present: stats.present,
            missing: stats.missing,
            distinct: stats.distinct,
            min: stats.min,
            max: stats.max,
            mean: stats.mean,
        };
        Ok(Step::new(Some(table), result))
    }

    fn view(result: &ColumnSummary, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Matched rows", result.matched as f64)?;
        frame.metric("Distinct values", result.distinct as f64)?;
        frame.plot(
            "Present / missing",
            Plot::Bars,
            &[result.present as f64, result.missing as f64],
        )?;
        frame.control("Column", result.columns, result.column)
    }
}

impl ProfileRequest {
    fn profile(&self, work: &mut Work<'_>) -> Result<TableState, ProfileError> {
        if self.csv.len() > MAX_TABULAR_BYTES || self.anonymize_columns.len() > MAX_PROFILE_COLUMNS
        {
            return Err(ProfileError::Size);
        }
        let mut charge = |count: usize| {
            let units = u32::try_from(count).map_err(|_| ProfileError::Size)?;
            work.charge(units).map_err(|_| ProfileError::Budget)
        };
        charge(self.csv.len())?;
        // An empty name selects an unnamed column and still costs a lookup.
        charge(self.anonymize_columns.len())?;
        for value in self
            .filter_equals
            .iter()
            .flatten()
            .chain(&self.anonymize_columns)
        {
            charge(value.len())?;
        }
        let table = profile(
            &self.csv,
            &self.anonymize_columns,
            self.filter_equals.as_ref(),
            None,
            InputMode::Component,
        )?;
        let mut columns = Vec::with_capacity(table.columns.len());
        for column in table.columns {
            if [column.min, column.max, column.mean]
                .into_iter()
                .flatten()
                .any(|n| !n.is_finite())
            {
                return Err(ProfileError::NonFinite);
            }
            columns.push(ColumnStats {
                present: column.non_null_count,
                missing: column.null_count,
                distinct: column.distinct_count,
                min: column.min,
                max: column.max,
                mean: column.mean,
            });
        }
        Ok(TableState {
            rows: table.total_rows,
            matched: table.filtered.len(),
            columns: columns.into(),
        })
    }
}

/// Table refusal without names or cell contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProfileError {
    /// Input or list too large.
    Size,
    /// Missing CSV.
    Empty,
    /// No header after removing the byte order mark and blank lines.
    MissingHeader,
    /// Blank first row.
    BlankHeader,
    /// Malformed or excessive header.
    Header,
    /// Unknown anonymization column.
    UnknownColumn,
    /// A private column was requested as an aggregate.
    PrivateMetric,
    /// Malformed or misaligned row, counting data rows from one.
    Row(usize),
    /// Row ceiling exceeded.
    Rows,
    /// Unknown filter column.
    Filter,
    /// A numerical summary overflowed.
    NonFinite,
    /// Invalid selection.
    Selection,
    /// Insufficient work to process the input.
    Budget,
}

impl fmt::Display for ProfileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Size => write!(f, "csv exceeds maximum size ({MAX_TABULAR_BYTES} bytes)"),
            Self::Empty => f.write_str("csv payload must not be empty"),
            Self::MissingHeader => f.write_str("csv missing header line"),
            Self::BlankHeader => f.write_str("blank csv header"),
            Self::Header => f.write_str("invalid csv header"),
            Self::UnknownColumn => f.write_str("a column of anonymize_columns was not found"),
            Self::PrivateMetric => f.write_str("metric_column is to be anonymized"),
            Self::Rows => write!(f, "csv exceeds maximum row limit ({MAX_TABULAR_ROWS})"),
            Self::Row(index) => write!(f, "invalid csv row {index}"),
            Self::Filter => f.write_str("filter column not found"),
            Self::NonFinite => f.write_str("column summary overflow"),
            Self::Selection => f.write_str("invalid column selection"),
            Self::Budget => f.write_str("insufficient profile budget"),
        }
    }
}

impl core::error::Error for ProfileError {}
