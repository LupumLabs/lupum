//! A selected column's statistics, without publishing headers or preview rows.

use super::{InputMode, MAX_TABULAR_BYTES, MAX_TABULAR_ROWS, profile};
use crate::{
    input::Object,
    selection::{SelectionUpdate, bars},
};
use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use lupum::prelude::*;
use lupum::{Presentation, viewport::*};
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

/// Immutable column summaries and the last committed selection.
pub struct TableState {
    selected: u32,
    rows: usize,
    matched: usize,
    columns: Box<[ColumnStats]>,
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

/// A new request or a selection within the committed results.
pub enum ProfileAction {
    /// Prepare a new result set.
    Run(ProfileRequest),
    /// Select a zero-based column without replacing the results.
    Column(u32),
}

impl From<Object<ProfileRequest>> for ProfileAction {
    fn from(input: Object<ProfileRequest>) -> Self {
        Self::Run(input.0)
    }
}

impl Environment for Profile {
    type State = Option<TableState>;
    type Scratch = ();
    type Action = ProfileAction;
    type Delta = SelectionUpdate<TableState>;
    type Observation = ColumnSummary;
    type Certificate = ();
    type Refusal = lupum::NoRefusal;
    type Error = ProfileError;

    fn step(
        current: &Self::State,
        action: &Self::Action,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        let update = match action {
            ProfileAction::Run(input) => SelectionUpdate::Replace(input.profile(ctx.work())?),
            ProfileAction::Column(index) => SelectionUpdate::Select(*index),
        };
        let (table, column) = update.preview(current).ok_or(ProfileError::Selection)?;
        let stats = table
            .columns
            .get(column as usize)
            .ok_or(ProfileError::Selection)?;
        let output = ColumnSummary {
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
        Ok(Proposal::accept(update, output, ()))
    }

    fn commit(state: &mut Self::State, _: &mut (), update: Self::Delta) {
        match update {
            SelectionUpdate::Replace(next) => *state = Some(next),
            SelectionUpdate::Select(index) => {
                state.as_mut().expect("validated selection").selected = index
            }
        }
    }
}

impl Operation for Profile {
    type Input = Object<ProfileRequest>;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.tabular.profile",
            CapabilitySet::EMPTY,
            Limits::new(64, 4 << 20, 1 << 20)?,
        )
    }
}

impl Profile {
    /// Extract public numbers only. No input text becomes a renderer label.
    pub fn extract(
        source: Presentation<'_, Self>,
        request: &ViewRequest,
        ctx: &mut StepContext<'_>,
    ) -> Result<SceneFrame, ProfileError> {
        request
            .require_default_framing()
            .map_err(ProfileError::Scene)?;
        let (data, selected) = match source {
            Presentation::Committed(current) => current.as_ref().map(|data| (data, data.selected)),
            Presentation::Refused { reason, .. } => match *reason {},
            Presentation::Pending { current, delta, .. } => delta.preview(current),
        }
        .ok_or(ProfileError::Selection)?;
        ctx.work().charge(4).map_err(|_| ProfileError::Budget)?;
        data.frame(selected).map_err(ProfileError::Scene)
    }

    /// Host binding for the first control of the numeric view.
    pub fn choice() -> ControlBinding<ProfileAction> {
        ControlBinding::Choice {
            name: "Column",
            max_options: MAX_PROFILE_COLUMNS as u32,
            map: Box::new(|index| Some(ProfileAction::Column(index))),
        }
    }
}

impl TableState {
    fn frame(&self, selected: u32) -> Result<SceneFrame, SceneError> {
        let stats = self
            .columns
            .get(selected as usize)
            .ok_or(SceneError::Control)?;
        let mut scene = SceneBuilder::new(MeshSource::Screen);
        scene.add_layer(bars(
            "Present / missing",
            Box::new([stats.present as f32, stats.missing as f32]),
        ))?;
        scene.add_layer(bars(
            "Matched / distinct",
            Box::new([self.matched as f32, stats.distinct as f32]),
        ))?;
        scene.add_control(ViewportControl::Choice {
            name: "Column".into(),
            options: self.columns.len() as u32,
            selected,
        })?;
        scene.build()
    }
}

impl ProfileRequest {
    fn profile(&self, work: &mut Work<'_>) -> Result<TableState, ProfileError> {
        if self.csv.len() > MAX_TABULAR_BYTES || self.anonymize_columns.len() > MAX_PROFILE_COLUMNS
        {
            return Err(ProfileError::Size);
        }
        let mut charge = |count: usize| {
            let units = u64::try_from(count).map_err(|_| ProfileError::Size)?;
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
        let mut columns = Vec::new();
        columns
            .try_reserve_exact(table.columns.len())
            .map_err(|_| ProfileError::Storage)?;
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
            selected: 0,
            rows: table.total_rows,
            matched: table.filtered.len(),
            columns: columns.into(),
        })
    }
}

/// Table refusal without names or cell contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProfileError {
    /// Bounded scene construction failed.
    Scene(SceneError),
    /// The bounded column summary could not be reserved.
    Storage,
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
            Self::Scene(error) => error.fmt(f),
            Self::Storage => f.write_str("column summary storage unavailable"),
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

impl core::error::Error for ProfileError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Scene(error) => Some(error),
            _ => None,
        }
    }
}
