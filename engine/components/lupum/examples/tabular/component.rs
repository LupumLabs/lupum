//! Count occupancy without retaining any label, cell, digest or padded row.

extern crate alloc;

use alloc::{boxed::Box, string::String, vec::Vec};

use lupum::prelude::*;
#[cfg(feature = "viewport")]
use lupum::{HostPolicy, Presentation, Rollout, viewport::*};
use serde::{Deserialize, Serialize};

pub const NAME: &str = "lupum.tabular.analyze";
pub const MAX_BYTES: usize = 512 * 1024;
pub const MAX_ROWS: u16 = 5_000;

pub struct Tabular;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    csv: String,
}

#[derive(Serialize)]
pub struct Summary {
    column: u32,
    columns: u32,
    rows: u16,
    present: u16,
    missing: u16,
}

pub enum Update {
    Replace(Counts),
    #[cfg(feature = "viewport")]
    Select(u32),
}

pub struct Counts {
    selected: u32,
    rows: u16,
    present: Box<[u16]>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Size,
    Header,
    Rows,
    Row,
    Column,
    Budget,
    #[cfg(feature = "viewport")]
    Scene(SceneError),
}

/// A new request or a selection within the committed results.
pub enum TableAction {
    /// Prepare a new result set.
    Run(Request),
    /// Select a zero-based column without replacing the results.
    #[cfg(feature = "viewport")]
    Column(u32),
}

impl From<Request> for TableAction {
    fn from(input: Request) -> Self {
        Self::Run(input)
    }
}

impl Environment for Tabular {
    type State = Option<Counts>;
    type Scratch = ();
    type Action = TableAction;
    type Delta = Update;
    type Observation = Summary;
    type Certificate = ();
    type Refusal = lupum::NoRefusal;
    type Error = Error;

    fn step(
        _current: &Self::State,
        action: &Self::Action,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        let update = match action {
            TableAction::Run(input) => Update::Replace(analyze(&input.csv, ctx.work())?),
            #[cfg(feature = "viewport")]
            TableAction::Column(index) => Update::Select(*index),
        };
        let output = match &update {
            Update::Replace(counts) => counts.summary(counts.selected)?,
            #[cfg(feature = "viewport")]
            Update::Select(column) => _current.as_ref().ok_or(Error::Column)?.summary(*column)?,
        };
        Ok(Proposal::accept(update, output, ()))
    }

    fn commit(state: &mut Self::State, _: &mut (), update: Self::Delta) {
        match update {
            Update::Replace(counts) => *state = Some(counts),
            #[cfg(feature = "viewport")]
            Update::Select(column) => state.as_mut().expect("validated column").selected = column,
        }
    }
}

impl Counts {
    fn summary(&self, column: u32) -> Result<Summary, Error> {
        let present = *self.present.get(column as usize).ok_or(Error::Column)?;
        Ok(Summary {
            column,
            columns: self.present.len() as u32,
            rows: self.rows,
            present,
            missing: self.rows - present,
        })
    }
}

impl Operation for Tabular {
    type Input = Request;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            NAME,
            CapabilitySet::EMPTY,
            Limits::new(64, 2_000_000, 1 << 20)?,
        )
    }
}

#[cfg(feature = "viewport")]
fn extract(
    source: Presentation<'_, Tabular>,
    request: &ViewRequest,
    ctx: &mut StepContext<'_>,
) -> Result<SceneFrame, Error> {
    request.require_default_framing().map_err(Error::Scene)?;
    ctx.work().charge(1).map_err(|_| Error::Budget)?;
    let summary;
    let selected = match source {
        Presentation::Refused { reason, .. } => match *reason {},
        Presentation::Pending { observation, .. } => observation,
        Presentation::Committed(counts) => {
            let counts = counts.as_ref().ok_or(Error::Column)?;
            summary = counts.summary(counts.selected)?;
            &summary
        }
    };
    selected.frame().map_err(Error::Scene)
}

#[cfg(feature = "viewport")]
impl Summary {
    fn frame(&self) -> Result<SceneFrame, SceneError> {
        let mut scene = SceneBuilder::new(MeshSource::Screen);
        scene.add_layer(RenderLayer::Series1D(Series1D {
            name: "Present / missing".into(),
            style: SeriesStyle::Bars,
            data: SeriesData::Samples(Box::new([self.present.into(), self.missing.into()])),
            x_origin: 0.0,
            x_stride: 1.0,
            x_unit: "1".into(),
            y_unit: "1".into(),
            scale_to_si: 1.0,
            y_offset_si: 0.0,
            range: [0.0, self.rows.max(1).into()],
            exact_zero: true,
            time_base: None,
        }))?;
        scene.add_control(ViewportControl::Choice {
            name: "Column".into(),
            options: self.columns,
            selected: self.column,
        })?;
        scene.build()
    }
}

#[cfg(feature = "viewport")]
pub fn interactive(host: &HostPolicy, limits: Limits) -> Rollout<Tabular> {
    let mut app = EnvAppBuilder::<Tabular>::new(None, (), limits, 1);
    app.add_view(ViewId::DEFAULT, extract).unwrap();
    let mut bindings = ControlBindings::default();
    bindings
        .insert(
            0,
            ControlBinding::Choice {
                name: "Column",
                max_options: MAX_OPTIONS,
                map: Box::new(|column| Some(TableAction::Column(column))),
            },
        )
        .unwrap();
    Rollout::trusted_native_with_viewport(
        NAME,
        app.build().unwrap(),
        host,
        limits,
        ViewportPolicy::new(1024, 2).allow_controls(),
        bindings,
    )
    .unwrap()
}

fn analyze(csv: &str, work: &mut Work<'_>) -> Result<Counts, Error> {
    if csv.len() > MAX_BYTES {
        return Err(Error::Size);
    }
    work.charge(csv.len() as u64).map_err(|_| Error::Budget)?;
    let mut lines = csv.strip_prefix('\u{feff}').unwrap_or(csv).lines();
    let header = lines
        .next()
        .filter(|s| !s.trim().is_empty())
        .ok_or(Error::Header)?;
    let mut present = Vec::new();
    cells(header, |_, _| {
        present.push(0u16);
        Ok(())
    })?;
    let mut rows = 0;
    for line in lines.filter(|line| !line.trim().is_empty()) {
        if rows == MAX_ROWS {
            return Err(Error::Rows);
        }
        rows += 1;
        // An absent trailing cell contributes nothing. Never visit or allocate it.
        cells(line, |column, filled| {
            *present.get_mut(column).ok_or(Error::Row)? += u16::from(filled);
            Ok(())
        })?;
    }
    Ok(Counts {
        selected: 0,
        rows,
        present: present.into(),
    })
}

// One physical line per record, with doubled quotes inside a quoted field.
fn cells(line: &str, mut visit: impl FnMut(usize, bool) -> Result<(), Error>) -> Result<(), Error> {
    if line.contains('\r') {
        return Err(Error::Row);
    }
    let mut rest = line;
    for column in 0.. {
        let filled;
        if let Some(mut quoted) = rest.strip_prefix('"') {
            let mut escaped_quote = false;
            loop {
                let (part, after) = quoted.split_once('"').ok_or(Error::Row)?;
                if let Some(more) = after.strip_prefix('"') {
                    escaped_quote = true;
                    quoted = more;
                } else {
                    filled = escaped_quote || !part.trim().is_empty();
                    rest = after;
                    break;
                }
            }
        } else {
            let (plain, after) = rest.split_at(rest.find(',').unwrap_or(rest.len()));
            if plain.contains('"') {
                return Err(Error::Row);
            }
            filled = !plain.trim().is_empty();
            rest = after;
        }
        visit(column, filled)?;
        if rest.is_empty() {
            break;
        }
        rest = rest.strip_prefix(',').ok_or(Error::Row)?;
    }
    Ok(())
}
