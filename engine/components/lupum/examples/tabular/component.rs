//! Count occupancy without retaining any label, cell, digest or padded row.

extern crate alloc;

use alloc::{string::String, sync::Arc, vec::Vec};

use lupum::view::{Frame, Plot, ViewError};
use lupum::{CapabilitySet, Component, DefinitionError, Event, Limits, Manifest, Step, Work};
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

#[derive(Serialize, Deserialize)]
pub struct Summary {
    column: u32,
    columns: u32,
    rows: u16,
    present: u16,
    missing: u16,
}

#[derive(Clone)]
pub struct Counts {
    rows: u16,
    // A selection shares the immutable counts with the still-visible state.
    present: Arc<[u16]>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Size,
    Header,
    Rows,
    Row,
    Column,
    Budget,
}

impl Component for Tabular {
    type State = Option<Counts>;
    type Input = Request;
    type Output = Summary;
    type Error = Error;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            NAME,
            CapabilitySet::EMPTY,
            Limits::new(64, 2_000_000, 1 << 20)?,
        )
    }

    fn compute(
        current: &Self::State,
        event: Event<'_, Request>,
        work: &mut Work<'_>,
    ) -> Result<Step<Self::State, Summary>, Error> {
        let (counts, column) = match event {
            Event::Run(request) => (analyze(&request.csv, work)?, 0),
            Event::Select { control: 0, option } => (current.clone().ok_or(Error::Column)?, option),
            Event::Select { .. } => return Err(Error::Column),
        };
        let present = *counts.present.get(column as usize).ok_or(Error::Column)?;
        let output = Summary {
            column,
            columns: counts.present.len() as u32,
            rows: counts.rows,
            present,
            missing: counts.rows - present,
        };
        Ok(Step::new(Some(counts), output))
    }

    fn view(visible: &Summary, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Matched rows", visible.rows.into())?;
        frame.plot(
            "Present / missing",
            Plot::Bars,
            &[visible.present.into(), visible.missing.into()],
        )?;
        frame.control("Column", visible.columns, visible.column)
    }
}

fn analyze(csv: &str, work: &mut Work<'_>) -> Result<Counts, Error> {
    if csv.len() > MAX_BYTES {
        return Err(Error::Size);
    }
    work.charge(csv.len() as u32).map_err(|_| Error::Budget)?;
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
