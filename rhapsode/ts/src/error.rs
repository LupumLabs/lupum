//! Map refusals at the Node boundary without exposing payloads.

use neon::{prelude::*, result::Throw, types::JsBigInt};
use rhapsode::FrameError;
use rhapsode::collections::CollectionError;
use rhapsode::domain::Scope;
use rhapsode::text::TextError;
use rhapsode::text::coords::CoordError;

use crate::convert::{element, scope};
use crate::record::{Field, refusal};

/// Why an edit is not made.
pub enum Refusal {
    Edit(CollectionError),
    Frame(FrameError),
    Thrown(Throw),
}

impl From<CollectionError> for Refusal {
    fn from(error: CollectionError) -> Self {
        Self::Edit(error)
    }
}

impl From<FrameError> for Refusal {
    fn from(error: FrameError) -> Self {
        Self::Frame(error)
    }
}

impl From<Throw> for Refusal {
    fn from(thrown: Throw) -> Self {
        Self::Thrown(thrown)
    }
}

impl Refusal {
    /// This runs JavaScript, so nothing may be borrowed.
    pub fn throw<T>(self, cx: &mut Cx, id: Scope) -> NeonResult<T> {
        match self {
            Self::Edit(error) => collection(cx, id, error),
            Self::Frame(error) => frame(cx, error),
            Self::Thrown(thrown) => Err(thrown),
        }
    }
}

/// Throws the refusal of a replica with this scope.
pub fn collection<T>(cx: &mut Cx, id: Scope, err: CollectionError) -> NeonResult<T> {
    let (code, message) = (err.code(), err.to_string());
    let fields = match err {
        CollectionError::ScopeMismatch { expected, received } => {
            let expected = scope(cx, expected)?.upcast();
            let received = scope(cx, received)?.upcast();
            vec![("expected", expected), ("received", received)]
        }
        CollectionError::WriterBehind {
            station,
            held,
            incoming,
        } => behind(cx, station, held, incoming),
        CollectionError::Conflict { dot } => vec![("element", element(cx, id, dot)?.upcast())],
        CollectionError::CounterExhausted { station } => {
            vec![("station", cx.number(station).upcast())]
        }
        CollectionError::LimitExceeded {
            resource,
            limit,
            required,
        } => {
            let mut fields = exceeded(cx, limit, required);
            fields.push(("resource", cx.string(resource.name()).upcast()));
            fields
        }
        _ => vec![],
    };
    refuse(cx, code, &message, fields)
}

fn exceeded<'a>(cx: &mut Cx<'a>, limit: usize, required: usize) -> Vec<Field<'a>> {
    let limit = cx.number(limit as f64).upcast();
    let required = JsBigInt::from_u64(cx, required as u64).upcast();
    vec![("limit", limit), ("required", required)]
}

fn behind<'a>(cx: &mut Cx<'a>, station: u32, held: u64, incoming: u64) -> Vec<Field<'a>> {
    let station = cx.number(station).upcast();
    let held = JsBigInt::from_u64(cx, held).upcast();
    let incoming = JsBigInt::from_u64(cx, incoming).upcast();
    vec![("station", station), ("held", held), ("incoming", incoming)]
}

fn refuse<'a, T>(
    cx: &mut Cx<'a>,
    code: &str,
    message: &str,
    mut fields: Vec<Field<'a>>,
) -> NeonResult<T> {
    fields.push(("code", cx.string(code).upcast()));
    let error = refusal(cx, message, &fields)?;
    cx.throw(error)
}

pub fn coded<T>(cx: &mut Cx, code: &str, message: &str) -> NeonResult<T> {
    refuse(cx, code, message, vec![])
}

pub fn frame<T>(cx: &mut Cx, err: FrameError) -> NeonResult<T> {
    match err {
        FrameError::Invalid(err) => text(cx, err),
        err => coded(cx, err.code(), &err.to_string()),
    }
}

/// The edit stands, so repeating it would apply it twice.
pub fn unreported<T>(cx: &mut Cx) -> NeonResult<T> {
    coded(
        cx,
        "ChangeUnavailable",
        "edit applied, but its change could not be encoded; use changesSince",
    )
}

/// The merge stands, so callers maintaining an external mirror must rebuild it from the replica.
pub fn delta_unavailable<T>(cx: &mut Cx) -> NeonResult<T> {
    coded(
        cx,
        "DeltaUnavailable",
        "change applied, but its delta could not be built; rebuild mirror from replica",
    )
}

pub fn coord<T>(cx: &mut Cx, err: CoordError) -> NeonResult<T> {
    coded(cx, err.code(), &err.to_string())
}

pub fn text<T>(cx: &mut Cx, err: TextError) -> NeonResult<T> {
    use TextError::*;
    let (code, message) = (err.code(), err.to_string());
    let fields = match err {
        InvalidRange { start, end, len } => [("start", start), ("end", end), ("length", len)]
            .map(|(name, at)| (name, cx.number(at as f64).upcast()))
            .to_vec(),
        LimitExceeded { limit, required } => exceeded(cx, limit, required),
        HistoryGap { station } => vec![("station", cx.number(station).upcast())],
        Premature { dot } => {
            let station = cx.number(dot.station()).upcast();
            let counter = JsBigInt::from_u64(cx, dot.counter()).upcast();
            vec![("station", station), ("counter", counter)]
        }
        WriterBehind {
            station,
            held,
            incoming,
        } => behind(cx, station, held, incoming),
        _ => vec![],
    };
    refuse(cx, code, &message, fields)
}
