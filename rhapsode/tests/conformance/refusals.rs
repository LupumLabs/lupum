//! The code and fields by which every language names a refusal.

use rhapsode::FrameError;
use rhapsode::text::TextError;
use serde_json::{Value, json};

use crate::wide;

#[derive(PartialEq)]
pub struct Refusal(pub Value);

impl Refusal {
    pub fn code(code: &str) -> Self {
        Self::with(code, Value::Null)
    }

    /// A refusal that tells more than its code.
    pub fn with(code: &str, mut fields: Value) -> Self {
        fields["code"] = code.into();
        Self(fields)
    }
}

impl From<TextError> for Refusal {
    fn from(error: TextError) -> Self {
        let code = error.code();
        let fields = match error {
            TextError::InvalidRange { start, end, len } => {
                json!({"start": start, "end": end, "length": len})
            }
            TextError::LimitExceeded { limit, required } => {
                json!({"limit": limit, "required": required})
            }
            TextError::HistoryGap { station } => json!({ "station": station }),
            TextError::Premature { dot } => {
                json!({"station": dot.station(), "counter": wide(dot.counter())})
            }
            TextError::WriterBehind {
                station,
                held,
                incoming,
            } => {
                json!({"station": station, "held": wide(held), "incoming": wide(incoming)})
            }
            _ => Value::Null,
        };
        Self::with(code, fields)
    }
}

impl From<FrameError> for Refusal {
    fn from(error: FrameError) -> Self {
        match error {
            FrameError::Invalid(error) => error.into(),
            error => Self::code(error.code()),
        }
    }
}
