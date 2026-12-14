use serde::Serialize;
use serde_json::Value;

use super::{Error, MAX_DEPTH, MAX_LLBC_BYTES, MAX_NODES, Reason, Result};

fn error(error: crate::encoding::Error) -> Error {
    Error::new(
        match error.reason {
            crate::encoding::Reason::Encoding => Reason::Encoding,
            crate::encoding::Reason::Limit => Reason::Limit,
        },
        error.detail,
    )
}

pub(super) fn parse(input: &str) -> Result<Value> {
    crate::encoding::parse(input, MAX_LLBC_BYTES, MAX_DEPTH, MAX_NODES).map_err(error)
}

pub(super) fn bounded_json(value: &impl Serialize, pretty: bool, limit: usize) -> Result<String> {
    crate::encoding::bounded_json(value, pretty, limit).map_err(error)
}
