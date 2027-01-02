//! Remove each field once and reject leftovers before dispatch.

use alloc::string::String;
use serde_json::{Map, Value};

use super::ProtocolError;

pub(super) struct Fields {
    pub(super) map: Map<String, Value>,
    error: ProtocolError,
}

impl Fields {
    pub(super) const fn payload(map: Map<String, Value>) -> Self {
        Self {
            map,
            error: ProtocolError::Payload,
        }
    }

    pub(super) const fn answer(map: Map<String, Value>) -> Self {
        Self {
            map,
            error: ProtocolError::Answer,
        }
    }

    pub(super) fn take(&mut self, key: &str) -> Result<Value, ProtocolError> {
        self.map.remove(key).ok_or(self.error)
    }

    /// Optional boolean fields default to false when absent and accept explicit false for v2 interop.
    pub(super) fn flag(&mut self, key: &str) -> Result<bool, ProtocolError> {
        match self.map.remove(key) {
            None => Ok(false),
            Some(Value::Bool(value)) => Ok(value),
            Some(_) => Err(self.error),
        }
    }

    /// Receipt boolean fields default to false when absent and accept explicit false.
    pub(super) fn boolean(&mut self, key: &str) -> Result<bool, ProtocolError> {
        self.map
            .remove(key)
            .map_or(Ok(false), |v| v.as_bool().ok_or(self.error))
    }

    pub(super) fn number(&mut self, key: &str) -> Result<Option<u64>, ProtocolError> {
        self.map
            .remove(key)
            .map(|v| v.as_u64().ok_or(self.error))
            .transpose()
    }

    pub(super) fn end(self) -> Result<(), ProtocolError> {
        if self.map.is_empty() {
            Ok(())
        } else {
            Err(self.error)
        }
    }
}
