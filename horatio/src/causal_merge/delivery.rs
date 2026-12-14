//! Closed admission for the two monomorphic Dotted callers.

use super::{Result, error, input_identity, need, text};
use serde_json::{Value, json};

/// Payload selected for static dispatch of the public merge.
#[derive(Clone, Copy, Debug)]
pub enum Delivery {
    /// Original byte-valued frame.
    U8,
    /// Projected frame.
    Bool,
}

impl Delivery {
    /// Both sides of the delivery square must be admitted.
    pub const BOTH: [Self; 2] = [Self::U8, Self::Bool];

    /// Name shared by the replay inventory and Lean owner.
    pub fn module(self) -> &'static str {
        match self {
            Self::U8 => "DeliveryU8",
            Self::Bool => "DeliveryBool",
        }
    }

    /// Aeneas expects the last component of a temporary's type name to be
    /// an identifier. Drop just the DotFun display name’s trailing
    /// instantiation. Its type id and all uses stay intact.
    pub fn normalize(self, mut raw: Value, pins: &Value) -> Result<Value> {
        let lane = self.module();
        need(
            input_identity(&raw)? == text(&pins["rawInputSha256"], lane)?,
            lane,
            "unadmitted caller capture",
        )?;
        let name = raw
            .pointer_mut("/translated/type_decls/1/item_meta/name")
            .and_then(Value::as_array_mut)
            .ok_or_else(|| error(lane, "missing DotFun name"))?;
        let scalar = match self {
            Self::U8 => json!({"UInt":"U8"}),
            Self::Bool => json!("Bool"),
        };
        need(
            name.len() == 5
                && name[3] == json!({"Ident":["DotFun",0]})
                && name[4]["Instantiated"]["skip_binder"]["types"]
                    == json!([{"Untagged":{"Literal":scalar}}]),
            lane,
            "expected the selected DotFun instantiation",
        )?;
        name.pop();
        need(
            input_identity(&raw)? == text(&pins["normalizedOutputSha256"], lane)?,
            lane,
            "unexpected caller normalization",
        )?;
        Ok(raw)
    }
}
