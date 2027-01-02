//! Integer transitions shared by the runtime and the extracted model.
//! Keep these roots available even in the no-default-features extraction.

#[cfg_attr(not(feature = "viewport"), allow(dead_code))]
pub(crate) mod clock_grid;
#[cfg_attr(not(feature = "viewport"), allow(dead_code))]
pub(crate) mod scene_budget;
#[cfg_attr(not(feature = "rlvr"), allow(dead_code))]
pub(crate) mod score_gate;
pub(crate) mod step_fsm;
pub(crate) mod work_meter;
