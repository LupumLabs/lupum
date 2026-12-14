extern crate alloc;

use super::DotSet;

mod dot_map;
mod pair;
mod store;

static BOTTOM: DotSet = DotSet::new();

pub use dot_map::{DotCollision, DotMap, DotMapIter};
pub use pair::{Dotted, UncoveredDot};
pub use store::DotStore;
