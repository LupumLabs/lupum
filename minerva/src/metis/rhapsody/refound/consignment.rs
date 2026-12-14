extern crate alloc;

use alloc::collections::BTreeMap;

use super::{RefoundMap, UnsealedStratum, base_rank};
use crate::metis::rhapsody::placement::{Anchor, Dot, Locus};
use crate::metis::rhapsody::thread::OrderThread;
use crate::metis::rhapsody::wire::apply_chain_step;
use crate::metis::{DotSet, Recension, Rhapsody};

impl Recension {
    /// Carries the final judged reading through the declaration's frozen map.
    ///
    /// Cut survivors retain their place even when deleted during the window:
    /// native content may still anchor them. Unmapped identities and deleted
    /// window births contribute no placement. The performed walk, including
    /// tombstones, determines the output order; old anchors and ranks do not.
    ///
    /// The caller supplies the cut-bound map. Only the epoch seal establishes
    /// authority to consign this reading.
    ///
    /// # Errors
    ///
    /// Returns the first pending testimony, then the first unplaced birth.
    pub(in crate::metis) fn consign_store(
        &self,
        map: &RefoundMap,
    ) -> Result<Rhapsody, UnsealedStratum> {
        if let Some(&dot) = self.pending().first() {
            return Err(UnsealedStratum { dot });
        }
        let performed = self.performed();
        if let Some(&dot) = performed.unplaced.first() {
            return Err(UnsealedStratum { dot });
        }

        let parts = ConsignmentParts::carry(&performed.thread, map);
        Ok(Rhapsody::from_parts(parts.skeleton, parts.visible))
    }
}

struct ConsignmentParts {
    skeleton: BTreeMap<Dot, Locus>,
    visible: DotSet,
}

impl ConsignmentParts {
    fn carry(thread: &OrderThread, map: &RefoundMap) -> Self {
        let mut skeleton = BTreeMap::new();
        let mut visible_set = DotSet::new();
        let mut cursor = ConsignmentCursor::new();
        let mut slots = thread.slots();
        while let Some((old, visible)) = slots.next_slot() {
            if let Some((dot, locus)) = cursor.carry(map, old, visible) {
                let _ = skeleton.insert(dot, locus);
                if visible {
                    let _ = visible_set.insert(dot);
                }
            }
        }
        Self {
            skeleton,
            visible: visible_set,
        }
    }
}

struct ConsignmentCursor {
    previous: Option<(Dot, Locus)>,
}

impl ConsignmentCursor {
    const fn new() -> Self {
        Self { previous: None }
    }

    // Only carried images advance the chain; omitted slots leave it intact.
    fn carry(&mut self, map: &RefoundMap, old: Dot, visible: bool) -> Option<(Dot, Locus)> {
        let dot = map.translate(old)?;
        if !visible && old.counter() > map.ceilings.get(old.station()) {
            return None;
        }
        let locus = match self.previous {
            Some((previous, locus))
                if previous.station() == dot.station()
                    && previous.counter().checked_add(1) == Some(dot.counter()) =>
            {
                apply_chain_step(previous.into(), &locus, 0)
            }
            Some((previous, _)) => Locus {
                anchor: Anchor::After(previous.into()),
                rank: base_rank(dot.station()),
            },
            None => Locus {
                anchor: Anchor::Origin,
                rank: base_rank(dot.station()),
            },
        };
        self.previous = Some((dot, locus));
        self.previous
    }
}

#[allow(dead_code)]
fn consignment_cursor_extraction_root(
    cursor: &mut ConsignmentCursor,
    map: &RefoundMap,
    old: Dot,
    visible: bool,
) -> Option<(Dot, Locus)> {
    cursor.carry(map, old, visible)
}

#[allow(dead_code)]
const fn consignment_cursor_new_extraction_root() -> ConsignmentCursor {
    ConsignmentCursor::new()
}

#[allow(dead_code)]
fn consignment_parts_extraction_root(thread: &OrderThread, map: &RefoundMap) -> ConsignmentParts {
    ConsignmentParts::carry(thread, map)
}
