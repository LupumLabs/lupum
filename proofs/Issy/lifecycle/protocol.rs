//! One owner and registration share an incarnation; neither is replaced independently.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Free(u32),
    Active(u32),
    Retiring(u32),
    Exhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Stale,
    NeedsOwner,
    Ready,
}

#[cfg_attr(issy_verify, issy::post(r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active entry_notification then (if entry_owner = Some entry_notification then Decision.Ready else Decision.NeedsOwner) else Decision.Stale)""#))]
pub fn dispatch(slot: Slot, notification: u32, owner: Option<u32>) -> Decision {
    match slot {
        Slot::Active(current) if current == notification => match owner {
            Some(present) if present == current => Decision::Ready,
            _ => Decision::NeedsOwner,
        },
        _ => Decision::Stale,
    }
}

pub fn retire(slot: &mut Slot, owner: u32) -> bool {
    match *slot {
        Slot::Active(current) if current == owner => {
            *slot = Slot::Retiring(current);
            true
        }
        _ => false,
    }
}

pub fn reclaim(slot: &mut Slot, owner: u32) -> bool {
    match *slot {
        Slot::Retiring(current) if current == owner => {
            *slot = match current.checked_add(1) {
                Some(next) => Slot::Free(next),
                None => Slot::Exhausted,
            };
            true
        }
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    pub incarnation: u32,
    pub value: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnqueueRefusal {
    Stale,
    Full,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pending {
    Empty,
    DiscardedStale,
    NeedsOwner,
}

pub fn enqueue(slot: Slot, queued: &mut Option<Event>, event: Event) -> Result<(), EnqueueRefusal> {
    if dispatch(slot, event.incarnation, None) == Decision::Stale {
        return Err(EnqueueRefusal::Stale);
    }
    if queued.is_some() {
        return Err(EnqueueRefusal::Full);
    }
    *queued = Some(event);
    Ok(())
}

pub fn poll(slot: Slot, queued: &mut Option<Event>) -> Pending {
    match *queued {
        None => Pending::Empty,
        Some(event) => match dispatch(slot, event.incarnation, None) {
            Decision::Stale => {
                *queued = None;
                Pending::DiscardedStale
            }
            Decision::NeedsOwner | Decision::Ready => Pending::NeedsOwner,
        },
    }
}

pub fn take(slot: Slot, queued: &mut Option<Event>, owner: u32) -> Result<Event, Pending> {
    let Some(event) = *queued else {
        return Err(Pending::Empty);
    };
    match dispatch(slot, event.incarnation, Some(owner)) {
        Decision::Stale => {
            *queued = None;
            Err(Pending::DiscardedStale)
        }
        Decision::NeedsOwner => Err(Pending::NeedsOwner),
        Decision::Ready => {
            *queued = None;
            Ok(event)
        }
    }
}
