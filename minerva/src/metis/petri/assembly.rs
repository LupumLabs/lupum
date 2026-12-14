//! Finite place fusion and explicit transition synchronization.
//!
//! A place map is injective within a component. Maps from different components
//! may meet at one global place, whose initial marking must agree. An event
//! selects at most one transition per component. Selected input and output
//! weights are added independently: produced tokens cannot fund consumption in
//! the same firing. These are contributing components, not overlapping views
//! of an already assembled event.

extern crate alloc;

use alloc::vec::Vec;

use super::{PetriAllocationError, PetriLimits, PetriNet, PetriTransition};

/// One checked component and its local-to-global place map.
#[derive(Clone, Copy, Debug)]
pub struct PetriComponent<'a> {
    /// The checked local net; its transition indices remain local.
    pub net: PetriNet<'a>,
    /// One distinct global index per local place.
    pub places: &'a [usize],
}

/// One global event, with one optional local action per component.
///
/// `None` means the component contributes no arcs to this event. It does not
/// prevent the event from changing a place shared with that component.
#[derive(Clone, Copy, Debug)]
pub struct PetriEvent<'a> {
    /// Entries are in component order. At least one must be `Some`.
    pub actions: &'a [Option<usize>],
}

/// Construction limits, separate from the resulting execution's firing budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PetriAssemblyLimits {
    /// Maximum number of components.
    pub components: usize,
    /// Maximum sum of component place counts, including shared occurrences.
    pub bindings: usize,
    /// Maximum number of dense arc entries: twice places times events.
    pub weights: usize,
    /// Maximum dimensions of the assembled net.
    pub net: PetriLimits,
}

/// Which independently accumulated arc row overflowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PetriArcSide {
    /// Input demand.
    Pre,
    /// Output production.
    Post,
}

/// A refused finite assembly; no live execution is changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PetriAssemblyError {
    /// Too many component descriptors.
    #[error("Petri component count exceeds the limit")]
    Components,
    /// Too many global places.
    #[error("Petri assembled place count exceeds the limit")]
    Places,
    /// Too many global events.
    #[error("Petri assembled transition count exceeds the limit")]
    Transitions,
    /// Too many local place occurrences.
    #[error("Petri place-binding count exceeds the limit")]
    Bindings,
    /// Too many dense arc entries.
    #[error("Petri assembled arc table exceeds the limit")]
    Weights,
    /// A construction-size calculation overflowed `usize`.
    #[error("Petri assembly size overflow")]
    SizeOverflow,
    /// The component's place-map length differs from its marking width.
    #[error("Petri component {component} has an invalid place-map width")]
    PlaceMap {
        /// Component index.
        component: usize,
    },
    /// A local place maps outside the global place domain.
    #[error("Petri component {component} local place {local} maps outside the global net")]
    Place {
        /// Component index.
        component: usize,
        /// Local place index.
        local: usize,
    },
    /// A component maps two of its own places to one global place.
    #[error("Petri component {component} repeats global place {place}")]
    DuplicatePlace {
        /// Component index.
        component: usize,
        /// Repeated global place index.
        place: usize,
    },
    /// Two components assign different initial markings to a shared place.
    #[error("Petri components disagree on initial marking at place {place}")]
    Initial {
        /// Global place index.
        place: usize,
    },
    /// No component accounts for a global place.
    #[error("Petri global place {place} is unbound")]
    UnboundPlace {
        /// Global place index.
        place: usize,
    },
    /// The event does not contain one optional action per component.
    #[error("Petri event {event} has an invalid selection width")]
    SelectionWidth {
        /// Global event index.
        event: usize,
    },
    /// A selected local action is outside its component's transition table.
    #[error("Petri event {event} selects an invalid action in component {component}")]
    Action {
        /// Global event index.
        event: usize,
        /// Component index.
        component: usize,
    },
    /// An event selects no component action.
    #[error("Petri event {event} has no participant")]
    EmptyEvent {
        /// Global event index.
        event: usize,
    },
    /// Summed arc weights do not fit the runtime token type.
    #[error("Petri event {event} arc overflow at place {place} ({side:?})")]
    WeightOverflow {
        /// Global event index.
        event: usize,
        /// Global place index.
        place: usize,
        /// Overflowing input or output sum.
        side: PetriArcSide,
    },
    /// Construction storage could not be reserved.
    #[error("could not allocate Petri assembly storage")]
    Allocation,
}

/// Owned dense tables resulting from finite composition.
///
/// Global action indices are exactly the supplied event order. Shared initial
/// markings are identified, while participating arc weights are added. This
/// compiles token structure only: physical guards, reset providers, observable
/// labels, and local-state composition remain caller responsibilities.
///
/// The owned weights and their borrowed row descriptors have separate owners,
/// so no self-referential allocation or leaked storage is needed:
///
/// ```
/// use minerva::metis::{PetriAssembly, PetriAssemblyLimits, PetriComponent,
///     PetriEvent, PetriLimits, PetriNet, PetriTransition};
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let rows = [PetriTransition { pre: &[1], post: &[0] }];
/// let dimensions = PetriLimits { places: 1, transitions: 1 };
/// let local = PetriNet::check(&[1], &rows, dimensions)?;
/// let components = [PetriComponent { net: local, places: &[0] }];
/// let events = [PetriEvent { actions: &[Some(0)] }];
/// let assembly = PetriAssembly::assemble(&components, &events, 1,
///     PetriAssemblyLimits { components: 1, bindings: 1, weights: 2, net: dimensions })?;
/// let table = assembly.transitions()?;
/// let net = PetriNet::check(assembly.initial(), &table, dimensions)?;
/// let mut execution = net.start((), 1)?;
/// execution.prepare(0)?.apply(|_, _, _| Ok::<_, core::convert::Infallible>(()))?;
/// assert_eq!(execution.marking(), &[0]);
/// # Ok(())
/// # }
/// ```
#[derive(Debug)]
pub struct PetriAssembly {
    initial: Vec<u64>,
    pre: Vec<u64>,
    post: Vec<u64>,
    events: usize,
}

impl PetriAssembly {
    /// Assemble checked components using explicit place maps and event selections.
    ///
    /// Shape, dimension, mapping and selection checks precede allocation. Initial
    /// agreement, coverage and weight overflow are checked while filling private
    /// output storage. On failure all partial storage is dropped. There is no
    /// implicit event pairing, hidden transition, or token creation at shared places.
    ///
    /// # Errors
    /// Refuses invalid maps/selections, incompatible initial markings, exceeded
    /// limits, arithmetic overflow or allocation failure.
    pub fn assemble(
        components: &[PetriComponent<'_>],
        events: &[PetriEvent<'_>],
        places: usize,
        limits: PetriAssemblyLimits,
    ) -> Result<Self, PetriAssemblyError> {
        let entries = check_layout(components, events, places, limits)?;
        let mut initial = filled(places, 0)?;
        let mut assigned = filled(places, false)?;
        bind_components(components, &mut initial, &mut assigned)?;
        check_coverage(&assigned)?;
        let mut pre = filled(entries, 0)?;
        let mut post = filled(entries, 0)?;
        compile_events(components, events, places, &mut pre, &mut post)?;
        Ok(Self {
            initial,
            pre,
            post,
            events: events.len(),
        })
    }

    /// The agreed global initial marking, with one entry per global place.
    #[must_use]
    pub fn initial(&self) -> &[u64] {
        &self.initial
    }

    /// Build a borrowed table usable directly by [`PetriNet::check`].
    ///
    /// Keep this table and the assembly alive while their net executes. Repeated
    /// calls build equivalent descriptors; they do not copy token authority.
    ///
    /// # Errors
    /// Refuses failure to reserve the event-count descriptor array.
    pub fn transitions(&self) -> Result<Vec<PetriTransition<'_>>, PetriAllocationError> {
        let mut rows = Vec::new();
        rows.try_reserve_exact(self.events)
            .map_err(|_| PetriAllocationError)?;
        let width = self.initial.len();
        for event in 0..self.events {
            let start = event * width;
            let end = start + width;
            rows.push(PetriTransition {
                pre: &self.pre[start..end],
                post: &self.post[start..end],
            });
        }
        Ok(rows)
    }
}

// Validate the complete finite source before reserving output storage.
fn check_layout(
    components: &[PetriComponent<'_>],
    events: &[PetriEvent<'_>],
    places: usize,
    limits: PetriAssemblyLimits,
) -> Result<usize, PetriAssemblyError> {
    if components.len() > limits.components {
        return Err(PetriAssemblyError::Components);
    }
    if places > limits.net.places {
        return Err(PetriAssemblyError::Places);
    }
    if events.len() > limits.net.transitions {
        return Err(PetriAssemblyError::Transitions);
    }
    let entries = places
        .checked_mul(events.len())
        .ok_or(PetriAssemblyError::SizeOverflow)?;
    let weights = entries
        .checked_mul(2)
        .ok_or(PetriAssemblyError::SizeOverflow)?;
    if weights > limits.weights {
        return Err(PetriAssemblyError::Weights);
    }
    check_bindings(components, limits.bindings)?;
    check_maps(components, places)?;
    check_events(components, events)?;
    Ok(entries)
}

fn check_bindings(
    components: &[PetriComponent<'_>],
    limit: usize,
) -> Result<(), PetriAssemblyError> {
    let mut bindings = 0_usize;
    let mut component = 0;
    while component < components.len() {
        let part = components[component];
        bindings = bindings
            .checked_add(part.net.initial.len())
            .ok_or(PetriAssemblyError::SizeOverflow)?;
        if bindings > limit {
            return Err(PetriAssemblyError::Bindings);
        }
        component += 1;
    }
    Ok(())
}

fn check_maps(components: &[PetriComponent<'_>], places: usize) -> Result<(), PetriAssemblyError> {
    let mut component = 0;
    while component < components.len() {
        let part = components[component];
        check_place_map(component, part.net.initial.len(), part.places, places)?;
        component += 1;
    }
    Ok(())
}

fn check_events(
    components: &[PetriComponent<'_>],
    events: &[PetriEvent<'_>],
) -> Result<(), PetriAssemblyError> {
    let mut event = 0;
    while event < events.len() {
        check_event(components, events[event].actions, event)?;
        event += 1;
    }
    Ok(())
}

fn bind_components(
    components: &[PetriComponent<'_>],
    initial: &mut [u64],
    assigned: &mut [bool],
) -> Result<(), PetriAssemblyError> {
    let mut component = 0;
    while component < components.len() {
        let part = components[component];
        bind_initial(part.net.initial, part.places, initial, assigned)?;
        component += 1;
    }
    Ok(())
}

fn compile_events(
    components: &[PetriComponent<'_>],
    events: &[PetriEvent<'_>],
    places: usize,
    pre: &mut [u64],
    post: &mut [u64],
) -> Result<(), PetriAssemblyError> {
    let mut event = 0;
    while event < events.len() {
        let start = event * places;
        let end = start + places;
        add_event(
            components,
            events[event].actions,
            &mut pre[start..end],
            &mut post[start..end],
            event,
        )?;
        event += 1;
    }
    Ok(())
}

// Each traversal has one loop. This keeps early refusal local to its source
// operation and exposes flat slice boundaries to checked extraction.
const fn check_place_map(
    component: usize,
    width: usize,
    map: &[usize],
    places: usize,
) -> Result<(), PetriAssemblyError> {
    if map.len() != width {
        return Err(PetriAssemblyError::PlaceMap { component });
    }
    let mut local = 0;
    while local < map.len() {
        let place = map[local];
        if place >= places {
            return Err(PetriAssemblyError::Place { component, local });
        }
        if in_prefix(map, local, place) {
            return Err(PetriAssemblyError::DuplicatePlace { component, place });
        }
        local += 1;
    }
    Ok(())
}

const fn in_prefix(map: &[usize], end: usize, place: usize) -> bool {
    let mut index = 0;
    while index < end {
        if map[index] == place {
            return true;
        }
        index += 1;
    }
    false
}

const fn check_event(
    components: &[PetriComponent<'_>],
    actions: &[Option<usize>],
    event: usize,
) -> Result<(), PetriAssemblyError> {
    if actions.len() != components.len() {
        return Err(PetriAssemblyError::SelectionWidth { event });
    }
    let mut participating = false;
    let mut component = 0;
    while component < actions.len() {
        if let Some(action) = actions[component] {
            participating = true;
            if action >= components[component].net.transitions.len() {
                return Err(PetriAssemblyError::Action { event, component });
            }
        }
        component += 1;
    }
    if participating {
        Ok(())
    } else {
        Err(PetriAssemblyError::EmptyEvent { event })
    }
}

const fn bind_initial(
    source: &[u64],
    map: &[usize],
    initial: &mut [u64],
    assigned: &mut [bool],
) -> Result<(), PetriAssemblyError> {
    let mut local = 0;
    while local < map.len() {
        let place = map[local];
        let value = source[local];
        if assigned[place] && initial[place] != value {
            return Err(PetriAssemblyError::Initial { place });
        }
        initial[place] = value;
        assigned[place] = true;
        local += 1;
    }
    Ok(())
}

const fn check_coverage(assigned: &[bool]) -> Result<(), PetriAssemblyError> {
    let mut place = 0;
    while place < assigned.len() {
        if !assigned[place] {
            return Err(PetriAssemblyError::UnboundPlace { place });
        }
        place += 1;
    }
    Ok(())
}

fn add_event(
    components: &[PetriComponent<'_>],
    actions: &[Option<usize>],
    pre: &mut [u64],
    post: &mut [u64],
    event: usize,
) -> Result<(), PetriAssemblyError> {
    let mut component = 0;
    while component < actions.len() {
        if let Some(action) = actions[component] {
            let part = components[component];
            let row = part.net.transitions[action];
            add_rows(part.places, row.pre, row.post, pre, post, event)?;
        }
        component += 1;
    }
    Ok(())
}

const fn add_rows(
    map: &[usize],
    source_pre: &[u64],
    source_post: &[u64],
    pre: &mut [u64],
    post: &mut [u64],
    event: usize,
) -> Result<(), PetriAssemblyError> {
    let mut local = 0;
    while local < map.len() {
        let place = map[local];
        let (next_pre, next_post) = match accumulate(
            pre[place],
            post[place],
            source_pre[local],
            source_post[local],
        ) {
            Ok(pair) => pair,
            Err(side) => return Err(PetriAssemblyError::WeightOverflow { event, place, side }),
        };
        pre[place] = next_pre;
        post[place] = next_post;
        local += 1;
    }
    Ok(())
}

fn filled<T: Clone>(len: usize, value: T) -> Result<Vec<T>, PetriAssemblyError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| PetriAssemblyError::Allocation)?;
    result.resize(len, value);
    Ok(result)
}

// A scalar source boundary for checked lowering: no descriptor or nested borrow.
const fn accumulate(
    pre: u64,
    post: u64,
    add_pre: u64,
    add_post: u64,
) -> Result<(u64, u64), PetriArcSide> {
    match pre.checked_add(add_pre) {
        None => Err(PetriArcSide::Pre),
        Some(pre) => match post.checked_add(add_post) {
            None => Err(PetriArcSide::Post),
            Some(post) => Ok((pre, post)),
        },
    }
}
