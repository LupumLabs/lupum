//! Finite named wiring with lexical link scopes and explicit joint events.
//!
//! Scope zero exports its links. A child scope restricts new links to its
//! descendants; lookup chooses the nearest declaration, including a shadowing
//! declaration with the wrong sort. Containment organizes immutable syntax, not
//! physical state or live execution ownership. Private wiring does not hide
//! event labels, marking observations, costs, or other runtime effects.

extern crate alloc;
use alloc::vec::Vec;

use super::{
    PetriAssembly, PetriAssemblyError, PetriAssemblyLimits, PetriComponent, PetriEvent, PetriNet,
};

/// A named resource, whose sort is a caller-defined compatibility identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PetriLink<'a> {
    /// Name in the declaring scope; compared exactly as UTF-8 text.
    pub name: &'a str,
    /// Required sort for every port attached to this link.
    pub sort: u32,
}

/// A lexical scope. Only scope zero has no parent; all other parents precede it.
#[derive(Clone, Copy, Debug)]
pub struct PetriScope<'a> {
    /// Parent index, strictly less than this scope's index.
    pub parent: Option<usize>,
    /// Distinct declarations local to this scope, in dense place order.
    pub links: &'a [PetriLink<'a>],
}

/// A local place's connection to a visible, sorted link.
#[derive(Clone, Copy, Debug)]
pub struct PetriPort<'a> {
    /// Link name, resolved in the component's scope and then its ancestors.
    pub link: &'a str,
    /// Expected resource sort. A mismatched nearest declaration is an error.
    pub sort: u32,
}

/// A checked net with a stable component identifier and named local interface.
#[derive(Clone, Copy, Debug)]
pub struct PetriNamedComponent<'a> {
    /// Unique identifier across the expression, used by event selections.
    pub name: &'a str,
    /// Scope containing this component.
    pub scope: usize,
    /// Immutable checked token net; no live execution authority is acquired.
    pub net: PetriNet<'a>,
    /// One port per local place, in the net's place order.
    pub ports: &'a [PetriPort<'a>],
    /// Distinct names for the local transitions, in the net's action order.
    pub actions: &'a [&'a str],
}

/// A named local action contributing to one global event.
#[derive(Clone, Copy, Debug)]
pub struct PetriActionRef<'a> {
    /// Component identifier.
    pub component: &'a str,
    /// Local action name.
    pub action: &'a str,
}

/// Explicit synchronization: each referenced component contributes one action.
#[derive(Clone, Copy, Debug)]
pub struct PetriNamedEvent<'a> {
    /// Unique global event name. Source order fixes the compiled action index.
    pub name: &'a str,
    /// Nonempty selections, with no component selected twice.
    pub actions: &'a [PetriActionRef<'a>],
}

/// A finite expression of containment, named connections and joint actions.
///
/// Components are parallel contributors. Connecting ports to one declaration
/// identifies a single resource; it never duplicates its initial marking.
/// Separate scopes can declare the same spelling without connecting those links.
/// Sort checking concerns the supplied identifiers, not physical/provider types.
#[derive(Clone, Copy, Debug)]
pub struct PetriExpression<'a> {
    /// Root scope followed by children in parent-before-child order.
    pub scopes: &'a [PetriScope<'a>],
    /// Named components, in layout order.
    pub components: &'a [PetriNamedComponent<'a>],
    /// The complete event alphabet, in compiled action order.
    pub events: &'a [PetriNamedEvent<'a>],
}

/// Finite construction bounds, independent of execution credits.
#[derive(Clone, Copy, Debug)]
pub struct PetriExpressionLimits {
    /// Maximum scope count, including the root.
    pub scopes: usize,
    /// Maximum total number of local action names.
    pub actions: usize,
    /// Maximum dense component/event entries and maximum supplied action references.
    pub selections: usize,
    /// Maximum total UTF-8 bytes of every supplied name and reference occurrence.
    pub name_bytes: usize,
    /// Component, binding, global place/event and dense arc limits.
    pub assembly: PetriAssemblyLimits,
}

/// The exceeded construction dimension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PetriExpressionBound {
    /// Scope nodes.
    Scopes,
    /// Component descriptors.
    Components,
    /// Declared links (global places).
    Places,
    /// Local place occurrences.
    Bindings,
    /// Local action names.
    Actions,
    /// Global events.
    Events,
    /// Dense optional selections or supplied action references.
    Selections,
    /// Dense arc entries.
    Weights,
    /// UTF-8 name bytes.
    NameBytes,
}

/// A refused expression. Coordinates identify the original source arrays.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PetriExpressionError {
    /// A construction dimension exceeds its bound.
    #[error("Petri expression exceeds {0:?} limit")]
    Limit(PetriExpressionBound),
    /// A construction-size calculation overflowed.
    #[error("Petri expression size overflow")]
    SizeOverflow,
    /// Missing root, invalid parent, or a component's out-of-range scope.
    #[error("invalid Petri scope {0}")]
    Scope(usize),
    /// Duplicate link: scope index, declaration index.
    #[error("duplicate Petri link at scope {0}, declaration {1}")]
    DuplicateLink(usize, usize),
    /// Duplicate component identifier at this index.
    #[error("duplicate Petri component name at {0}")]
    ComponentName(usize),
    /// Duplicate global event name at this index.
    #[error("duplicate Petri event name at {0}")]
    EventName(usize),
    /// Duplicate local action: component index, action index.
    #[error("duplicate Petri action at component {0}, action {1}")]
    ActionName(usize, usize),
    /// A component's port count differs from its net width.
    #[error("invalid port count at Petri component {0}")]
    PortWidth(usize),
    /// A component's action-name count differs from its transition count.
    #[error("invalid action-name count at Petri component {0}")]
    ActionWidth(usize),
    /// Unresolved link: component index, local place index.
    #[error("missing link at Petri component {0}, place {1}")]
    MissingLink(usize, usize),
    /// Sort mismatch: component index, local place index.
    #[error("link sort mismatch at Petri component {0}, place {1}")]
    Sort(usize, usize),
    /// Two local places connect to one link: component index, later local place.
    #[error("aliased ports at Petri component {0}, place {1}")]
    AliasedPorts(usize, usize),
    /// A global event has no participant.
    #[error("empty Petri event {0}")]
    EmptyEvent(usize),
    /// Unresolved component: event index, reference index.
    #[error("missing component at Petri event {0}, selection {1}")]
    MissingComponent(usize, usize),
    /// Unresolved local action: event index, reference index.
    #[error("missing action at Petri event {0}, selection {1}")]
    MissingAction(usize, usize),
    /// Repeated component: event index, reference index.
    #[error("repeated component at Petri event {0}, selection {1}")]
    RepeatedComponent(usize, usize),
    /// Construction storage could not be reserved.
    #[error("could not allocate Petri expression storage")]
    Allocation,
    /// Initial agreement, coverage, arc accumulation or allocation failed in assembly.
    #[error(transparent)]
    Assembly(#[from] PetriAssemblyError),
}

/// Owned token tables with the resolved source layout retained for caller proofs.
///
/// The source descriptor is borrowed and immutable. Layout is explanatory data;
/// it is not an attestation of compiler correctness or a runtime access-control
/// boundary. Event names remain observable even when all their links are private.
#[derive(Debug)]
pub struct PetriCompiledExpression<'a> {
    source: PetriExpression<'a>,
    assembly: PetriAssembly,
    offsets: Vec<usize>,
    maps: Vec<usize>,
    selections: Vec<Option<usize>>,
}

impl<'a> PetriCompiledExpression<'a> {
    /// Owned tables for the existing checked net and executor.
    #[must_use]
    pub const fn assembly(&self) -> &PetriAssembly {
        &self.assembly
    }

    /// The exported resource declarations. Only the root contributes exports.
    #[must_use]
    pub const fn exports(&self) -> &'a [PetriLink<'a>] {
        self.source.scopes[0].links
    }

    /// Resolve an exported name to its global place. Child declarations are private.
    #[must_use]
    pub fn exported_place(&self, name: &str) -> Option<usize> {
        self.exports().iter().position(|link| link.name == name)
    }

    /// Resolve a component identifier to its layout index.
    #[must_use]
    pub fn component_index(&self, name: &str) -> Option<usize> {
        component_index(self.source.components, name)
    }

    /// Resolve a global event name to the actual compiled transition index.
    #[must_use]
    pub fn event_index(&self, name: &str) -> Option<usize> {
        self.source
            .events
            .iter()
            .position(|event| event.name == name)
    }

    /// Recover the source name of a compiled global event.
    #[must_use]
    pub fn event_name(&self, event: usize) -> Option<&'a str> {
        self.source.events.get(event).map(|event| event.name)
    }

    /// Exact local-to-global place map of one component.
    #[must_use]
    pub fn component_places(&self, component: usize) -> Option<&[usize]> {
        if component >= self.source.components.len() {
            return None;
        }
        Some(&self.maps[self.offsets[component]..self.offsets[component + 1]])
    }

    /// Exact optional local actions for one global event, in component order.
    #[must_use]
    pub fn selected_actions(&self, event: usize) -> Option<&[Option<usize>]> {
        if event >= self.source.events.len() {
            return None;
        }
        let start = event * self.source.components.len();
        Some(&self.selections[start..start + self.source.components.len()])
    }
}

#[derive(Clone, Copy)]
struct Sizes {
    places: usize,
    bindings: usize,
    selections: usize,
}

impl<'a> PetriExpression<'a> {
    /// Resolve lexical wiring and named events, then assemble their token tables.
    ///
    /// All name, shape, scope, sort and selection checks precede allocation.
    /// Initial agreement, unused declarations and arc overflow are subsequently
    /// checked by `PetriAssembly`. Place indices follow scope/declaration order;
    /// event indices follow source order. Names need not be ASCII or nonempty.
    ///
    /// # Errors
    /// Refuses invalid interfaces, exceeded limits, allocation failure or a
    /// token-table assembly error. No live component execution is accessed.
    pub fn compile(
        self,
        limits: PetriExpressionLimits,
    ) -> Result<PetriCompiledExpression<'a>, PetriExpressionError> {
        let sizes = check_sizes(self, limits)?;
        check_scopes(self.scopes)?;
        check_components(self)?;
        check_events(self)?;

        let mut offsets = reserved(
            self.components
                .len()
                .checked_add(1)
                .ok_or(PetriExpressionError::SizeOverflow)?,
        )?;
        let mut maps = reserved(sizes.bindings)?;
        offsets.push(0);
        for (component, part) in self.components.iter().enumerate() {
            for (local, port) in part.ports.iter().enumerate() {
                let (scope, link) = resolve_link(self.scopes, part.scope, port.link)
                    .ok_or(PetriExpressionError::MissingLink(component, local))?;
                maps.push(global_place(self.scopes, scope, link));
            }
            offsets.push(maps.len());
        }
        let mut selections = reserved(sizes.selections)?;
        selections.resize(sizes.selections, None);
        for (event, entry) in self.events.iter().enumerate() {
            for (selection, reference) in entry.actions.iter().enumerate() {
                let component = component_index(self.components, reference.component)
                    .ok_or(PetriExpressionError::MissingComponent(event, selection))?;
                let action = action_index(self.components[component].actions, reference.action)
                    .ok_or(PetriExpressionError::MissingAction(event, selection))?;
                selections[event * self.components.len() + component] = Some(action);
            }
        }
        let mut components = reserved(self.components.len())?;
        for (component, part) in self.components.iter().enumerate() {
            components.push(PetriComponent {
                net: part.net,
                places: &maps[offsets[component]..offsets[component + 1]],
            });
        }
        let mut events = reserved(self.events.len())?;
        for event in 0..self.events.len() {
            let start = event * self.components.len();
            events.push(PetriEvent {
                actions: &selections[start..start + self.components.len()],
            });
        }
        let assembly =
            PetriAssembly::assemble(&components, &events, sizes.places, limits.assembly)?;
        Ok(PetriCompiledExpression {
            source: self,
            assembly,
            offsets,
            maps,
            selections,
        })
    }
}

fn reserved<T>(capacity: usize) -> Result<Vec<T>, PetriExpressionError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(capacity)
        .map_err(|_| PetriExpressionError::Allocation)?;
    Ok(result)
}

const fn bounded(
    value: usize,
    limit: usize,
    kind: PetriExpressionBound,
) -> Result<usize, PetriExpressionError> {
    if value > limit {
        Err(PetriExpressionError::Limit(kind))
    } else {
        Ok(value)
    }
}

fn add(
    total: usize,
    amount: usize,
    limit: usize,
    kind: PetriExpressionBound,
) -> Result<usize, PetriExpressionError> {
    bounded(
        total
            .checked_add(amount)
            .ok_or(PetriExpressionError::SizeOverflow)?,
        limit,
        kind,
    )
}

fn check_sizes(
    source: PetriExpression<'_>,
    limits: PetriExpressionLimits,
) -> Result<Sizes, PetriExpressionError> {
    use PetriExpressionBound as Bound;
    let _ = bounded(source.scopes.len(), limits.scopes, Bound::Scopes)?;
    let _ = bounded(
        source.components.len(),
        limits.assembly.components,
        Bound::Components,
    )?;
    let _ = bounded(
        source.events.len(),
        limits.assembly.net.transitions,
        Bound::Events,
    )?;
    let selections = bounded(
        source
            .components
            .len()
            .checked_mul(source.events.len())
            .ok_or(PetriExpressionError::SizeOverflow)?,
        limits.selections,
        Bound::Selections,
    )?;
    let mut places = 0;
    for scope in source.scopes {
        places = add(
            places,
            scope.links.len(),
            limits.assembly.net.places,
            Bound::Places,
        )?;
    }
    let weights = places
        .checked_mul(source.events.len())
        .and_then(|n| n.checked_mul(2))
        .ok_or(PetriExpressionError::SizeOverflow)?;
    let _ = bounded(weights, limits.assembly.weights, Bound::Weights)?;
    let mut bindings = 0;
    let mut actions = 0;
    for part in source.components {
        bindings = add(
            bindings,
            part.ports.len(),
            limits.assembly.bindings,
            Bound::Bindings,
        )?;
        actions = add(actions, part.actions.len(), limits.actions, Bound::Actions)?;
    }
    let mut references = 0;
    for event in source.events {
        references = add(
            references,
            event.actions.len(),
            limits.selections,
            Bound::Selections,
        )?;
    }
    let mut bytes = 0;
    for scope in source.scopes {
        for link in scope.links {
            bytes = add(bytes, link.name.len(), limits.name_bytes, Bound::NameBytes)?;
        }
    }
    for part in source.components {
        bytes = add(bytes, part.name.len(), limits.name_bytes, Bound::NameBytes)?;
        for port in part.ports {
            bytes = add(bytes, port.link.len(), limits.name_bytes, Bound::NameBytes)?;
        }
        for action in part.actions {
            bytes = add(bytes, action.len(), limits.name_bytes, Bound::NameBytes)?;
        }
    }
    for event in source.events {
        bytes = add(bytes, event.name.len(), limits.name_bytes, Bound::NameBytes)?;
        for action in event.actions {
            bytes = add(
                bytes,
                action.component.len(),
                limits.name_bytes,
                Bound::NameBytes,
            )?;
            bytes = add(
                bytes,
                action.action.len(),
                limits.name_bytes,
                Bound::NameBytes,
            )?;
        }
    }
    Ok(Sizes {
        places,
        bindings,
        selections,
    })
}

fn check_scopes(scopes: &[PetriScope<'_>]) -> Result<(), PetriExpressionError> {
    if scopes.is_empty() {
        return Err(PetriExpressionError::Scope(0));
    }
    for (scope, entry) in scopes.iter().enumerate() {
        if !valid_parent(scope, entry.parent) {
            return Err(PetriExpressionError::Scope(scope));
        }
        for (link, declaration) in entry.links.iter().enumerate() {
            if entry.links[..link]
                .iter()
                .any(|prior| prior.name == declaration.name)
            {
                return Err(PetriExpressionError::DuplicateLink(scope, link));
            }
        }
    }
    Ok(())
}

// Root is parentless; every other scope refers to an earlier declaration.
const fn valid_parent(scope: usize, parent: Option<usize>) -> bool {
    match parent {
        None => scope == 0,
        Some(parent) => parent < scope,
    }
}

fn check_components(source: PetriExpression<'_>) -> Result<(), PetriExpressionError> {
    for (component, part) in source.components.iter().enumerate() {
        if source.components[..component]
            .iter()
            .any(|prior| prior.name == part.name)
        {
            return Err(PetriExpressionError::ComponentName(component));
        }
        if part.scope >= source.scopes.len() {
            return Err(PetriExpressionError::Scope(part.scope));
        }
        if part.ports.len() != part.net.initial.len() {
            return Err(PetriExpressionError::PortWidth(component));
        }
        if part.actions.len() != part.net.transitions.len() {
            return Err(PetriExpressionError::ActionWidth(component));
        }
        for (action, name) in part.actions.iter().enumerate() {
            if part.actions[..action].contains(name) {
                return Err(PetriExpressionError::ActionName(component, action));
            }
        }
        for (local, port) in part.ports.iter().enumerate() {
            let (scope, link) = resolve_link(source.scopes, part.scope, port.link)
                .ok_or(PetriExpressionError::MissingLink(component, local))?;
            if source.scopes[scope].links[link].sort != port.sort {
                return Err(PetriExpressionError::Sort(component, local));
            }
            for prior in &part.ports[..local] {
                if resolve_link(source.scopes, part.scope, prior.link) == Some((scope, link)) {
                    return Err(PetriExpressionError::AliasedPorts(component, local));
                }
            }
        }
    }
    Ok(())
}

fn check_events(source: PetriExpression<'_>) -> Result<(), PetriExpressionError> {
    for (event, entry) in source.events.iter().enumerate() {
        if source.events[..event]
            .iter()
            .any(|prior| prior.name == entry.name)
        {
            return Err(PetriExpressionError::EventName(event));
        }
        if entry.actions.is_empty() {
            return Err(PetriExpressionError::EmptyEvent(event));
        }
        for (selection, reference) in entry.actions.iter().enumerate() {
            let component = component_index(source.components, reference.component)
                .ok_or(PetriExpressionError::MissingComponent(event, selection))?;
            if action_index(source.components[component].actions, reference.action).is_none() {
                return Err(PetriExpressionError::MissingAction(event, selection));
            }
            if entry.actions[..selection]
                .iter()
                .any(|prior| prior.component == reference.component)
            {
                return Err(PetriExpressionError::RepeatedComponent(event, selection));
            }
        }
    }
    Ok(())
}

// The validated parent order makes this search terminate without a visited set.
fn resolve_link(scopes: &[PetriScope<'_>], mut scope: usize, name: &str) -> Option<(usize, usize)> {
    loop {
        let entry = scopes.get(scope)?;
        if let Some(link) = entry.links.iter().position(|link| link.name == name) {
            return Some((scope, link));
        }
        scope = entry.parent?;
    }
}

// Sizes were checked before lookup: this sum is bounded by the global place count.
fn global_place(scopes: &[PetriScope<'_>], scope: usize, link: usize) -> usize {
    let mut result = link;
    for entry in &scopes[..scope] {
        result += entry.links.len();
    }
    result
}

fn component_index(components: &[PetriNamedComponent<'_>], name: &str) -> Option<usize> {
    components
        .iter()
        .position(|component| component.name == name)
}

fn action_index(actions: &[&str], name: &str) -> Option<usize> {
    actions.iter().position(|action| *action == name)
}
