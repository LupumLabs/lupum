//! Checked shared schemas and selected-path captured prefixes.
//!
//! Admission owns all raw tables. A run borrows that exact admitted source and
//! owns reusable initialized scratch; only its committed prefix is observable.

#![cfg_attr(minerva_verify, feature(register_tool))]
#![cfg_attr(minerva_verify, register_tool(charon))]

#[path = "shared_seed.rs"]
pub mod shared_seed;
pub use shared_seed::{BitsData, Ordinal, Packet, Seed, Tri};
#[path = "occurrence_shared_seed_adapter.rs"]
pub mod seed_adapter;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decl {
    OrdinalRoot,
    BitsAt { ordinal_level: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    OrdinalZero,
    OrdinalLast,
    OrdinalField {
        level: usize,
    },
    BitsFill {
        ordinal_level: usize,
        bit: bool,
    },
    BitsPattern {
        ordinal_level: usize,
        head: bool,
        rest: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Empty,
    Emit { release: usize, slot: usize },
    Choice { left: usize, right: usize },
    Gate { release: usize, child: usize },
    Captured { entries: Vec<usize> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capture {
    pub release: usize,
    pub child: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Level {
    pub declaration: Decl,
    pub emissions: Vec<Term>,
    pub nodes: Vec<Node>,
    pub captures: Vec<Capture>,
    pub base: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Menu {
    Original,
    HeadAssoc,
    SwapCapturedPair,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanKind {
    Done,
    Call { menu: Menu, routes: Vec<usize> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub level: usize,
    pub kind: PlanKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteTag {
    Left,
    Right,
    Gate,
    Capture(usize),
    Emit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteKey {
    pub plan: usize,
    pub word: Vec<SiteTag>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteCase {
    pub key: SiteKey,
    pub next: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RouteKind {
    Closed(usize),
    Select {
        prior_call: usize,
        cases: Vec<SiteCase>,
        otherwise: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Route {
    pub owner_call: usize,
    pub kind: RouteKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    pub scope: usize,
    pub seed: Seed,
    pub levels: Vec<Level>,
    pub plans: Vec<Plan>,
    pub routes: Vec<Route>,
    pub root_plan: usize,
}

#[derive(Debug)]
pub struct CheckedSource {
    source: Source,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    Site(SiteTag),
    Stop,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Address {
    pub scope: usize,
    pub cut: usize,
    pub tags: Vec<Tag>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    Source,
    ReassociatedHead,
}

fn is_reassociated(layout: Layout) -> bool {
    match layout {
        Layout::Source => false,
        Layout::ReassociatedHead => true,
    }
}

fn is_stop(tag: Tag) -> bool {
    match tag {
        Tag::Stop => true,
        Tag::Site(_) => false,
    }
}

fn is_ordinal(declaration: Decl) -> bool {
    match declaration {
        Decl::OrdinalRoot => true,
        Decl::BitsAt { .. } => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Closure {
    pub plan: usize,
    pub capture_end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub incoming: Closure,
    pub site_start: usize,
    pub site_end: usize,
    pub emit_slot: usize,
    pub packet: Packet,
    pub next: Closure,
    pub accumulated_release: usize,
}

#[derive(Debug)]
pub struct FrameSlot {
    value: Option<Frame>,
}

#[derive(Debug)]
pub struct TagSlot {
    value: Option<SiteTag>,
}

#[derive(Debug)]
pub struct Scratch {
    frames: Vec<FrameSlot>,
    tags: Vec<TagSlot>,
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedError"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Scope,
    Path,
    Capacity,
    Overflow,
    Resource,
    Restriction,
    Invariant,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Work {
    pub spent: usize,
    pub metadata: usize,
    pub table_reads: usize,
    pub nodes: usize,
    pub input_tags: usize,
    pub tag_writes: usize,
    pub route_cases: usize,
    pub key_tags: usize,
    pub field_reads: usize,
    pub packet_ops: usize,
    pub frame_writes: usize,
}

#[derive(Debug)]
pub struct Run<'s> {
    source: &'s CheckedSource,
    requested_cut: usize,
    scratch: Scratch,
    used_frames: usize,
    used_tags: usize,
    work: Work,
    remaining: usize,
}

#[derive(Debug)]
pub struct Refusal {
    pub error: Error,
    scratch: Scratch,
    pub committed_frames: usize,
    pub committed_tags: usize,
    pub work: Work,
    pub remaining: usize,
}

#[derive(Debug)]
pub struct CutView<'r, 's> {
    run: &'r Run<'s>,
    requested_cut: usize,
    layout: Layout,
}

pub fn empty_work() -> Work {
    Work {
        spent: 0,
        metadata: 0,
        table_reads: 0,
        nodes: 0,
        input_tags: 0,
        tag_writes: 0,
        route_cases: 0,
        key_tags: 0,
        field_reads: 0,
        packet_ops: 0,
        frame_writes: 0,
    }
}

/// Initialization is separate from querying and charges one initialized slot.
/// Vec allocation is native work, not a claim about allocator complexity.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn initialize_scratch(
    frame_capacity: usize,
    tag_capacity: usize,
    remaining: usize,
) -> Result<(Scratch, usize), Error> {
    let needed = match frame_capacity.checked_add(tag_capacity) {
        Some(needed) => needed,
        None => return Err(Error::Overflow),
    };
    if remaining < needed {
        return Err(Error::Resource);
    }
    let mut frames = Vec::new();
    let mut tags = Vec::new();
    let mut i = 0;
    while i < frame_capacity {
        frames.push(FrameSlot { value: None });
        i += 1;
    }
    i = 0;
    while i < tag_capacity {
        tags.push(TagSlot { value: None });
        i += 1;
    }
    Ok((Scratch { frames, tags }, remaining - needed))
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn recover(run: Run<'_>) -> Scratch {
    run.scratch
}

fn store_frame(scratch: &mut Scratch, index: usize, frame: Frame) -> Result<(), Error> {
    match scratch.frames.get_mut(index) {
        Some(slot) => {
            slot.value = Some(frame);
            Ok(())
        }
        None => Err(Error::Capacity),
    }
}

fn store_tag(scratch: &mut Scratch, index: usize, tag: SiteTag) -> Result<(), Error> {
    match scratch.tags.get_mut(index) {
        Some(slot) => {
            slot.value = Some(tag);
            Ok(())
        }
        None => Err(Error::Capacity),
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn prefix_seed(view: &CutView<'_, '_>) -> Seed {
    view.run.source.source.seed
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Charge {
    Metadata,
    Table,
    Node,
    Input,
    TagWrite,
    RouteCase,
    KeyTag,
    Field,
    Packet,
    Frame,
}

struct Meter {
    work: Work,
    remaining: usize,
}

fn tick(meter: &mut Meter, charge: Charge) -> Result<(), Error> {
    if meter.remaining == 0 {
        return Err(Error::Resource);
    }
    meter.remaining -= 1;
    meter.work.spent += 1;
    match charge {
        Charge::Metadata => meter.work.metadata += 1,
        Charge::Table => meter.work.table_reads += 1,
        Charge::Node => meter.work.nodes += 1,
        Charge::Input => meter.work.input_tags += 1,
        Charge::TagWrite => meter.work.tag_writes += 1,
        Charge::RouteCase => meter.work.route_cases += 1,
        Charge::KeyTag => meter.work.key_tags += 1,
        Charge::Field => meter.work.field_reads += 1,
        Charge::Packet => meter.work.packet_ops += 1,
        Charge::Frame => meter.work.frame_writes += 1,
    }
    Ok(())
}

pub fn site_tag_equal(left: SiteTag, right: SiteTag) -> bool {
    match (left, right) {
        (SiteTag::Left, SiteTag::Left)
        | (SiteTag::Right, SiteTag::Right)
        | (SiteTag::Gate, SiteTag::Gate)
        | (SiteTag::Emit, SiteTag::Emit) => true,
        (SiteTag::Capture(left), SiteTag::Capture(right)) => left == right,
        _ => false,
    }
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedPathInput"))]
#[derive(Clone, Copy)]
enum Input<'a> {
    Word(&'a Vec<SiteTag>),
    Address(&'a Vec<Tag>),
}

fn read_input(input: Input<'_>, index: usize, meter: &mut Meter) -> Result<SiteTag, Error> {
    tick(meter, Charge::Input)?;
    match input {
        Input::Word(word) => match word.get(index) {
            Some(tag) => Ok(*tag),
            None => Err(Error::Path),
        },
        Input::Address(tags) => match tags.get(index) {
            Some(Tag::Site(tag)) => Ok(*tag),
            _ => Err(Error::Path),
        },
    }
}

fn successor(value: usize) -> Result<usize, Error> {
    match value.checked_add(1) {
        Some(next) => Ok(next),
        None => Err(Error::Overflow),
    }
}

fn max_release(left: usize, right: usize) -> usize {
    if left < right { right } else { left }
}

fn assoc_parts(level: &Level, meter: &mut Meter) -> Result<(usize, usize, usize), Error> {
    tick(meter, Charge::Table)?;
    let (inner, c) = match level.nodes.get(level.base) {
        Some(Node::Choice { left, right }) => (*left, *right),
        _ => return Err(Error::Path),
    };
    tick(meter, Charge::Table)?;
    match level.nodes.get(inner) {
        Some(Node::Choice { left, right }) => Ok((*left, *right, c)),
        _ => Err(Error::Path),
    }
}

struct Parsed {
    end: usize,
    slot: usize,
    release: usize,
}

#[derive(Clone, Copy)]
struct WalkCursor {
    node: usize,
    cursor: usize,
    release: usize,
}

enum Walked {
    Continue(WalkCursor),
    Done(Parsed),
}

/// Traverses one scheduled site. It never unfolds a sibling or descendant bank.
fn walk_site(
    level: &Level,
    menu: Menu,
    input: Input<'_>,
    start: usize,
    meter: &mut Meter,
) -> Result<Parsed, Error> {
    let mut cursor = start_site(level, menu, input, start, meter)?;
    loop {
        match walk_step(level, input, cursor, meter)? {
            Walked::Continue(next) => cursor = next,
            Walked::Done(parsed) => return Ok(parsed),
        }
    }
}

fn start_site(
    level: &Level,
    menu: Menu,
    input: Input<'_>,
    start: usize,
    meter: &mut Meter,
) -> Result<WalkCursor, Error> {
    match menu {
        Menu::Original => Ok(WalkCursor {
            node: level.base,
            cursor: start,
            release: 0,
        }),
        Menu::HeadAssoc => {
            let (a, b, c) = assoc_parts(level, meter)?;
            tick(meter, Charge::Node)?;
            match read_input(input, start, meter)? {
                SiteTag::Left => Ok(WalkCursor {
                    node: a,
                    cursor: successor(start)?,
                    release: 0,
                }),
                SiteTag::Right => {
                    let cursor = successor(start)?;
                    tick(meter, Charge::Node)?;
                    let node = match read_input(input, cursor, meter)? {
                        SiteTag::Left => b,
                        SiteTag::Right => c,
                        _ => return Err(Error::Path),
                    };
                    Ok(WalkCursor {
                        node,
                        cursor: successor(cursor)?,
                        release: 0,
                    })
                }
                _ => Err(Error::Path),
            }
        }
        Menu::SwapCapturedPair => {
            tick(meter, Charge::Node)?;
            let entries = match level.nodes.get(level.base) {
                Some(Node::Captured { entries }) if entries.len() == 2 => entries,
                _ => return Err(Error::Path),
            };
            let position = match read_input(input, start, meter)? {
                SiteTag::Capture(0) => 1,
                SiteTag::Capture(1) => 0,
                _ => return Err(Error::Path),
            };
            tick(meter, Charge::Table)?;
            let capture_id = match entries.get(position) {
                Some(id) => *id,
                None => return Err(Error::Invariant),
            };
            tick(meter, Charge::Table)?;
            let capture = match level.captures.get(capture_id) {
                Some(capture) => capture,
                None => return Err(Error::Path),
            };
            Ok(WalkCursor {
                node: capture.child,
                cursor: successor(start)?,
                release: capture.release,
            })
        }
    }
}

fn walk_step(
    level: &Level,
    input: Input<'_>,
    cursor: WalkCursor,
    meter: &mut Meter,
) -> Result<Walked, Error> {
    tick(meter, Charge::Node)?;
    let current = match level.nodes.get(cursor.node) {
        Some(current) => current,
        None => return Err(Error::Path),
    };
    match current {
        Node::Empty => Err(Error::Path),
        Node::Emit {
            release: emitted,
            slot,
        } => {
            if !site_tag_equal(read_input(input, cursor.cursor, meter)?, SiteTag::Emit) {
                return Err(Error::Path);
            }
            Ok(Walked::Done(Parsed {
                end: successor(cursor.cursor)?,
                slot: *slot,
                release: max_release(cursor.release, *emitted),
            }))
        }
        Node::Choice { left, right } => {
            let node = match read_input(input, cursor.cursor, meter)? {
                SiteTag::Left => *left,
                SiteTag::Right => *right,
                _ => return Err(Error::Path),
            };
            Ok(Walked::Continue(WalkCursor {
                node,
                cursor: successor(cursor.cursor)?,
                release: cursor.release,
            }))
        }
        Node::Gate {
            release: gated,
            child,
        } => {
            if !site_tag_equal(read_input(input, cursor.cursor, meter)?, SiteTag::Gate) {
                return Err(Error::Path);
            }
            Ok(Walked::Continue(WalkCursor {
                node: *child,
                cursor: successor(cursor.cursor)?,
                release: max_release(cursor.release, *gated),
            }))
        }
        Node::Captured { entries } => {
            let position = match read_input(input, cursor.cursor, meter)? {
                SiteTag::Capture(position) => position,
                _ => return Err(Error::Path),
            };
            tick(meter, Charge::Table)?;
            let capture_id = match entries.get(position) {
                Some(id) => *id,
                None => return Err(Error::Path),
            };
            tick(meter, Charge::Table)?;
            let capture = match level.captures.get(capture_id) {
                Some(capture) => capture,
                None => return Err(Error::Path),
            };
            Ok(Walked::Continue(WalkCursor {
                node: capture.child,
                cursor: successor(cursor.cursor)?,
                release: max_release(cursor.release, capture.release),
            }))
        }
    }
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedAdmitError"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    Seed,
    Declaration { level: usize },
    Term { level: usize, slot: usize },
    Node { level: usize, node: usize },
    Capture { level: usize, capture: usize },
    Plan { plan: usize },
    Route { route: usize },
    CaseKey { route: usize, case: usize },
    DuplicateKey { route: usize, case: usize },
    Root,
    Resource,
}

#[derive(Debug)]
pub struct Admission {
    pub checked: CheckedSource,
    pub work: Work,
    pub remaining: usize,
}

#[derive(Debug)]
pub struct AdmissionRefusal {
    pub error: AdmissionError,
    pub source: Source,
    pub work: Work,
    pub remaining: usize,
}

fn admission_tick(meter: &mut Meter) -> Result<(), AdmissionError> {
    match tick(meter, Charge::Metadata) {
        Ok(()) => Ok(()),
        Err(_) => Err(AdmissionError::Resource),
    }
}

fn ordinal_field(source: &Source, call: usize, field: usize) -> bool {
    if field > call {
        return false;
    }
    if field == 0 {
        return true;
    }
    match source.levels.get(field - 1) {
        Some(level) => is_ordinal(level.declaration),
        None => false,
    }
}

fn term_valid(source: &Source, call: usize, declaration: Decl, term: Term) -> bool {
    match (declaration, term) {
        (Decl::OrdinalRoot, Term::OrdinalZero | Term::OrdinalLast) => true,
        (Decl::OrdinalRoot, Term::OrdinalField { level }) => ordinal_field(source, call, level),
        (
            Decl::BitsAt {
                ordinal_level: expected,
            },
            Term::BitsFill { ordinal_level, .. } | Term::BitsPattern { ordinal_level, .. },
        ) => expected == ordinal_level,
        _ => false,
    }
}

fn target_at(source: &Source, target: usize, level: usize) -> bool {
    match source.plans.get(target) {
        Some(plan) => plan.level == level,
        None => false,
    }
}

fn key_equal(left: &SiteKey, right: &SiteKey, meter: &mut Meter) -> Result<bool, AdmissionError> {
    if left.plan != right.plan || left.word.len() != right.word.len() {
        return Ok(false);
    }
    let mut i = 0;
    loop {
        if i >= left.word.len() {
            return Ok(true);
        }
        match tick(meter, Charge::KeyTag) {
            Ok(()) => (),
            Err(_) => return Err(AdmissionError::Resource),
        }
        if !site_tag_equal(left.word[i], right.word[i]) {
            return Ok(false);
        }
        i += 1;
    }
}

fn validate_node(
    level: &Level,
    call: usize,
    node: usize,
    meter: &mut Meter,
) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    match &level.nodes[node] {
        Node::Empty => Ok(()),
        Node::Emit { slot, .. } => {
            if *slot < level.emissions.len() {
                Ok(())
            } else {
                Err(AdmissionError::Node { level: call, node })
            }
        }
        Node::Choice { left, right } => {
            let left = *left;
            let right = *right;
            if left >= node {
                return Err(AdmissionError::Node { level: call, node });
            }
            if right >= node {
                return Err(AdmissionError::Node { level: call, node });
            }
            Ok(())
        }
        Node::Gate { child, .. } => {
            if *child < node {
                Ok(())
            } else {
                Err(AdmissionError::Node { level: call, node })
            }
        }
        Node::Captured { entries } => validate_entries(level, call, node, entries, meter),
    }
}

fn validate_entries(
    level: &Level,
    call: usize,
    node: usize,
    entries: &Vec<usize>,
    meter: &mut Meter,
) -> Result<(), AdmissionError> {
    let mut k = 0;
    loop {
        if k >= entries.len() {
            return Ok(());
        }
        admission_tick(meter)?;
        let capture = match level.captures.get(entries[k]) {
            Some(capture) => capture,
            None => return Err(AdmissionError::Node { level: call, node }),
        };
        if capture.child >= node {
            return Err(AdmissionError::Node { level: call, node });
        }
        k += 1;
    }
}

fn validate_level(source: &Source, i: usize, meter: &mut Meter) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    let level = &source.levels[i];
    if let Decl::BitsAt { ordinal_level } = level.declaration {
        if !ordinal_field(source, i, ordinal_level) {
            return Err(AdmissionError::Declaration { level: i });
        }
    }
    validate_emissions(source, i, meter)?;
    validate_captures(level, i, meter)?;
    if level.base >= level.nodes.len() {
        return Err(AdmissionError::Node {
            level: i,
            node: level.base,
        });
    }
    let mut j = 0;
    loop {
        if j >= level.nodes.len() {
            return Ok(());
        }
        validate_node(level, i, j, meter)?;
        j += 1;
    }
}

fn validate_emissions(source: &Source, i: usize, meter: &mut Meter) -> Result<(), AdmissionError> {
    let level = &source.levels[i];
    let mut j = 0;
    loop {
        if j >= level.emissions.len() {
            return Ok(());
        }
        admission_tick(meter)?;
        if !term_valid(source, i, level.declaration, level.emissions[j]) {
            return Err(AdmissionError::Term { level: i, slot: j });
        }
        j += 1;
    }
}

fn validate_captures(level: &Level, i: usize, meter: &mut Meter) -> Result<(), AdmissionError> {
    let mut j = 0;
    loop {
        if j >= level.captures.len() {
            return Ok(());
        }
        admission_tick(meter)?;
        if level.captures[j].child >= level.nodes.len() {
            return Err(AdmissionError::Capture {
                level: i,
                capture: j,
            });
        }
        j += 1;
    }
}

fn validate_plan(source: &Source, i: usize, meter: &mut Meter) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    let plan = &source.plans[i];
    match &plan.kind {
        PlanKind::Done => {
            if plan.level != source.levels.len() {
                return Err(AdmissionError::Plan { plan: i });
            }
        }
        PlanKind::Call { menu, routes } => {
            let level = match source.levels.get(plan.level) {
                Some(level) => level,
                None => return Err(AdmissionError::Plan { plan: i }),
            };
            if routes.len() != level.emissions.len() {
                return Err(AdmissionError::Plan { plan: i });
            }
            match menu {
                Menu::Original => (),
                Menu::HeadAssoc => match assoc_parts(level, meter) {
                    Ok(_) => (),
                    Err(Error::Resource) => return Err(AdmissionError::Resource),
                    Err(_) => return Err(AdmissionError::Plan { plan: i }),
                },
                Menu::SwapCapturedPair => match level.nodes.get(level.base) {
                    Some(Node::Captured { entries }) if entries.len() == 2 => (),
                    _ => return Err(AdmissionError::Plan { plan: i }),
                },
            }
            validate_plan_routes(source, i, routes, meter)?;
        }
    }
    Ok(())
}

fn validate_plan_routes(
    source: &Source,
    plan: usize,
    routes: &Vec<usize>,
    meter: &mut Meter,
) -> Result<(), AdmissionError> {
    let mut j = 0;
    loop {
        if j >= routes.len() {
            return Ok(());
        }
        admission_tick(meter)?;
        match source.routes.get(routes[j]) {
            Some(route) if route.owner_call == source.plans[plan].level => (),
            _ => return Err(AdmissionError::Plan { plan }),
        }
        j += 1;
    }
}

fn validate_case(
    source: &Source,
    route_id: usize,
    prior_call: usize,
    cases: &Vec<SiteCase>,
    j: usize,
    meter: &mut Meter,
) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    let case = &cases[j];
    if !target_at(source, case.next, source.routes[route_id].owner_call + 1) {
        return Err(AdmissionError::CaseKey {
            route: route_id,
            case: j,
        });
    }
    let plan = match source.plans.get(case.key.plan) {
        Some(plan) if plan.level == prior_call => plan,
        _ => {
            return Err(AdmissionError::CaseKey {
                route: route_id,
                case: j,
            });
        }
    };
    let menu = match &plan.kind {
        PlanKind::Call { menu, .. } => *menu,
        _ => {
            return Err(AdmissionError::CaseKey {
                route: route_id,
                case: j,
            });
        }
    };
    let level = match source.levels.get(plan.level) {
        Some(level) => level,
        None => {
            return Err(AdmissionError::CaseKey {
                route: route_id,
                case: j,
            });
        }
    };
    match walk_site(level, menu, Input::Word(&case.key.word), 0, meter) {
        Ok(parsed) if parsed.end == case.key.word.len() => (),
        Err(Error::Resource) => return Err(AdmissionError::Resource),
        _ => {
            return Err(AdmissionError::CaseKey {
                route: route_id,
                case: j,
            });
        }
    }
    let mut k = 0;
    loop {
        if k >= j {
            return Ok(());
        }
        admission_tick(meter)?;
        if key_equal(&case.key, &cases[k].key, meter)? {
            return Err(AdmissionError::DuplicateKey {
                route: route_id,
                case: j,
            });
        }
        k += 1;
    }
}

fn validate_route(source: &Source, i: usize, meter: &mut Meter) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    let route = &source.routes[i];
    if route.owner_call >= source.levels.len() {
        return Err(AdmissionError::Route { route: i });
    }
    let next_level = route.owner_call + 1;
    match &route.kind {
        RouteKind::Closed(target) => {
            if !target_at(source, *target, next_level) {
                return Err(AdmissionError::Route { route: i });
            }
        }
        RouteKind::Select {
            prior_call,
            cases,
            otherwise,
        } => {
            if *prior_call > route.owner_call || !target_at(source, *otherwise, next_level) {
                return Err(AdmissionError::Route { route: i });
            }
            validate_cases(source, i, *prior_call, cases, meter)?;
        }
    }
    Ok(())
}

fn validate_cases(
    source: &Source,
    route: usize,
    prior_call: usize,
    cases: &Vec<SiteCase>,
    meter: &mut Meter,
) -> Result<(), AdmissionError> {
    let mut j = 0;
    loop {
        if j >= cases.len() {
            return Ok(());
        }
        validate_case(source, route, prior_call, cases, j, meter)?;
        j += 1;
    }
}

/// Checks every stored record, including unused plans, captures, and emissions.
/// The loops inspect stored cells and finite case words; no DAG is expanded.
fn validate(source: &Source, meter: &mut Meter) -> Result<(), AdmissionError> {
    admission_tick(meter)?;
    if !shared_seed::seed_valid(source.seed) {
        return Err(AdmissionError::Seed);
    }
    validate_levels(source, meter)?;
    validate_plans(source, meter)?;
    validate_routes(source, meter)?;
    let root = match source.plans.get(source.root_plan) {
        Some(root) if root.level == 0 => root,
        _ => return Err(AdmissionError::Root),
    };
    if source.levels.len() == 0 {
        return Ok(());
    }
    match &root.kind {
        PlanKind::Call {
            menu: Menu::Original,
            ..
        } => match assoc_parts(&source.levels[0], meter) {
            Ok(_) => Ok(()),
            Err(Error::Resource) => Err(AdmissionError::Resource),
            Err(_) => Err(AdmissionError::Root),
        },
        _ => Err(AdmissionError::Root),
    }
}

fn validate_levels(source: &Source, meter: &mut Meter) -> Result<(), AdmissionError> {
    let mut i = 0;
    loop {
        if i >= source.levels.len() {
            return Ok(());
        }
        validate_level(source, i, meter)?;
        i += 1;
    }
}

fn validate_plans(source: &Source, meter: &mut Meter) -> Result<(), AdmissionError> {
    let mut i = 0;
    loop {
        if i >= source.plans.len() {
            return Ok(());
        }
        validate_plan(source, i, meter)?;
        i += 1;
    }
}

fn validate_routes(source: &Source, meter: &mut Meter) -> Result<(), AdmissionError> {
    let mut i = 0;
    loop {
        if i >= source.routes.len() {
            return Ok(());
        }
        validate_route(source, i, meter)?;
        i += 1;
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn admit(source: Source, remaining: usize) -> Result<Admission, AdmissionRefusal> {
    let mut meter = Meter {
        work: empty_work(),
        remaining,
    };
    match validate(&source, &mut meter) {
        Ok(()) => Ok(Admission {
            checked: CheckedSource { source },
            work: meter.work,
            remaining: meter.remaining,
        }),
        Err(error) => Err(AdmissionRefusal {
            error,
            source,
            work: meter.work,
            remaining: meter.remaining,
        }),
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn raw_source(source: &CheckedSource) -> &Source {
    &source.source
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn checked_seed(source: &CheckedSource) -> Seed {
    source.source.seed
}

fn write_tag(
    scratch: &mut Scratch,
    cursor: &mut usize,
    tag: SiteTag,
    meter: &mut Meter,
) -> Result<(), Error> {
    if *cursor >= scratch.tags.len() {
        return Err(Error::Capacity);
    }
    tick(meter, Charge::TagWrite)?;
    store_tag(scratch, *cursor, tag)?;
    *cursor = successor(*cursor)?;
    Ok(())
}

fn copy_word(
    input: Input<'_>,
    start: usize,
    end: usize,
    normalize_head: bool,
    scratch: &mut Scratch,
    mut cursor: usize,
    meter: &mut Meter,
) -> Result<usize, Error> {
    let mut i = start;
    if normalize_head {
        match read_input(input, i, meter)? {
            SiteTag::Left => {
                write_tag(scratch, &mut cursor, SiteTag::Left, meter)?;
                write_tag(scratch, &mut cursor, SiteTag::Left, meter)?;
                i = successor(i)?;
            }
            SiteTag::Right => {
                i = successor(i)?;
                match read_input(input, i, meter)? {
                    SiteTag::Left => {
                        write_tag(scratch, &mut cursor, SiteTag::Left, meter)?;
                        write_tag(scratch, &mut cursor, SiteTag::Right, meter)?;
                    }
                    SiteTag::Right => write_tag(scratch, &mut cursor, SiteTag::Right, meter)?,
                    _ => return Err(Error::Invariant),
                }
                i = successor(i)?;
            }
            _ => return Err(Error::Invariant),
        }
    }
    loop {
        if i >= end {
            return Ok(cursor);
        }
        let tag = read_input(input, i, meter)?;
        write_tag(scratch, &mut cursor, tag, meter)?;
        i += 1;
    }
}

fn frame_at(scratch: &Scratch, index: usize) -> Result<Frame, Error> {
    match scratch.frames.get(index) {
        Some(FrameSlot { value: Some(frame) }) => Ok(*frame),
        _ => Err(Error::Invariant),
    }
}

fn tag_at(scratch: &Scratch, index: usize) -> Result<SiteTag, Error> {
    match scratch.tags.get(index) {
        Some(TagSlot { value: Some(tag) }) => Ok(*tag),
        _ => Err(Error::Invariant),
    }
}

fn read_ordinal(
    source: &Source,
    scratch: &Scratch,
    completed: usize,
    field: usize,
    meter: &mut Meter,
) -> Result<Ordinal, Error> {
    tick(meter, Charge::Field)?;
    if field == 0 {
        return Ok(source.seed.ordinal);
    }
    if field > completed {
        return Err(Error::Invariant);
    }
    match frame_at(scratch, field - 1)?.packet {
        Packet::Ordinal(ordinal) => Ok(ordinal),
        _ => Err(Error::Invariant),
    }
}

fn evaluate(
    source: &Source,
    scratch: &Scratch,
    completed: usize,
    term: Term,
    meter: &mut Meter,
) -> Result<Packet, Error> {
    tick(meter, Charge::Packet)?;
    match term {
        Term::OrdinalZero => Ok(Packet::Ordinal(Ordinal {
            descriptor: source.seed.root,
            child: 0,
        })),
        Term::OrdinalLast => Ok(Packet::Ordinal(Ordinal {
            descriptor: source.seed.root,
            child: shared_seed::width(source.seed.root) - 1,
        })),
        Term::OrdinalField { level } => Ok(Packet::Ordinal(read_ordinal(
            source, scratch, completed, level, meter,
        )?)),
        Term::BitsFill { ordinal_level, bit } => {
            let ordinal = read_ordinal(source, scratch, completed, ordinal_level, meter)?;
            match shared_seed::bits(ordinal, bit, bit) {
                Some(packet) => Ok(packet),
                None => Err(Error::Invariant),
            }
        }
        Term::BitsPattern {
            ordinal_level,
            head,
            rest,
        } => {
            let ordinal = read_ordinal(source, scratch, completed, ordinal_level, meter)?;
            match shared_seed::bits(ordinal, head, rest) {
                Some(packet) => Ok(packet),
                None => Err(Error::Invariant),
            }
        }
    }
}

fn route_next(
    route: &Route,
    incoming: Closure,
    start: usize,
    end: usize,
    scratch: &Scratch,
    meter: &mut Meter,
) -> Result<usize, Error> {
    match &route.kind {
        RouteKind::Closed(next) => Ok(*next),
        RouteKind::Select {
            prior_call,
            cases,
            otherwise,
        } => {
            let (plan, first, last) = if *prior_call == route.owner_call {
                (incoming.plan, start, end)
            } else {
                tick(meter, Charge::Table)?;
                let frame = frame_at(scratch, *prior_call)?;
                (frame.incoming.plan, frame.site_start, frame.site_end)
            };
            select_case(cases, *otherwise, plan, first, last, scratch, meter)
        }
    }
}

fn select_case(
    cases: &Vec<SiteCase>,
    otherwise: usize,
    plan: usize,
    first: usize,
    last: usize,
    scratch: &Scratch,
    meter: &mut Meter,
) -> Result<usize, Error> {
    let mut i = 0;
    loop {
        if i >= cases.len() {
            return Ok(otherwise);
        }
        tick(meter, Charge::RouteCase)?;
        let case = &cases[i];
        if case.key.plan == plan
            && case.key.word.len() == last - first
            && case_word_equal(&case.key.word, scratch, first, meter)?
        {
            return Ok(case.next);
        }
        i += 1;
    }
}

fn case_word_equal(
    word: &Vec<SiteTag>,
    scratch: &Scratch,
    first: usize,
    meter: &mut Meter,
) -> Result<bool, Error> {
    let mut j = 0;
    loop {
        if j >= word.len() {
            return Ok(true);
        }
        tick(meter, Charge::KeyTag)?;
        if !site_tag_equal(word[j], tag_at(scratch, first + j)?) {
            return Ok(false);
        }
        j += 1;
    }
}

/// No allocation or scratch-wide reset occurs here. Pending writes after the
/// returned committed lengths are unspecified, including on normal refusal.
fn select_inner(
    source: &CheckedSource,
    layout: Layout,
    address: &Address,
    scratch: &mut Scratch,
    used_frames: &mut usize,
    used_tags: &mut usize,
    meter: &mut Meter,
) -> Result<(), Error> {
    let raw = &source.source;
    if address.scope != raw.scope {
        return Err(Error::Scope);
    }
    if address.tags.len().checked_add(1).is_none() {
        return Err(Error::Overflow);
    }
    let cursor = select_steps(
        source,
        layout,
        address,
        scratch,
        used_frames,
        used_tags,
        meter,
    )?;
    tick(meter, Charge::Input)?;
    if cursor >= address.tags.len() || !is_stop(address.tags[cursor]) {
        return Err(Error::Path);
    }
    if successor(cursor)? != address.tags.len() {
        return Err(Error::Path);
    }
    Ok(())
}

fn select_steps(
    source: &CheckedSource,
    layout: Layout,
    address: &Address,
    scratch: &mut Scratch,
    used_frames: &mut usize,
    used_tags: &mut usize,
    meter: &mut Meter,
) -> Result<usize, Error> {
    let raw = &source.source;
    let count = if address.cut < raw.levels.len() {
        address.cut
    } else {
        raw.levels.len()
    };
    let mut cursor = Cursor {
        incoming: Closure {
            plan: raw.root_plan,
            capture_end: 0,
        },
        input_cursor: 0,
        release: 0,
    };
    loop {
        if *used_frames >= count {
            return Ok(cursor.input_cursor);
        }
        cursor = select_step(
            raw,
            layout,
            address,
            scratch,
            used_frames,
            used_tags,
            cursor,
            meter,
        )?;
    }
}

#[derive(Clone, Copy)]
struct Cursor {
    incoming: Closure,
    input_cursor: usize,
    release: usize,
}

fn normalize_at(completed: usize, layout: Layout) -> bool {
    completed == 0 && is_reassociated(layout)
}

fn selected_menu(normalize: bool, actual: Menu) -> Menu {
    if normalize { Menu::HeadAssoc } else { actual }
}

fn select_step(
    raw: &Source,
    layout: Layout,
    address: &Address,
    scratch: &mut Scratch,
    used_frames: &mut usize,
    used_tags: &mut usize,
    cursor: Cursor,
    meter: &mut Meter,
) -> Result<Cursor, Error> {
    let completed = *used_frames;
    let start = *used_tags;
    let normalize = normalize_at(completed, layout);
    if completed >= scratch.frames.len() {
        return Err(Error::Capacity);
    }
    tick(meter, Charge::Table)?;
    let plan = match raw.plans.get(cursor.incoming.plan) {
        Some(plan) => plan,
        None => return Err(Error::Invariant),
    };
    let (actual_menu, routes) = match &plan.kind {
        PlanKind::Call { menu, routes } => (*menu, routes),
        _ => return Err(Error::Invariant),
    };
    tick(meter, Charge::Table)?;
    let level = match raw.levels.get(plan.level) {
        Some(level) => level,
        None => return Err(Error::Invariant),
    };
    let menu = selected_menu(normalize, actual_menu);
    let parsed = walk_site(
        level,
        menu,
        Input::Address(&address.tags),
        cursor.input_cursor,
        meter,
    )?;
    let end = copy_word(
        Input::Address(&address.tags),
        cursor.input_cursor,
        parsed.end,
        normalize,
        scratch,
        start,
        meter,
    )?;
    tick(meter, Charge::Table)?;
    let term = match level.emissions.get(parsed.slot) {
        Some(term) => *term,
        None => return Err(Error::Invariant),
    };
    let packet = evaluate(raw, scratch, completed, term, meter)?;
    tick(meter, Charge::Table)?;
    let route_id = match routes.get(parsed.slot) {
        Some(route_id) => *route_id,
        None => return Err(Error::Invariant),
    };
    tick(meter, Charge::Table)?;
    let route = match raw.routes.get(route_id) {
        Some(route) => route,
        None => return Err(Error::Invariant),
    };
    let next_plan = route_next(route, cursor.incoming, start, end, scratch, meter)?;
    let boundary = successor(completed)?;
    let next = Closure {
        plan: next_plan,
        capture_end: boundary,
    };
    let release = max_release(cursor.release, parsed.release);
    tick(meter, Charge::Frame)?;
    store_frame(
        scratch,
        completed,
        Frame {
            incoming: cursor.incoming,
            site_start: start,
            site_end: end,
            emit_slot: parsed.slot,
            packet,
            next,
            accumulated_release: release,
        },
    )?;
    *used_frames = boundary;
    *used_tags = end;
    Ok(Cursor {
        incoming: next,
        input_cursor: parsed.end,
        release,
    })
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn select<'s>(
    source: &'s CheckedSource,
    layout: Layout,
    address: &Address,
    mut scratch: Scratch,
    remaining: usize,
) -> Result<Run<'s>, Refusal> {
    let mut meter = Meter {
        work: empty_work(),
        remaining,
    };
    let mut used_frames = 0;
    let mut used_tags = 0;
    match select_inner(
        source,
        layout,
        address,
        &mut scratch,
        &mut used_frames,
        &mut used_tags,
        &mut meter,
    ) {
        Ok(()) => Ok(Run {
            source,
            requested_cut: address.cut,
            scratch,
            used_frames,
            used_tags,
            work: meter.work,
            remaining: meter.remaining,
        }),
        Err(error) => Err(Refusal {
            error,
            scratch,
            committed_frames: used_frames,
            committed_tags: used_tags,
            work: meter.work,
            remaining: meter.remaining,
        }),
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn recover_refusal(refusal: Refusal) -> Scratch {
    refusal.scratch
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn view<'r, 's>(run: &'r Run<'s>, layout: Layout) -> CutView<'r, 's> {
    CutView {
        run,
        requested_cut: run.requested_cut,
        layout,
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn restrict<'r, 's>(view: &CutView<'r, 's>, cut: usize) -> Result<CutView<'r, 's>, Error> {
    if cut > view.requested_cut {
        return Err(Error::Restriction);
    }
    Ok(CutView {
        run: view.run,
        requested_cut: cut,
        layout: view.layout,
    })
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn transport<'r, 's>(view: &CutView<'r, 's>) -> CutView<'r, 's> {
    let layout = match view.layout {
        Layout::Source => Layout::ReassociatedHead,
        Layout::ReassociatedHead => Layout::Source,
    };
    CutView {
        run: view.run,
        requested_cut: view.requested_cut,
        layout,
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn frame_count(view: &CutView<'_, '_>) -> usize {
    if view.requested_cut < view.run.used_frames {
        view.requested_cut
    } else {
        view.run.used_frames
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn frame<'r, 's>(view: &CutView<'r, 's>, index: usize) -> Option<&'r Frame> {
    if index >= frame_count(view) {
        return None;
    }
    match view.run.scratch.frames.get(index) {
        Some(slot) => match &slot.value {
            Some(frame) => Some(frame),
            None => None,
        },
        None => None,
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn retained_source<'r, 's>(view: &CutView<'r, 's>) -> &'s CheckedSource {
    view.run.source
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn release(view: &CutView<'_, '_>) -> usize {
    let count = frame_count(view);
    if count == 0 {
        return 0;
    }
    match frame(view, count - 1) {
        Some(frame) => frame.accumulated_release,
        None => 0,
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn available(view: &CutView<'_, '_>, endpoint: usize) -> bool {
    release(view) <= endpoint
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn run_work(run: &Run<'_>) -> (Work, usize) {
    (run.work, run.remaining)
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn run_sizes(run: &Run<'_>) -> (usize, usize) {
    (run.used_frames, run.used_tags)
}

#[derive(Debug)]
pub struct Encoding {
    pub address: Address,
    pub written: usize,
    pub remaining: usize,
}

#[derive(Debug)]
pub struct EncodingRefusal {
    pub error: Error,
    pub buffer: Vec<Tag>,
    pub written: usize,
    pub remaining: usize,
}

fn encode_push(
    buffer: &mut Vec<Tag>,
    used: &mut usize,
    remaining: &mut usize,
    tag: Tag,
) -> Result<(), Error> {
    if *used >= buffer.len() {
        return Err(Error::Capacity);
    }
    if *remaining == 0 {
        return Err(Error::Resource);
    }
    *remaining -= 1;
    buffer[*used] = tag;
    *used += 1;
    Ok(())
}

fn encoding_end(view: &CutView<'_, '_>) -> Result<usize, Error> {
    let count = frame_count(view);
    if count == 0 {
        Ok(0)
    } else {
        Ok(frame_at(&view.run.scratch, count - 1)?.site_end)
    }
}

fn encode_inner(
    scratch: &Scratch,
    end: usize,
    layout: Layout,
    buffer: &mut Vec<Tag>,
    used: &mut usize,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut i = 0;
    if end > 0 && is_reassociated(layout) {
        match tag_at(scratch, 0)? {
            SiteTag::Left => {
                match tag_at(scratch, 1)? {
                    SiteTag::Left => {
                        encode_push(buffer, used, remaining, Tag::Site(SiteTag::Left))?
                    }
                    SiteTag::Right => {
                        encode_push(buffer, used, remaining, Tag::Site(SiteTag::Right))?;
                        encode_push(buffer, used, remaining, Tag::Site(SiteTag::Left))?;
                    }
                    _ => return Err(Error::Invariant),
                }
                i = 2;
            }
            SiteTag::Right => {
                encode_push(buffer, used, remaining, Tag::Site(SiteTag::Right))?;
                encode_push(buffer, used, remaining, Tag::Site(SiteTag::Right))?;
                i = 1;
            }
            _ => return Err(Error::Invariant),
        }
    }
    loop {
        if i >= end {
            return encode_push(buffer, used, remaining, Tag::Stop);
        }
        encode_push(buffer, used, remaining, Tag::Site(tag_at(scratch, i)?))?;
        i += 1;
    }
}

/// The caller separately initializes the output slots. Each written tag costs
/// one unit; refusal returns the buffer and valid written prefix. No allocation.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn encode(
    view: &CutView<'_, '_>,
    mut buffer: Vec<Tag>,
    mut remaining: usize,
) -> Result<Encoding, EncodingRefusal> {
    let mut written = 0;
    let end = match encoding_end(view) {
        Ok(end) => end,
        Err(error) => {
            return Err(EncodingRefusal {
                error,
                buffer,
                written,
                remaining,
            });
        }
    };
    match encode_inner(
        &view.run.scratch,
        end,
        view.layout,
        &mut buffer,
        &mut written,
        &mut remaining,
    ) {
        Ok(()) => {
            // Always a shrink: finite Copy tags have no element drop effects.
            // resize has a pinned transparent model; truncate does not.
            buffer.resize(written, Tag::Stop);
            Ok(Encoding {
                address: Address {
                    scope: view.run.source.source.scope,
                    cut: view.requested_cut,
                    tags: buffer,
                },
                written,
                remaining,
            })
        }
        Err(error) => Err(EncodingRefusal {
            error,
            buffer,
            written,
            remaining,
        }),
    }
}

#[cfg(test)]
#[path = "occurrence_shared_tests.rs"]
mod tests;

#[path = "occurrence_shared_weights.rs"]
pub mod weights;
