//! slice 1a: exact validation of one supplied finite adapter.
//!
//! An [`Instance`] lists explicit finite tables: the canonical plant H, the
//! candidate plant C, the anchors, a deterministic transducer T with
//! `memories` states, and the search budget. [`validate`] checks the tables,
//! then compares, per anchor, the marked open languages of H and of the
//! product C x T. It never synthesizes T, and no verdict means "no finite
//! adapter exists"; that label belongs to a proof.
//!
//! The product state `(c, m)` has id `c * memories + m`. Letter and Silent
//! rows keep `m`; Observe, Choose, and Receipt rows move `m` through T's
//! tables. Words retain Letter rows only. H is read as its product with one
//! memory, so both sides share the step and closure code; validation keeps
//! adapter rows out of H.
//!
//! Extraction shape: free functions, index loops with one loop per function
//! and a stop flag, no return inside a loop, explicit matches, `push` only,
//! and `u64` state sets.

/// The widest product a side may carry: one `u64` bit per state.
pub const MAX_STATES: usize = 64;

/// The largest letter count: letter ids are `u16`.
pub const MAX_LETTERS: usize = 65536;

/// The endpoint letter of a terminal state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    Success,
    Deadlock,
    BlockedPending,
}

/// One transition of a plant state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A retained letter; several rows of one state may share it.
    Letter { letter: u16, target: u16 },
    /// A demonic internal residual, erased from words.
    Silent { target: u16 },
    /// Candidate only: an ordinary adapter observation.
    Observe { delivery: u16, target: u16 },
    /// Candidate only: T reads its memory, the predeadline `view`, and the
    /// private value, and the plant moves to `targets[encoding]`.
    Choose {
        view: u16,
        private: u16,
        targets: Vec<u16>,
    },
    /// Candidate only: a post-commit receipt.
    Receipt { receipt: u16, target: u16 },
}

/// A transition from `source`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub source: u16,
    pub kind: Kind,
}

/// A finite plant. `endpoint` and `rank` hold one entry per state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plant {
    pub states: usize,
    pub rows: Vec<Row>,
    /// The mark of each terminal state; `None` exactly at states with rows.
    pub endpoint: Vec<Option<Mark>>,
    /// Every non-Letter row strictly decreases the rank.
    pub rank: Vec<u32>,
}

/// One supported start: a state of each plant and T's initial view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Anchor {
    pub canonical: u16,
    pub candidate: u16,
    pub initial_view: u16,
}

/// T's choice: an encoding and the next memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pick {
    pub encoding: u16,
    pub next: u16,
}

/// A deterministic transducer over flat tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transducer {
    pub memories: usize,
    /// `[initial_view]`: anchors with one initial view share their memory.
    pub init: Vec<u16>,
    /// `[memory * deliveries + delivery]`.
    pub observe: Vec<u16>,
    /// `[(memory * views + view) * privates + private]`.
    pub choose: Vec<Pick>,
    /// `[memory * receipts + receipt]`.
    pub receipt: Vec<u16>,
}

/// Domain sizes. Letters below `inputs` are external inputs; the rest are
/// observed events.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Alphabet {
    pub letters: usize,
    pub inputs: usize,
    pub encodings: usize,
    pub privates: usize,
    pub views: usize,
    pub deliveries: usize,
    pub receipts: usize,
    pub initial_views: usize,
}

/// A complete validation instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    pub alphabet: Alphabet,
    pub canonical: Plant,
    pub candidate: Plant,
    pub anchors: Vec<Anchor>,
    pub adapter: Transducer,
    /// The most pairs that one anchor's search queues, the start pair included.
    pub budget: usize,
}

/// H or C x T.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Canonical,
    Candidate,
}

/// What separates the two sides after a common word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// `letter` extends the word on `present_on` only.
    Letter { letter: u16, present_on: Side },
    /// A terminal state marked `mark` ends the word on `present_on` only.
    Mark { mark: Mark, present_on: Side },
}

/// The rule a row breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowFault {
    Source,
    Target,
    Letter,
    Delivery,
    View,
    Private,
    Receipt,
    /// A Choose row without exactly one target per encoding.
    Width,
    /// An Observe, Choose, or Receipt row in the canonical plant.
    Adapter,
    /// A non-Letter row that does not decrease the rank.
    Rank,
    /// A Choose row whose state has another row.
    Shared,
    /// An input Letter row at a state with a non-Letter row.
    Cut,
}

/// The rule a state breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateFault {
    /// A state without rows and without a mark.
    Unmarked,
    /// A state with rows and a mark.
    Marked,
}

/// The out-of-range field of an anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnchorFault {
    Canonical,
    Candidate,
    View,
}

/// A transducer table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Init,
    Observe,
    Choose,
    Receipt,
}

/// The out-of-range field of a table entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntryFault {
    Memory,
    Encoding,
}

/// Why an instance cannot be decided. Rows, states, anchors, and entries are
/// table indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Defect {
    /// More letters than `u16` ids.
    Letters,
    /// More inputs than letters.
    Inputs,
    /// A transducer without memory.
    Memories,
    /// More than [`MAX_STATES`] states, or product states, on `side`.
    Envelope {
        side: Side,
    },
    /// No anchor.
    Anchors,
    Endpoints {
        side: Side,
    },
    Ranks {
        side: Side,
    },
    Row {
        side: Side,
        row: usize,
        fault: RowFault,
    },
    State {
        side: Side,
        state: usize,
        fault: StateFault,
    },
    Anchor {
        anchor: usize,
        fault: AnchorFault,
    },
    /// A table whose length is not the product of its domains.
    Length {
        table: Table,
    },
    Entry {
        table: Table,
        entry: usize,
        fault: EntryFault,
    },
    /// A search without any pair: `budget` is zero.
    Budget,
    /// After `word`, two quiescent states of `side` disagree on `input`:
    /// `enabled` accepts it and `refused` does not. Ids are product ids.
    Enabling {
        anchor: usize,
        side: Side,
        word: Vec<u16>,
        input: u16,
        enabled: u16,
        refused: u16,
    },
}

/// The decision for an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every anchor's marked open languages agree.
    Exact,
    /// The anchor's languages differ after `word`, a shortest witness.
    NonExact {
        anchor: usize,
        word: Vec<u16>,
        mismatch: Mismatch,
    },
    /// The tables, or the receptiveness premise, fail.
    Invalid(Defect),
    /// The inconclusive verdict that reports the limiting resource: the
    /// search at `anchor` holds `visited` pairs, the budget, and finds one
    /// more new pair. Nothing about exactness follows.
    Exhausted { anchor: usize, visited: usize },
}

/// Decides the instance: table defects first, then each anchor in order.
///
/// Per anchor, a breadth-first search visits pairs `(S_H, S_C)`, the silently
/// closed state sets both sides reach on one retained word. This is the subset
/// construction over two epsilon-NFAs: each word that both sides admit leads
/// to a visited pair, and the first failing pair yields a shortest witness.
/// The prefix languages agree iff every visited pair enables the same letters
/// (check 2); each endpoint language agrees iff every visited pair holds the
/// same terminal marks (check 3). Check 1 runs first: it tests the
/// receptiveness premise under which these equalities state exactness (
/// Theorem V). The table check `check_cuts` states the other premise: only a
/// quiescent state enables an input.
///
/// Each search visits at most `budget` pairs. A new pair beyond them stops the
/// search with [`Verdict::Exhausted`], which states nothing about exactness.
pub fn validate(instance: &Instance) -> Verdict {
    match check_tables(instance) {
        Err(defect) => Verdict::Invalid(defect),
        Ok(()) => explore_anchors(instance),
    }
}

fn check_tables(instance: &Instance) -> Result<(), Defect> {
    match check_alphabet(instance) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    match check_plant(&instance.alphabet, &instance.canonical, Side::Canonical) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    match check_plant(&instance.alphabet, &instance.candidate, Side::Candidate) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    match check_transducer(&instance.alphabet, &instance.adapter) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    match check_anchors(instance) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    if instance.budget == 0 {
        Err(Defect::Budget)
    } else {
        Ok(())
    }
}

/// Domain sizes and the envelope; the bit arithmetic below relies on
/// `1 <= memories <= 64`.
fn check_alphabet(instance: &Instance) -> Result<(), Defect> {
    let alphabet = &instance.alphabet;
    let memories = instance.adapter.memories;
    if alphabet.letters > MAX_LETTERS {
        return Err(Defect::Letters);
    }
    if alphabet.inputs > alphabet.letters {
        return Err(Defect::Inputs);
    }
    if memories == 0 {
        return Err(Defect::Memories);
    }
    if instance.canonical.states > MAX_STATES {
        return Err(Defect::Envelope {
            side: Side::Canonical,
        });
    }
    if memories > MAX_STATES || instance.candidate.states > MAX_STATES / memories {
        return Err(Defect::Envelope {
            side: Side::Candidate,
        });
    }
    if instance.anchors.len() == 0 {
        return Err(Defect::Anchors);
    }
    Ok(())
}

fn check_plant(alphabet: &Alphabet, plant: &Plant, side: Side) -> Result<(), Defect> {
    if plant.endpoint.len() != plant.states {
        return Err(Defect::Endpoints { side });
    }
    if plant.rank.len() != plant.states {
        return Err(Defect::Ranks { side });
    }
    match check_rows(alphabet, plant, side) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    let counts = row_counts(plant);
    match check_shared(plant, &counts, side) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    match check_cuts(plant, alphabet.inputs, side) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    check_marks(plant, &counts, side)
}

fn row_fault(side: Side, row: usize, fault: RowFault) -> Defect {
    Defect::Row { side, row, fault }
}

fn check_rows(alphabet: &Alphabet, plant: &Plant, side: Side) -> Result<(), Defect> {
    let mut found = None;
    let mut index = 0;
    let mut stop = false;
    while index < plant.rows.len() && !stop {
        match check_row(alphabet, plant, side, index) {
            Ok(()) => index += 1,
            Err(defect) => {
                found = Some(defect);
                stop = true;
            }
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

/// Ranges, the canonical restriction to Letter and Silent rows, and rank
/// decrease along every non-Letter row.
fn check_row(alphabet: &Alphabet, plant: &Plant, side: Side, index: usize) -> Result<(), Defect> {
    let row = &plant.rows[index];
    let source = row.source as usize;
    if source >= plant.states {
        return Err(row_fault(side, index, RowFault::Source));
    }
    match &row.kind {
        Kind::Letter { letter, target } => {
            if *letter as usize >= alphabet.letters {
                Err(row_fault(side, index, RowFault::Letter))
            } else if *target as usize >= plant.states {
                Err(row_fault(side, index, RowFault::Target))
            } else {
                Ok(())
            }
        }
        Kind::Silent { target } => check_step(plant, side, index, source, *target),
        Kind::Observe { delivery, target } => match side {
            Side::Canonical => Err(row_fault(side, index, RowFault::Adapter)),
            Side::Candidate => {
                if *delivery as usize >= alphabet.deliveries {
                    Err(row_fault(side, index, RowFault::Delivery))
                } else {
                    check_step(plant, side, index, source, *target)
                }
            }
        },
        Kind::Choose {
            view,
            private,
            targets,
        } => match side {
            Side::Canonical => Err(row_fault(side, index, RowFault::Adapter)),
            Side::Candidate => {
                if *view as usize >= alphabet.views {
                    Err(row_fault(side, index, RowFault::View))
                } else if *private as usize >= alphabet.privates {
                    Err(row_fault(side, index, RowFault::Private))
                } else if targets.len() != alphabet.encodings {
                    Err(row_fault(side, index, RowFault::Width))
                } else {
                    check_targets(plant, index, source, targets)
                }
            }
        },
        Kind::Receipt { receipt, target } => match side {
            Side::Canonical => Err(row_fault(side, index, RowFault::Adapter)),
            Side::Candidate => {
                if *receipt as usize >= alphabet.receipts {
                    Err(row_fault(side, index, RowFault::Receipt))
                } else {
                    check_step(plant, side, index, source, *target)
                }
            }
        },
    }
}

/// A silent step from `source`: the target is in range and of lower rank.
fn check_step(
    plant: &Plant,
    side: Side,
    index: usize,
    source: usize,
    target: u16,
) -> Result<(), Defect> {
    let target = target as usize;
    if target >= plant.states {
        Err(row_fault(side, index, RowFault::Target))
    } else if plant.rank[target] >= plant.rank[source] {
        Err(row_fault(side, index, RowFault::Rank))
    } else {
        Ok(())
    }
}

fn check_targets(
    plant: &Plant,
    index: usize,
    source: usize,
    targets: &Vec<u16>,
) -> Result<(), Defect> {
    let mut found = None;
    let mut encoding = 0;
    let mut stop = false;
    while encoding < targets.len() && !stop {
        match check_step(plant, Side::Candidate, index, source, targets[encoding]) {
            Ok(()) => encoding += 1,
            Err(defect) => {
                found = Some(defect);
                stop = true;
            }
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

fn zeros(len: usize) -> Vec<usize> {
    let mut counts = Vec::new();
    let mut index = 0;
    while index < len {
        counts.push(0);
        index += 1;
    }
    counts
}

/// The number of rows of each state; sources are already in range.
fn row_counts(plant: &Plant) -> Vec<usize> {
    let mut counts = zeros(plant.states);
    let mut index = 0;
    while index < plant.rows.len() {
        let source = plant.rows[index].source as usize;
        counts[source] += 1;
        index += 1;
    }
    counts
}

fn is_letter(kind: &Kind) -> bool {
    match kind {
        Kind::Letter { .. } => true,
        _ => false,
    }
}

fn is_choose(kind: &Kind) -> bool {
    match kind {
        Kind::Choose { .. } => true,
        _ => false,
    }
}

/// A Choose row whose state has another row.
fn shared(row: &Row, counts: &Vec<usize>) -> bool {
    is_choose(&row.kind) && counts[row.source as usize] != 1
}

/// Every Choose row is its state's only row.
fn check_shared(plant: &Plant, counts: &Vec<usize>, side: Side) -> Result<(), Defect> {
    let mut found = None;
    let mut index = 0;
    let mut stop = false;
    while index < plant.rows.len() && !stop {
        if shared(&plant.rows[index], counts) {
            found = Some(row_fault(side, index, RowFault::Shared));
            stop = true;
        } else {
            index += 1;
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

/// An input Letter row whose state has a non-Letter row; `busy` holds the
/// plant states with a non-Letter row.
fn off_cut(row: &Row, inputs: usize, busy: u64) -> bool {
    match &row.kind {
        Kind::Letter { letter, .. } => {
            (*letter as usize) < inputs && busy & (1u64 << (row.source as usize)) != 0
        }
        _ => false,
    }
}

/// Inputs only at quiescent states: no input Letter row sits at a state with
/// a non-Letter row. The shift relies on `states <= 64` from `check_alphabet`
/// and on sources in range.
fn check_cuts(plant: &Plant, inputs: usize, side: Side) -> Result<(), Defect> {
    let busy = busy(plant);
    let mut found = None;
    let mut index = 0;
    let mut stop = false;
    while index < plant.rows.len() && !stop {
        if off_cut(&plant.rows[index], inputs, busy) {
            found = Some(row_fault(side, index, RowFault::Cut));
            stop = true;
        } else {
            index += 1;
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

fn mark_fault(terminal: bool, mark: Option<Mark>) -> Option<StateFault> {
    match mark {
        None => {
            if terminal {
                Some(StateFault::Unmarked)
            } else {
                None
            }
        }
        Some(_) => {
            if terminal {
                None
            } else {
                Some(StateFault::Marked)
            }
        }
    }
}

/// A state is terminal iff it is marked.
fn check_marks(plant: &Plant, counts: &Vec<usize>, side: Side) -> Result<(), Defect> {
    let mut found = None;
    let mut state = 0;
    let mut stop = false;
    while state < plant.states && !stop {
        match mark_fault(counts[state] == 0, plant.endpoint[state]) {
            None => state += 1,
            Some(fault) => {
                found = Some(Defect::State { side, state, fault });
                stop = true;
            }
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

/// Whether `len == outer * inner`, without overflow.
fn product_is(len: usize, outer: usize, inner: usize) -> bool {
    if outer == 0 {
        len == 0
    } else {
        len % outer == 0 && len / outer == inner
    }
}

fn check_transducer(alphabet: &Alphabet, adapter: &Transducer) -> Result<(), Defect> {
    let memories = adapter.memories;
    if adapter.init.len() != alphabet.initial_views {
        return Err(Defect::Length { table: Table::Init });
    }
    match check_memories(&adapter.init, memories, Table::Init) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    if !product_is(adapter.observe.len(), memories, alphabet.deliveries) {
        return Err(Defect::Length {
            table: Table::Observe,
        });
    }
    match check_memories(&adapter.observe, memories, Table::Observe) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    let choices = adapter.choose.len();
    if choices % memories != 0 || !product_is(choices / memories, alphabet.views, alphabet.privates)
    {
        return Err(Defect::Length {
            table: Table::Choose,
        });
    }
    match check_picks(&adapter.choose, memories, alphabet.encodings) {
        Ok(()) => {}
        Err(defect) => return Err(defect),
    }
    if !product_is(adapter.receipt.len(), memories, alphabet.receipts) {
        return Err(Defect::Length {
            table: Table::Receipt,
        });
    }
    check_memories(&adapter.receipt, memories, Table::Receipt)
}

fn check_memories(entries: &Vec<u16>, memories: usize, table: Table) -> Result<(), Defect> {
    let mut found = None;
    let mut entry = 0;
    let mut stop = false;
    while entry < entries.len() && !stop {
        if entries[entry] as usize >= memories {
            found = Some(Defect::Entry {
                table,
                entry,
                fault: EntryFault::Memory,
            });
            stop = true;
        } else {
            entry += 1;
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

fn pick_fault(pick: Pick, memories: usize, encodings: usize) -> Option<EntryFault> {
    if pick.encoding as usize >= encodings {
        Some(EntryFault::Encoding)
    } else if pick.next as usize >= memories {
        Some(EntryFault::Memory)
    } else {
        None
    }
}

fn check_picks(entries: &Vec<Pick>, memories: usize, encodings: usize) -> Result<(), Defect> {
    let mut found = None;
    let mut entry = 0;
    let mut stop = false;
    while entry < entries.len() && !stop {
        match pick_fault(entries[entry], memories, encodings) {
            None => entry += 1,
            Some(fault) => {
                found = Some(Defect::Entry {
                    table: Table::Choose,
                    entry,
                    fault,
                });
                stop = true;
            }
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

fn anchor_fault(instance: &Instance, anchor: Anchor) -> Option<AnchorFault> {
    if anchor.canonical as usize >= instance.canonical.states {
        Some(AnchorFault::Canonical)
    } else if anchor.candidate as usize >= instance.candidate.states {
        Some(AnchorFault::Candidate)
    } else if anchor.initial_view as usize >= instance.alphabet.initial_views {
        Some(AnchorFault::View)
    } else {
        None
    }
}

fn check_anchors(instance: &Instance) -> Result<(), Defect> {
    let mut found = None;
    let mut anchor = 0;
    let mut stop = false;
    while anchor < instance.anchors.len() && !stop {
        match anchor_fault(instance, instance.anchors[anchor]) {
            None => anchor += 1,
            Some(fault) => {
                found = Some(Defect::Anchor { anchor, fault });
                stop = true;
            }
        }
    }
    match found {
        Some(defect) => Err(defect),
        None => Ok(()),
    }
}

/// The last edge of a search pair's discovery path.
#[derive(Clone, Copy)]
struct Step {
    parent: usize,
    letter: u16,
}

/// A visited pair of closed state sets, over product ids.
#[derive(Clone, Copy)]
struct Pair {
    canonical: u64,
    candidate: u64,
    step: Option<Step>,
}

/// A receptiveness violation, before its word is attached.
#[derive(Clone, Copy)]
struct Split {
    input: u16,
    enabled: u16,
    refused: u16,
}

/// The first failing check at a pair.
#[derive(Clone, Copy)]
enum Failure {
    Enabling { side: Side, split: Split },
    Mismatch(Mismatch),
}

/// The product ids `state * memories ..< (state + 1) * memories`.
fn block(state: usize, memories: usize) -> u64 {
    (u64::MAX >> (MAX_STATES - memories)) << (state * memories)
}

fn bit(state: usize, memory: usize, memories: usize) -> u64 {
    1u64 << (state * memories + memory)
}

/// The product successor of `(source, memory)` along a non-Letter row; the
/// empty set for a Letter row.
fn silent_move(
    alphabet: &Alphabet,
    memories: usize,
    adapter: &Transducer,
    kind: &Kind,
    memory: usize,
) -> u64 {
    match kind {
        Kind::Letter { .. } => 0,
        Kind::Silent { target } => bit(*target as usize, memory, memories),
        Kind::Observe { delivery, target } => {
            let next = adapter.observe[memory * alphabet.deliveries + *delivery as usize];
            bit(*target as usize, next as usize, memories)
        }
        Kind::Choose {
            view,
            private,
            targets,
        } => {
            let pick = adapter.choose[(memory * alphabet.views + *view as usize)
                * alphabet.privates
                + *private as usize];
            bit(
                targets[pick.encoding as usize] as usize,
                pick.next as usize,
                memories,
            )
        }
        Kind::Receipt { receipt, target } => {
            let next = adapter.receipt[memory * alphabet.receipts + *receipt as usize];
            bit(*target as usize, next as usize, memories)
        }
    }
}

/// The silent successor of `(row.source, memory)` when `set` holds it.
fn silent_from(
    alphabet: &Alphabet,
    memories: usize,
    adapter: &Transducer,
    row: &Row,
    set: u64,
    memory: usize,
) -> u64 {
    if set & bit(row.source as usize, memory, memories) != 0 {
        silent_move(alphabet, memories, adapter, &row.kind, memory)
    } else {
        0
    }
}

/// The silent successors of `set` along `row`, over every memory.
fn silent_row(
    alphabet: &Alphabet,
    memories: usize,
    adapter: &Transducer,
    row: &Row,
    set: u64,
) -> u64 {
    let mut next = 0u64;
    let mut memory = 0;
    while memory < memories {
        next |= silent_from(alphabet, memories, adapter, row, set, memory);
        memory += 1;
    }
    next
}

/// `set` and its one-step silent successors.
fn silent_pass(
    alphabet: &Alphabet,
    plant: &Plant,
    memories: usize,
    adapter: &Transducer,
    set: u64,
) -> u64 {
    let mut next = set;
    let mut index = 0;
    while index < plant.rows.len() {
        next |= silent_row(alphabet, memories, adapter, &plant.rows[index], set);
        index += 1;
    }
    next
}

/// The least superset of `set` closed under silent moves.
fn closure(
    alphabet: &Alphabet,
    plant: &Plant,
    memories: usize,
    adapter: &Transducer,
    set: u64,
) -> u64 {
    let mut current = set;
    let mut stop = false;
    while !stop {
        let next = silent_pass(alphabet, plant, memories, adapter, current);
        if next == current {
            stop = true;
        } else {
            current = next;
        }
    }
    current
}

/// The target of a Letter row on `letter`.
fn letter_target(kind: &Kind, letter: u16) -> Option<usize> {
    match kind {
        Kind::Letter {
            letter: label,
            target,
        } => {
            if *label == letter {
                Some(*target as usize)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The successors of `set` along `row` when it is a Letter row on `letter`.
/// Memory is kept.
fn letter_step(row: &Row, memories: usize, set: u64, letter: u16) -> u64 {
    let source = row.source as usize;
    match letter_target(&row.kind, letter) {
        Some(target) => {
            ((set & block(source, memories)) >> (source * memories)) << (target * memories)
        }
        None => 0,
    }
}

/// The successors of `set` on `letter`, before closure.
fn letter_targets(plant: &Plant, memories: usize, set: u64, letter: u16) -> u64 {
    let mut next = 0u64;
    let mut index = 0;
    while index < plant.rows.len() {
        next |= letter_step(&plant.rows[index], memories, set, letter);
        index += 1;
    }
    next
}

/// The states of `set` at the source of `row` when it is a Letter row on
/// `letter`.
fn letter_source(row: &Row, memories: usize, set: u64, letter: u16) -> u64 {
    match letter_target(&row.kind, letter) {
        Some(_) => set & block(row.source as usize, memories),
        None => 0,
    }
}

/// The states of `set` with a Letter row on `letter`.
fn letter_sources(plant: &Plant, memories: usize, set: u64, letter: u16) -> u64 {
    let mut found = 0u64;
    let mut index = 0;
    while index < plant.rows.len() {
        found |= letter_source(&plant.rows[index], memories, set, letter);
        index += 1;
    }
    found
}

/// The source of `row` when it is not a Letter row.
fn busy_bit(row: &Row) -> u64 {
    if is_letter(&row.kind) {
        0
    } else {
        1u64 << (row.source as usize)
    }
}

/// The plant states with a non-Letter row.
fn busy(plant: &Plant) -> u64 {
    let mut found = 0u64;
    let mut index = 0;
    while index < plant.rows.len() {
        found |= busy_bit(&plant.rows[index]);
        index += 1;
    }
    found
}

/// The quiescent product states: those of plant states without a non-Letter
/// row. Terminal states are quiescent and enable no input.
fn quiet(plant: &Plant, memories: usize) -> u64 {
    let busy = busy(plant);
    let mut found = 0u64;
    let mut state = 0;
    while state < plant.states {
        if busy & (1u64 << state) == 0 {
            found |= block(state, memories);
        }
        state += 1;
    }
    found
}

/// The lowest id in a nonempty `mask`.
fn lowest(mask: u64) -> u16 {
    let mut index = 0;
    let mut stop = false;
    while index < MAX_STATES && !stop {
        if mask & (1u64 << index) != 0 {
            stop = true;
        } else {
            index += 1;
        }
    }
    index as u16
}

/// Check 1: the first input that some, but not all, `resting` states enable.
fn enabling(plant: &Plant, memories: usize, inputs: usize, resting: u64) -> Option<Split> {
    let mut found = None;
    let mut input = 0;
    let mut stop = false;
    while input < inputs && !stop {
        let enabled = letter_sources(plant, memories, resting, input as u16);
        if enabled != 0 && enabled != resting {
            found = Some(Split {
                input: input as u16,
                enabled: lowest(enabled),
                refused: lowest(resting ^ enabled),
            });
            stop = true;
        } else {
            input += 1;
        }
    }
    found
}

fn holder(on_canonical: bool) -> Side {
    if on_canonical {
        Side::Canonical
    } else {
        Side::Candidate
    }
}

/// Check 2: the first letter enabled on one side only.
fn letter_mismatch(instance: &Instance, pair: Pair) -> Option<Mismatch> {
    let memories = instance.adapter.memories;
    let mut found = None;
    let mut letter = 0;
    let mut stop = false;
    while letter < instance.alphabet.letters && !stop {
        let canonical = letter_targets(&instance.canonical, 1, pair.canonical, letter as u16) != 0;
        let candidate =
            letter_targets(&instance.candidate, memories, pair.candidate, letter as u16) != 0;
        if canonical != candidate {
            found = Some(Mismatch::Letter {
                letter: letter as u16,
                present_on: holder(canonical),
            });
            stop = true;
        } else {
            letter += 1;
        }
    }
    found
}

fn mark_bit(mark: Option<Mark>) -> u8 {
    match mark {
        None => 0,
        Some(Mark::Success) => 1,
        Some(Mark::Deadlock) => 2,
        Some(Mark::BlockedPending) => 4,
    }
}

/// The marks of the terminal states in `set`, one bit per [`Mark`].
fn marks(plant: &Plant, memories: usize, set: u64) -> u8 {
    let mut found = 0u8;
    let mut state = 0;
    while state < plant.states {
        if set & block(state, memories) != 0 {
            found |= mark_bit(plant.endpoint[state]);
        }
        state += 1;
    }
    found
}

/// Check 3: the first mark present on one side only.
fn mark_mismatch(canonical: u8, candidate: u8) -> Option<Mismatch> {
    let differ = canonical ^ candidate;
    if differ & 1 != 0 {
        Some(Mismatch::Mark {
            mark: Mark::Success,
            present_on: holder(canonical & 1 != 0),
        })
    } else if differ & 2 != 0 {
        Some(Mismatch::Mark {
            mark: Mark::Deadlock,
            present_on: holder(canonical & 2 != 0),
        })
    } else if differ & 4 != 0 {
        Some(Mismatch::Mark {
            mark: Mark::BlockedPending,
            present_on: holder(canonical & 4 != 0),
        })
    } else {
        None
    }
}

/// Checks 1 to 3 at one pair, in order.
fn check_pair(
    instance: &Instance,
    quiet_canonical: u64,
    quiet_candidate: u64,
    pair: Pair,
) -> Option<Failure> {
    let inputs = instance.alphabet.inputs;
    let memories = instance.adapter.memories;
    match enabling(
        &instance.canonical,
        1,
        inputs,
        pair.canonical & quiet_canonical,
    ) {
        Some(split) => {
            return Some(Failure::Enabling {
                side: Side::Canonical,
                split,
            });
        }
        None => {}
    }
    match enabling(
        &instance.candidate,
        memories,
        inputs,
        pair.candidate & quiet_candidate,
    ) {
        Some(split) => {
            return Some(Failure::Enabling {
                side: Side::Candidate,
                split,
            });
        }
        None => {}
    }
    match letter_mismatch(instance, pair) {
        Some(mismatch) => return Some(Failure::Mismatch(mismatch)),
        None => {}
    }
    let canonical = marks(&instance.canonical, 1, pair.canonical);
    let candidate = marks(&instance.candidate, memories, pair.candidate);
    match mark_mismatch(canonical, candidate) {
        Some(mismatch) => Some(Failure::Mismatch(mismatch)),
        None => None,
    }
}

fn known(pairs: &Vec<Pair>, canonical: u64, candidate: u64) -> bool {
    let mut found = false;
    let mut index = 0;
    while index < pairs.len() && !found {
        let pair = pairs[index];
        if pair.canonical == canonical && pair.candidate == candidate {
            found = true;
        } else {
            index += 1;
        }
    }
    found
}

/// Appends every new successor pair of `pairs[index]`, in letter order, while
/// `pairs` holds fewer than `instance.budget` entries. Returns whether a new
/// pair found `pairs` full; the expansion then stops without it.
fn expand(instance: &Instance, pairs: &mut Vec<Pair>, index: usize) -> bool {
    let alphabet = &instance.alphabet;
    let adapter = &instance.adapter;
    let memories = adapter.memories;
    let pair = pairs[index];
    let mut letter = 0;
    let mut exhausted = false;
    while letter < alphabet.letters && !exhausted {
        let canonical = letter_targets(&instance.canonical, 1, pair.canonical, letter as u16);
        let candidate =
            letter_targets(&instance.candidate, memories, pair.candidate, letter as u16);
        if canonical != 0 && candidate != 0 {
            let canonical = closure(alphabet, &instance.canonical, 1, adapter, canonical);
            let candidate = closure(alphabet, &instance.candidate, memories, adapter, candidate);
            if !known(pairs, canonical, candidate) {
                if pairs.len() < instance.budget {
                    pairs.push(Pair {
                        canonical,
                        candidate,
                        step: Some(Step {
                            parent: index,
                            letter: letter as u16,
                        }),
                    });
                } else {
                    exhausted = true;
                }
            }
        }
        letter += 1;
    }
    exhausted
}

/// The letters of the discovery path to `pairs[index]`, last first.
fn trail(pairs: &Vec<Pair>, index: usize) -> Vec<u16> {
    let mut letters = Vec::new();
    let mut cursor = index;
    let mut stop = false;
    while !stop {
        let step = pairs[cursor].step;
        match step {
            Some(step) => {
                letters.push(step.letter);
                cursor = step.parent;
            }
            None => stop = true,
        }
    }
    letters
}

fn reversed(letters: &Vec<u16>) -> Vec<u16> {
    let mut word = Vec::new();
    let mut index = letters.len();
    while index > 0 {
        index -= 1;
        word.push(letters[index]);
    }
    word
}

fn failed(anchor: usize, word: Vec<u16>, failure: Failure) -> Verdict {
    match failure {
        Failure::Enabling { side, split } => Verdict::Invalid(Defect::Enabling {
            anchor,
            side,
            word,
            input: split.input,
            enabled: split.enabled,
            refused: split.refused,
        }),
        Failure::Mismatch(mismatch) => Verdict::NonExact {
            anchor,
            word,
            mismatch,
        },
    }
}

/// Breadth-first search from the anchor's start pair: the first failing pair,
/// or `Exhausted` when a new pair finds `budget` pairs visited. The checks at
/// a pair run before its expansion. The start pair fits: `budget >= 1`.
fn search(
    instance: &Instance,
    anchor: usize,
    quiet_canonical: u64,
    quiet_candidate: u64,
    start: Pair,
) -> Option<Verdict> {
    let mut pairs = Vec::new();
    pairs.push(start);
    let mut found = None;
    let mut cursor = 0;
    let mut stop = false;
    while cursor < pairs.len() && !stop {
        match check_pair(instance, quiet_canonical, quiet_candidate, pairs[cursor]) {
            Some(failure) => {
                let word = reversed(&trail(&pairs, cursor));
                found = Some(failed(anchor, word, failure));
                stop = true;
            }
            None => {
                if expand(instance, &mut pairs, cursor) {
                    found = Some(Verdict::Exhausted {
                        anchor,
                        visited: pairs.len(),
                    });
                    stop = true;
                } else {
                    cursor += 1;
                }
            }
        }
    }
    found
}

/// One anchor: H from its state, C x T from its state and `init[initial_view]`.
fn explore(instance: &Instance, anchor: usize) -> Option<Verdict> {
    let alphabet = &instance.alphabet;
    let adapter = &instance.adapter;
    let memories = adapter.memories;
    let start = instance.anchors[anchor];
    let memory = adapter.init[start.initial_view as usize] as usize;
    let canonical = closure(
        alphabet,
        &instance.canonical,
        1,
        adapter,
        bit(start.canonical as usize, 0, 1),
    );
    let candidate = closure(
        alphabet,
        &instance.candidate,
        memories,
        adapter,
        bit(start.candidate as usize, memory, memories),
    );
    let pair = Pair {
        canonical,
        candidate,
        step: None,
    };
    search(
        instance,
        anchor,
        quiet(&instance.canonical, 1),
        quiet(&instance.candidate, memories),
        pair,
    )
}

/// Anchors are never pooled: the first failing or exhausted anchor decides.
fn explore_anchors(instance: &Instance) -> Verdict {
    let mut verdict = Verdict::Exact;
    let mut anchor = 0;
    let mut stop = false;
    while anchor < instance.anchors.len() && !stop {
        match explore(instance, anchor) {
            None => anchor += 1,
            Some(found) => {
                verdict = found;
                stop = true;
            }
        }
    }
    verdict
}

/// operation-reset synthesis: a driver over [`validate`] for one
/// strategy class, with leaf folding, a quotient pass over an exact
/// adapter, a census for the least reset adapter, and the ordered
/// contraction at a complete forced horizon. It is Rust only: Charon starts from `validate`, so this module is
/// not extracted, and no theorem is about it.
///
/// The Choose rows of C are the operation boundaries. The reset law: T's
/// memory after each Choose row is the root memory 0, and `init` gives 0 for
/// each initial view. Thus T's encoding at a Choose row is a function of the
/// view, the private value, and the within-operation input word: the Observe
/// deliveries and Receipt receipts since the last Choose row or the anchor.
/// One root serves each operation, the first one included. A Choose row reads
/// its view, and no cut before it can read that view, so roots per view add
/// nothing: the choose entries of a tree are already per view. A T whose
/// `init` gives another memory can treat the first operation differently from
/// later ones; that T is outside the law.
///
/// Let `d = deliveries + receipts` and let L be the largest number of Observe
/// and Receipt rows on a path of C without a Choose row. The complete tree of
/// input words has `K = d^0 + d^1 + ... + d^L` nodes in breadth-first order:
/// node 0 is the root, and cut `x` (a delivery, or `deliveries + receipt`)
/// moves a node `n` above depth L to `n * d + 1 + x`. A node at depth L maps
/// to itself; no run leaves it by a cut. A tree is the transducer with
/// `memories = K`, these `observe` and `receipt` tables, and
/// `choose[(n * views + view) * privates + private] = Pick { encoding, next:
/// 0 }`. The encodings are the free entries, so there are
/// `encodings^(K * views * privates)` trees. Each `Pick` is lawful, so no
/// legality filter applies.
///
/// Leaf folding: for L >= 1, the first `I = d^0 + ... + d^(L-1)` nodes are
/// internal, and the other nodes are leaves. The output row of a node is its
/// encodings over each view and private value. The fold keeps each internal
/// node and its entries. It maps each leaf to the lowest internal node with
/// an equal output row, else to the representative of the row. The
/// representatives take the ids I, I + 1, ... in leaf order. A representative
/// has the row of its first leaf, and each of its Observe and Receipt entries
/// is its own id. Thus a fold has at most `B_leaf = I + min(d^L, a^s - 1)`
/// memories, with `a` encodings and `s = views * privates`. When no leaf
/// merges, the fold is the tree. T4: if the gate accepts, a run that
/// reaches a leaf makes no cut before the next Choose row. Thus the map sends
/// each run of C x tree to a run of C x fold, and each run of C x fold lifts
/// to a run of C x tree, so the two products have the same languages and the
/// same receptiveness. T4 is prose and is not mechanized. The fold code is
/// not trusted: on each fold, the driver checks the hypotheses of T4 on the
/// map, the certificate.
///
/// Unrolling: the gate and L bound each input word by L cuts. On each run, a
/// reset-conforming T with any number of memories then behaves as the tree
/// whose encoding at each entry is T's encoding after that input word, so the
/// two products have the same languages and the same receptiveness. Thus, if
/// each tree is `NonExact`, no reset-conforming adapter is exact: by
/// `validate_complete`, none gives `Receptive` and `LanguagesEqual`. This
/// statement is not mechanized.
pub mod reset {
    use super::{
        Alphabet, Defect, Instance, Kind, MAX_STATES, Pick, Plant, Transducer, Verdict,
        check_tables, check_transducer, validate,
    };

    /// The most encodings that a [`Pick`] can name: its encoding is a `u16`.
    const PICKABLE: usize = 1 << 16;

    /// The most tree nodes: node ids are `u16`.
    const NODE_IDS: usize = 1 << 16;

    /// The most entries in the four tables of a generated transducer. This is
    /// a resource policy of the driver, not a limit of [`validate`].
    pub const MAX_TABLE: usize = 1 << 20;

    /// The size of the reset search.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Reset {
        /// L: the most Observe and Receipt rows on a path of C without a
        /// Choose row.
        pub depth: u32,
        /// K: the tree nodes, `d^0 + ... + d^L` with `d = deliveries +
        /// receipts`.
        pub nodes: usize,
        /// B_leaf: the most memories of a fold. It is `d^0 + ... + d^(L-1) +
        /// min(d^L, a^s - 1)` for L >= 1, with `a` encodings (at most 2^16)
        /// and `s = views * privates`, and 1 for L = 0. It saturates at
        /// `usize::MAX`.
        pub bound: usize,
        /// The tree count: `encodings^(K * views * privates)`, with at most
        /// 2^16 encodings that a [`Pick`] can name.
        pub trees: usize,
        /// The adapters that [`validate`] sees.
        pub search: Search,
    }

    /// The adapters that [`validate`] sees in the search.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Search {
        /// Each tree: K times the states of C is at most [`MAX_STATES`].
        Trees,
        /// The fold of each tree: K times the states of C is above
        /// [`MAX_STATES`], and B_leaf times the states of C is not.
        Folds,
    }

    /// The failed condition of the mode gate.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Gate {
        /// The Observe or Receipt row `row` of C is on a cycle without a
        /// Choose row, so the input words of one operation have no bound.
        Cycle { row: usize },
    }

    /// The limit that stops the driver before a decision.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Resource {
        /// The tables of a generated transducer need `entries` entries,
        /// above [`MAX_TABLE`]. `entries` saturates at `usize::MAX`.
        Tables { entries: usize },
        /// K times the states of C is above [`MAX_STATES`]. Also, B_leaf
        /// times the states of C is above [`MAX_STATES`], or K is above
        /// 2^16, the node ids that a `u16` names. `nodes` and `bound`
        /// saturate at `usize::MAX`.
        Envelope { nodes: usize, bound: usize },
        /// More than `cap` trees. `trees` saturates at `usize::MAX`.
        Trees { trees: usize, cap: usize },
        /// More than `cap` tree nodes, or more than 2^16, the node ids that a
        /// `u16` names. Only [`contract`] gives it. `nodes` saturates at
        /// `usize::MAX`.
        Nodes { nodes: usize, cap: usize },
        /// [`validate`] gives `Exhausted { anchor, visited }` for tree
        /// `tree`, or for its fold under [`Search::Folds`]; each lower tree
        /// is `NonExact` or fails receptiveness.
        Exhausted {
            tree: usize,
            anchor: usize,
            visited: usize,
        },
    }

    /// A defect of this module, or of a statement that it rests on. It is
    /// never a decision about the instance.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Inconsistency {
        /// The map fails the certificate of the fold or of the quotient.
        Certificate,
        /// [`validate`] gives this verdict for a generated adapter: a static
        /// defect of a tree or of a fold, or a verdict other than `Exact` for
        /// the fold of an exact tree or for the quotient of an exact adapter.
        Verdict(Verdict),
    }

    /// The result of [`synthesize`], with its verdict
    /// six-verdict contract. `tree` is always the index of a tree, also under
    /// [`Search::Folds`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Synthesis {
        /// The exact witness: `adapter` is the fold of tree `tree`, `map`
        /// sends each node of the tree to its memory in `adapter`, and
        /// [`validate`] gives `Exact` for `adapter`. When no leaf merges,
        /// `adapter` is the tree, and `map` is the identity.
        Exact {
            tree: usize,
            adapter: Transducer,
            map: Vec<u16>,
            reset: Reset,
        },
        /// Verdict 1: the tables fail a static check of [`validate`].
        Invalid(Defect),
        /// Verdict 1: the instance is outside the mode. Nothing follows for
        /// the instance in general.
        Outside(Gate),
        /// Verdict 1: no tree is exact, and tree `tree` is the first that
        /// fails the receptiveness check of the search (`Defect::Enabling`).
        /// Under [`Search::Folds`], the check is on its fold, and the ids of
        /// `defect` are product ids of the fold.
        Unreceptive {
            tree: usize,
            defect: Defect,
            reset: Reset,
        },
        /// Verdict 5, scoped to the reset law: each tree is `NonExact`, or
        /// each fold under [`Search::Folds`]. An adapter outside the law can
        /// be exact.
        Absent { reset: Reset },
        /// Verdict 6: a resource limit. It is never a negative answer.
        Resource(Resource),
        /// No verdict: a defect of this module or T4 at tree
        /// `tree`. The tests pin that it does not occur on the families.
        Inconsistent {
            tree: usize,
            inconsistency: Inconsistency,
        },
    }

    /// The result of [`minimize`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Minimized {
        /// `adapter` is the quotient, `map` sends each memory of the input to
        /// its class, and [`validate`] gives `Exact` for `adapter`.
        Exact { adapter: Transducer, map: Vec<u16> },
        /// [`validate`] gives this verdict, not `Exact`, for the input. The
        /// pass does not run.
        Unexact(Verdict),
        /// No verdict: the quotient `adapter` and its `map` fail the
        /// certificate, or [`validate`] does not give `Exact` for `adapter`.
        Inconsistent {
            adapter: Transducer,
            map: Vec<u16>,
            inconsistency: Inconsistency,
        },
    }

    /// One level of the census of [`least`]: the reset tables with one memory
    /// count, each refuted by [`validate`].
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Census {
        /// The memory count k.
        pub memories: usize,
        /// The reset tables with k memories: `k^(k * d) * a^(k * s)`, with
        /// `d = deliveries + receipts`, `a` the encodings and `s = views *
        /// privates`.
        pub tables: usize,
        /// The tables for which [`validate`] gives `Defect::Enabling`. For
        /// each other table it gives `NonExact`.
        pub unreceptive: usize,
    }

    /// The pass that gives the adapter of a [`Least`] outcome.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Source {
        /// The fold of the exact tree of [`synthesize`].
        Fold,
        /// The quotient of the fold by [`minimize`].
        Quotient,
        /// The ordered contraction of [`contract`].
        Contraction,
        /// The first exact table of the census.
        Census,
    }

    /// The limit that stops the census of [`least`] before a decision.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Stop {
        /// The census has validated `cap` tables, and the next table is one
        /// of the `tables` reset tables with `memories` memories. `tables`
        /// saturates at `usize::MAX`.
        Cap {
            memories: usize,
            tables: usize,
            cap: usize,
        },
        /// [`validate`] gives `Exhausted { anchor, visited }` for table
        /// `table` (its index in the census order) with `memories` memories.
        Exhausted {
            memories: usize,
            table: usize,
            anchor: usize,
            visited: usize,
        },
    }

    /// The step of [`least`] at which a defect occurs.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Stage {
        /// The quotient of the fold by [`minimize`].
        Quotient,
        /// The contraction of [`contract`], or its separated set.
        Contraction,
        /// Table `table` (its index in the census order) with `memories`
        /// memories.
        Census { memories: usize, table: usize },
    }

    /// One pair experiment of a separated set: after the cut word `suffix`
    /// from the tree nodes `first` and `second`, the forced encodings at
    /// the choose argument `argument` are `encodings[0]` and `encodings[1]`,
    /// and they differ.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Experiment {
        /// The first tree node of the pair.
        pub first: usize,
        /// The second tree node of the pair, after `first` in index order.
        pub second: usize,
        /// The common suffix, as cuts: a delivery, or `deliveries + receipt`.
        pub suffix: Vec<u16>,
        /// The choose argument `view * privates + private`.
        pub argument: usize,
        /// The forced encodings after `first` and after `second`.
        pub encodings: [u16; 2],
    }

    /// A separated set of tree nodes: one experiment per pair of
    /// representatives, in the pair order (0, 1), (0, 2), ..., (1, 2), ....
    /// It is the certificate, and its count is a lower
    /// bound on the memories of each exact adapter (see [`contract`]).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Separation {
        /// The tree nodes whose classes are the memories of the contraction,
        /// in memory order.
        pub representatives: Vec<usize>,
        /// One experiment per pair of representatives.
        pub experiments: Vec<Experiment>,
    }

    /// The result of [`least`]. Each outcome other than `Inconsistent`
    /// carries a validated witness or the outcome of [`synthesize`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Least {
        /// The minimum within the reset law. `adapter` is a reset table with
        /// `memories` memories, and [`validate`] gives `Exact` for it. Each
        /// reset table with fewer memories is refuted: `census` has one entry
        /// per memory count below `memories`. `map[n]` is the memory of
        /// `adapter` after the cut word of tree node `n` from memory 0, and
        /// `tree` is the index of the tree with the encodings of `adapter` at
        /// those memories: the policy of `adapter`. `separation` is the
        /// separated set of [`contract`] when it applies and has `memories`
        /// representatives.
        Exact {
            memories: usize,
            adapter: Transducer,
            tree: usize,
            map: Vec<u16>,
            source: Source,
            census: Vec<Census>,
            separation: Option<Separation>,
            reset: Reset,
        },
        /// A resource stop with an interval: each reset table with fewer than
        /// `lower` memories is refuted, and `adapter`, with `upper`
        /// memories, is a validated witness. It is never a negative answer
        /// at `lower` or above.
        Bounded {
            lower: usize,
            upper: usize,
            adapter: Transducer,
            tree: usize,
            map: Vec<u16>,
            source: Source,
            census: Vec<Census>,
            stop: Stop,
            reset: Reset,
        },
        /// [`synthesize`] gives this outcome, not `Exact`, with its own trust
        /// basis. The census does not run.
        Synthesis(Synthesis),
        /// No verdict: a defect of this module, or of a statement that it
        /// rests on.
        Inconsistent {
            stage: Stage,
            inconsistency: Inconsistency,
        },
    }

    /// Why [`contract`] does not apply. `entry` is `node * s + argument`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Refusal {
        /// No Choose row reads the entry at the end of a path from an anchor
        /// without a Choose row and without a Letter row.
        Unread { entry: usize },
        /// A Choose row reads the entry, and `allowed` encodings, two or
        /// more, are not refused.
        Open { entry: usize, allowed: usize },
        /// Each encoding of the entry is refused.
        Conflict { entry: usize },
    }

    /// The result of [`contract`]. No outcome is a negative answer.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Contracted {
        /// `adapter` is the ordered contraction of the forced profile
        /// `profile` (one encoding per choose entry of the tree), `map[n]` is
        /// its memory after the cut word of tree node `n`, and [`validate`]
        /// gives `Exact` for it. Its memories are the classes of the
        /// representatives of `separation`, in order.
        Exact {
            adapter: Transducer,
            map: Vec<u16>,
            profile: Vec<u16>,
            separation: Separation,
        },
        /// The forced rows are not complete, so Theorem 3 does not apply.
        Refused(Refusal),
        /// [`validate`] gives `verdict` for the contraction: `NonExact`,
        /// `Exhausted`, `Defect::Enabling` or `Defect::Envelope`.
        Unexact {
            adapter: Transducer,
            verdict: Verdict,
        },
        /// A static check of the instance fails, as in [`synthesize`].
        Invalid(Defect),
        /// The instance is outside the mode, as in [`synthesize`].
        Outside(Gate),
        /// A resource limit before the contraction: [`Resource::Tables`] or
        /// [`Resource::Nodes`].
        Resource(Resource),
        /// No verdict: the forced profile or the contraction fails its
        /// certificate, or [`validate`] gives a static defect for the
        /// contraction.
        Inconsistent(Inconsistency),
    }

    /// Searches the reset-conforming adapters of `instance`, at most `cap`
    /// trees, with [`validate`]. The supplied `instance.adapter` is never read.
    ///
    /// 1. Tables: the static checks of [`validate`] on the instance with the
    ///    root-only adapter (one memory, each encoding 0). A defect gives
    ///    [`Synthesis::Invalid`]. The search checks of `validate` depend on
    ///    T, so step 5 runs them for each tree. Before the root-only adapter
    ///    is built, tables above [`MAX_TABLE`] give [`Resource::Tables`].
    /// 2. Gate: the first Observe or Receipt row of C on a cycle without a
    ///    Choose row gives [`Synthesis::Outside`].
    /// 3. Size: L, then K, B_leaf and the tree count.
    /// 4. Search and resources, before any tree is built: if K times the
    ///    states of C is at most [`MAX_STATES`], `validate` sees each tree
    ///    ([`Search::Trees`]). Else, if B_leaf times the states of C is at
    ///    most [`MAX_STATES`] and K is at most 2^16, `validate` sees the fold
    ///    of each tree ([`Search::Folds`]). Else the result is
    ///    [`Resource::Envelope`]. Tree tables above [`MAX_TABLE`] give
    ///    [`Resource::Tables`], and more than `cap` trees give
    ///    [`Resource::Trees`]. A count that overflows is above `cap`.
    /// 5. Trees in index order: tree `t` gives choose entry `i` the digit `i`
    ///    of `t` in base `encodings` (at most 2^16), least significant first.
    ///    Under [`Search::Folds`], the driver folds each tree and checks the
    ///    certificate; a failure gives [`Synthesis::Inconsistent`]. `Exact`
    ///    stops the search, and `Exhausted` stops with
    ///    [`Resource::Exhausted`]. A receptiveness failure is a property of
    ///    one tree, so the search continues; if no tree is exact, the first
    ///    such defect gives [`Synthesis::Unreceptive`]. After step 1, another
    ///    defect is a defect of the generated tables and gives
    ///    [`Synthesis::Inconsistent`]. If each tree is `NonExact`, the result
    ///    is [`Synthesis::Absent`].
    /// 6. Witness: the driver folds the exact tree and checks the
    ///    certificate. If the fold is not the adapter that `validate` saw,
    ///    `validate` checks the fold; a verdict other than `Exact` gives
    ///    [`Synthesis::Inconsistent`]. [`Synthesis::Exact`] returns the fold
    ///    and its map.
    ///
    /// Trust basis of each outcome:
    ///
    /// - `Exact`: `validate_sound` on `adapter`, under each search.
    /// - `Absent`: each tree is `NonExact`, and the owed `reset_decision`
    ///   rests on `validate_complete` and the unrolling. Under
    ///   [`Search::Folds`], each fold is `NonExact`, and the outcome also
    ///   rests on the owed `reset_fold_sound`: T4 with the certificate.
    /// - `Unreceptive`: no tree is exact, and `validate` gives
    ///   `Defect::Enabling` for tree `tree`, or for its fold under
    ///   [`Search::Folds`]. Then the ids are product ids of the fold, and
    ///   `reset_fold_sound` carries the failure to the tree, not the ids.
    /// - `Invalid` and `Outside`: the static checks and the gate.
    /// - `Resource`: none; it is never a negative answer. Under
    ///   [`Search::Folds`], `visited` counts the pairs of the search of the
    ///   fold.
    /// - `Inconsistent`: none; it is never a decision.
    pub fn synthesize(instance: &Instance, cap: usize) -> Synthesis {
        let alphabet = &instance.alphabet;
        if let Err(resource) = fits(alphabet, 1) {
            return Synthesis::Resource(resource);
        }
        // `fits` bounds the product.
        let root = alphabet.views * alphabet.privates;
        let mut trial = Instance {
            alphabet: instance.alphabet,
            canonical: instance.canonical.clone(),
            candidate: instance.candidate.clone(),
            anchors: instance.anchors.clone(),
            adapter: tree(alphabet, 1, 0, root),
            budget: instance.budget,
        };
        if let Err(defect) = check_tables(&trial) {
            return Synthesis::Invalid(defect);
        }
        let plant = &instance.candidate;
        if let Some(row) = cut_on_cycle(plant) {
            return Synthesis::Outside(Gate::Cycle { row });
        }
        let depth = depth(plant);
        let cuts = alphabet.deliveries.saturating_add(alphabet.receipts);
        let nodes = layers(cuts, depth);
        let bound = leaf_bound(alphabet, depth);
        // `nodes >= 1` and `bound >= 1`.
        let within =
            |memories: usize| memories <= MAX_STATES && plant.states <= MAX_STATES / memories;
        let search = if within(nodes) {
            Search::Trees
        } else if within(bound) && nodes <= NODE_IDS {
            Search::Folds
        } else {
            return Synthesis::Resource(Resource::Envelope { nodes, bound });
        };
        if let Err(resource) = fits(alphabet, nodes) {
            return Synthesis::Resource(resource);
        }
        // `fits` bounds the product.
        let entries = nodes * root;
        let choices = alphabet.encodings.min(PICKABLE);
        let trees = match power(choices, entries) {
            Some(trees) if trees <= cap => trees,
            other => {
                return Synthesis::Resource(Resource::Trees {
                    trees: other.unwrap_or(usize::MAX),
                    cap,
                });
            }
        };
        let reset = Reset {
            depth,
            nodes,
            bound,
            trees,
            search,
        };
        let inner = match depth {
            0 => 0,
            _ => layers(cuts, depth - 1),
        };
        let mut raw = tree(alphabet, nodes, inner, entries);
        let mut unreceptive: Option<(usize, Defect)> = None;
        let mut index: usize = 0;
        loop {
            match search {
                Search::Trees => trial.adapter.clone_from(&raw),
                Search::Folds => match certified_fold(alphabet, &raw, inner) {
                    Some((folded, _)) => trial.adapter = folded,
                    None => {
                        return Synthesis::Inconsistent {
                            tree: index,
                            inconsistency: Inconsistency::Certificate,
                        };
                    }
                },
            }
            match validate(&trial) {
                Verdict::Exact => return witness(trial, &raw, inner, index, reset),
                Verdict::NonExact { .. } => {}
                Verdict::Exhausted { anchor, visited } => {
                    return Synthesis::Resource(Resource::Exhausted {
                        tree: index,
                        anchor,
                        visited,
                    });
                }
                Verdict::Invalid(defect @ Defect::Enabling { .. }) => {
                    unreceptive = unreceptive.or(Some((index, defect)));
                }
                other => {
                    return Synthesis::Inconsistent {
                        tree: index,
                        inconsistency: Inconsistency::Verdict(other),
                    };
                }
            }
            if !advance(&mut raw.choose, choices) {
                return match unreceptive {
                    Some((tree, defect)) => Synthesis::Unreceptive {
                        tree,
                        defect,
                        reset,
                    },
                    None => Synthesis::Absent { reset },
                };
            }
            index += 1;
        }
    }

    /// The quotient of the supplied adapter by its coarsest
    /// output-respecting right congruence over the cut alphabet.
    ///
    /// 1. [`validate`] on `instance`. A verdict other than `Exact` gives
    ///    [`Minimized::Unexact`]. Thus the input passes the static checks and
    ///    fits the envelope, and so does the quotient.
    /// 2. Moore refinement: the first blocks are the memories with equal
    ///    output rows, the encodings over each view and private value. A
    ///    memory then reads its block and the blocks of each Observe, Receipt
    ///    and Choose successor, until the block count does not grow. Class
    ///    ids follow the first member, so the class of memory 0 is 0, and a
    ///    reset-conforming input gives a reset-conforming quotient.
    /// 3. Quotient: each class reads its least member, and each entry goes
    ///    through the map.
    /// 4. Certificate: the map is onto the classes and keeps `init` and each
    ///    entry of each memory. A failure gives [`Minimized::Inconsistent`].
    /// 5. [`validate`] on the instance with the quotient. A verdict other
    ///    than `Exact` gives [`Minimized::Inconsistent`].
    ///
    /// T7, proved for the generic model as
    /// `Minerva.Integration.AdapterQuotient.adapterExact_quotient_iff`, is
    /// the reason that the quotient of a well-formed exact adapter is exact.
    /// This Rust pass is not proved; step 5 certifies each result, so
    /// [`Minimized::Exact`] rests on `validate_sound`. The quotient keeps
    /// unreachable classes, as the Lean quotient does. It is not always a
    /// smallest exact adapter.
    pub fn minimize(instance: &Instance) -> Minimized {
        let verdict = validate(instance);
        if verdict != Verdict::Exact {
            return Minimized::Unexact(verdict);
        }
        let alphabet = &instance.alphabet;
        let adapter = &instance.adapter;
        let map = congruence(alphabet, adapter);
        let image = quotient(alphabet, adapter, &map);
        if !check_quotient(alphabet, adapter, &map, &image) {
            return Minimized::Inconsistent {
                adapter: image,
                map,
                inconsistency: Inconsistency::Certificate,
            };
        }
        let mut trial = instance.clone();
        trial.adapter = image;
        match validate(&trial) {
            Verdict::Exact => Minimized::Exact {
                adapter: trial.adapter,
                map,
            },
            other => Minimized::Inconsistent {
                adapter: trial.adapter,
                map,
                inconsistency: Inconsistency::Verdict(other),
            },
        }
    }

    /// The least memory count of an exact reset adapter: a census of the
    /// reset tables below a validated witness. `cap` bounds the trees of
    /// [`synthesize`], the tree nodes of [`contract`] and the validations of
    /// the census; the tests use 2^17.
    ///
    /// 1. Witness: [`synthesize`] with `cap`. An outcome other than `Exact`
    ///    gives [`Least::Synthesis`]. The fold, its quotient by [`minimize`],
    ///    and the contraction of [`contract`], when it applies, are
    ///    validated witnesses. The smallest one, the first in this order on
    ///    a tie, has `upper` memories.
    /// 2. Census: for k = 1, 2, ... below `upper`, the reset tables with k
    ///    memories (`init` 0, each `next` 0) in index order. The choose
    ///    encodings are the low digits in base `encodings`, entry 0 first,
    ///    and the Observe then the Receipt entries are the high digits in
    ///    base k, entry 0 first. `NonExact` and `Defect::Enabling` refute a
    ///    table. `Exact` stops the census with [`Source::Census`], and
    ///    `Exhausted` stops it with [`Stop::Exhausted`]. After `cap`
    ///    validations, a further table gives [`Least::Bounded`] with
    ///    [`Stop::Cap`].
    /// 3. If no table below `upper` is exact, the witness is the minimum.
    ///    Each level gives one [`Census`] entry, a count that a checker can
    ///    reproduce in the same order.
    ///
    /// Trust basis of each outcome:
    ///
    /// - `Exact`, the witness: `validate_sound` on `adapter`.
    /// - `Exact`, the negative below `memories`: `validate_complete` on each
    ///   table of the census, and the loop, which visits every reset table
    ///   with 1 to `memories - 1` memories. Each table passes the static
    ///   checks, so none gives `Receptive` and `LanguagesEqual`. Through the
    ///   necessity direction of Theorem V, none is exact for a common
    ///   monitor under which both sides are well formed, over a nonempty
    ///   alphabet. No cutoff, no unrolling and no fold soundness enter: the
    ///   census reads tables, not trees.
    /// - `Bounded`: the same below `lower`. Nothing is stated at `lower` or
    ///   above.
    /// - `Synthesis`: the trust basis of that outcome of [`synthesize`].
    /// - `Inconsistent`: none; it is never a decision.
    ///
    /// The minimum is a statement within the reset law. A separated set of
    /// [`contract`] cannot exceed a validated witness; if it does, the
    /// result is `Inconsistent` at [`Stage::Contraction`].
    pub fn least(instance: &Instance, cap: usize) -> Least {
        let alphabet = &instance.alphabet;
        let (fold, reset) = match synthesize(instance, cap) {
            Synthesis::Exact { adapter, reset, .. } => (adapter, reset),
            other => return Least::Synthesis(other),
        };
        let mut trial = instance.clone();
        trial.adapter = fold.clone();
        let mut best = (fold, Source::Fold);
        match minimize(&trial) {
            Minimized::Exact { adapter, .. } => {
                if adapter.memories < best.0.memories {
                    best = (adapter, Source::Quotient);
                }
            }
            Minimized::Unexact(verdict) => {
                return Least::Inconsistent {
                    stage: Stage::Quotient,
                    inconsistency: Inconsistency::Verdict(verdict),
                };
            }
            Minimized::Inconsistent { inconsistency, .. } => {
                return Least::Inconsistent {
                    stage: Stage::Quotient,
                    inconsistency,
                };
            }
        }
        let mut separation: Option<Separation> = None;
        match contract(instance, cap) {
            Contracted::Exact {
                adapter,
                separation: found,
                ..
            } => {
                if adapter.memories < best.0.memories {
                    best = (adapter, Source::Contraction);
                }
                separation = Some(found);
            }
            // A resource stop of `validate` is not a defect.
            Contracted::Unexact {
                verdict: Verdict::Exhausted { .. },
                ..
            } => {}
            Contracted::Unexact { verdict, .. } => {
                // Each exact adapter gives the forced profile, and the
                // contraction reproduces it, so the unrolling makes the
                // contraction exact, as the fold is.
                return Least::Inconsistent {
                    stage: Stage::Contraction,
                    inconsistency: Inconsistency::Verdict(verdict),
                };
            }
            Contracted::Inconsistent(inconsistency) => {
                return Least::Inconsistent {
                    stage: Stage::Contraction,
                    inconsistency,
                };
            }
            Contracted::Refused(_)
            | Contracted::Invalid(_)
            | Contracted::Outside(_)
            | Contracted::Resource(_) => {}
        }
        let upper = best.0.memories;
        let bounds = |memories: usize| {
            separation
                .as_ref()
                .is_some_and(|found| found.representatives.len() > memories)
        };
        if bounds(upper) {
            return Least::Inconsistent {
                stage: Stage::Contraction,
                inconsistency: Inconsistency::Certificate,
            };
        }
        let nodes = reset.nodes;
        let inner = match reset.depth {
            0 => 0,
            depth => layers(
                alphabet.deliveries.saturating_add(alphabet.receipts),
                depth - 1,
            ),
        };
        let s = arguments(alphabet);
        let cuts = alphabet.deliveries.saturating_add(alphabet.receipts);
        let choices = alphabet.encodings.min(PICKABLE);
        let mut census: Vec<Census> = Vec::new();
        let mut total: usize = 0;
        // `upper` is at most K, and `synthesize` checked the tables with K
        // memories against `fits`, so each smaller table fits.
        for memories in 1..upper {
            let tables = power(memories, memories.saturating_mul(cuts))
                .zip(power(choices, memories.saturating_mul(s)))
                .and_then(|(cut, code)| cut.checked_mul(code))
                .unwrap_or(usize::MAX);
            trial.adapter = Transducer {
                memories,
                init: vec![0; alphabet.initial_views],
                observe: vec![0; memories * alphabet.deliveries],
                choose: vec![
                    Pick {
                        encoding: 0,
                        next: 0,
                    };
                    memories * s
                ],
                receipt: vec![0; memories * alphabet.receipts],
            };
            let mut unreceptive: usize = 0;
            let mut table: usize = 0;
            loop {
                if total == cap {
                    let (map, tree) = unrolled(alphabet, &best.0, nodes, inner);
                    return Least::Bounded {
                        lower: memories,
                        upper,
                        adapter: best.0,
                        tree,
                        map,
                        source: best.1,
                        census,
                        stop: Stop::Cap {
                            memories,
                            tables,
                            cap,
                        },
                        reset,
                    };
                }
                total += 1;
                match validate(&trial) {
                    Verdict::Exact => {
                        // The separated set bounds every exact adapter.
                        if bounds(memories) {
                            return Least::Inconsistent {
                                stage: Stage::Contraction,
                                inconsistency: Inconsistency::Certificate,
                            };
                        }
                        let (map, tree) = unrolled(alphabet, &trial.adapter, nodes, inner);
                        return Least::Exact {
                            memories,
                            adapter: trial.adapter,
                            tree,
                            map,
                            source: Source::Census,
                            census,
                            separation: None,
                            reset,
                        };
                    }
                    Verdict::NonExact { .. } => {}
                    Verdict::Invalid(Defect::Enabling { .. }) => unreceptive += 1,
                    Verdict::Exhausted { anchor, visited } => {
                        let (map, tree) = unrolled(alphabet, &best.0, nodes, inner);
                        return Least::Bounded {
                            lower: memories,
                            upper,
                            adapter: best.0,
                            tree,
                            map,
                            source: best.1,
                            census,
                            stop: Stop::Exhausted {
                                memories,
                                table,
                                anchor,
                                visited,
                            },
                            reset,
                        };
                    }
                    other => {
                        return Least::Inconsistent {
                            stage: Stage::Census { memories, table },
                            inconsistency: Inconsistency::Verdict(other),
                        };
                    }
                }
                table += 1;
                let adapter = &mut trial.adapter;
                if !advance(&mut adapter.choose, choices)
                    && !advance_cuts(&mut adapter.observe, &mut adapter.receipt, memories)
                {
                    break;
                }
            }
            census.push(Census {
                memories,
                tables: table,
                unreceptive,
            });
        }
        let separation = separation.filter(|found| found.representatives.len() == upper);
        let (map, tree) = unrolled(alphabet, &best.0, nodes, inner);
        Least::Exact {
            memories: upper,
            adapter: best.0,
            tree,
            map,
            source: best.1,
            census,
            separation,
            reset,
        }
    }

    /// The ordered contraction at a complete forced
    /// horizon, as a reset table with its separated set. The horizon is the
    /// L of the gate. `cap` bounds the tree nodes. The supplied
    /// `instance.adapter` is never read.
    ///
    /// 1. Tables, gate and size as in steps 1 to 3 of [`synthesize`]. More
    ///    than `cap` tree nodes, or more than 2^16, give
    ///    [`Resource::Nodes`]; more than [`MAX_TABLE`] entries of the
    ///    forced table give [`Resource::Tables`].
    /// 2. Forced profile (`forced`): each choose entry of each tree node
    ///    needs exactly one encoding that is not refused, else
    ///    [`Contracted::Refused`] at the first entry in order.
    /// 3. Contraction: nodes in index order (length, then cut order). A node
    ///    with the rows of an earlier representative on each common suffix
    ///    within depth L maps to the first such representative; else it is a
    ///    representative. A representative above depth L moves on cut x to
    ///    the class of its child; at depth L it keeps its memory.
    /// 4. Certificates: the contraction gives the forced row at the memory
    ///    of each node, and each pair of representatives has an experiment
    ///    with different forced encodings, the shortest suffix and then the
    ///    first argument. A failure gives [`Contracted::Inconsistent`].
    /// 5. [`validate`] on the contraction.
    ///
    /// Trust basis: the witness of `Exact` rests on `validate`, through
    /// `validate_sound`. Its separated set is the certificate
    /// Theorem 3 and of `Minerva.Transition.Adapter.SeparatedSet.card_le` at
    /// the generic model, with the forcing lemmas `confined_of_marked` and
    /// `confined_of_open`: no exact adapter with well-formed sides has fewer
    /// memories than `separation` has representatives, over a nonempty
    /// alphabet. The driver does not invoke these theorems, and the Rust
    /// extraction of the refusals in `forced` is not proved. The bound
    /// holds within the reset law, and for every adapter when the anchors
    /// share one initial view. No outcome is a negative answer.
    pub fn contract(instance: &Instance, cap: usize) -> Contracted {
        let alphabet = &instance.alphabet;
        if let Err(resource) = fits(alphabet, 1) {
            return Contracted::Resource(resource);
        }
        // `fits` bounds the product.
        let s = alphabet.views * alphabet.privates;
        let mut trial = instance.clone();
        trial.adapter = tree(alphabet, 1, 0, s);
        if let Err(defect) = check_tables(&trial) {
            return Contracted::Invalid(defect);
        }
        let plant = &instance.candidate;
        if let Some(row) = cut_on_cycle(plant) {
            return Contracted::Outside(Gate::Cycle { row });
        }
        let depth = depth(plant);
        let cuts = alphabet.deliveries.saturating_add(alphabet.receipts);
        let nodes = layers(cuts, depth);
        if nodes > cap || nodes > NODE_IDS {
            return Contracted::Resource(Resource::Nodes { nodes, cap });
        }
        if let Err(resource) = fits(alphabet, nodes) {
            return Contracted::Resource(resource);
        }
        let inner = match depth {
            0 => 0,
            _ => layers(cuts, depth - 1),
        };
        let entries = nodes
            .checked_mul(s)
            .and_then(|entries| entries.checked_mul(alphabet.encodings.min(PICKABLE)));
        match entries {
            Some(entries) if entries <= MAX_TABLE => {}
            other => {
                return Contracted::Resource(Resource::Tables {
                    entries: other.unwrap_or(usize::MAX),
                });
            }
        }
        let profile = match forced(instance, nodes, inner) {
            Ok(profile) => profile,
            Err(Ok(refusal)) => return Contracted::Refused(refusal),
            Err(Err(inconsistency)) => return Contracted::Inconsistent(inconsistency),
        };
        let mut level: Vec<u32> = vec![0; nodes];
        for node in 0..inner {
            for cut in 0..cuts {
                level[node * cuts + 1 + cut] = level[node] + 1;
            }
        }
        let row = |node: usize| row_of(&profile, s, node);
        let child = |node: usize, cut: usize| node * cuts + 1 + cut;
        let mut representatives: Vec<usize> = Vec::new();
        // `nodes <= NODE_IDS`, so each class id fits in a `u16`.
        let mut class: Vec<u16> = vec![0; nodes];
        for node in 0..nodes {
            let found = representatives.iter().position(|&r| {
                let h = depth - level[r].max(level[node]);
                similar(&profile, s, cuts, r, node, h)
            });
            class[node] = match found {
                Some(rank) => rank as u16,
                None => {
                    representatives.push(node);
                    (representatives.len() - 1) as u16
                }
            };
        }
        let memories = representatives.len();
        let mut observe: Vec<u16> = Vec::new();
        let mut receipt: Vec<u16> = Vec::new();
        let mut choose: Vec<Pick> = Vec::new();
        for (memory, &r) in representatives.iter().enumerate() {
            let next = |cut: usize| {
                if r < inner {
                    class[child(r, cut)]
                } else {
                    memory as u16
                }
            };
            observe.extend((0..alphabet.deliveries).map(next));
            receipt.extend((0..alphabet.receipts).map(|x| next(alphabet.deliveries + x)));
            choose.extend(row(r).iter().map(|&encoding| Pick { encoding, next: 0 }));
        }
        let adapter = Transducer {
            memories,
            init: vec![0; alphabet.initial_views],
            observe,
            choose,
            receipt,
        };
        let (map, _) = unrolled(alphabet, &adapter, nodes, inner);
        let reproduces = (0..nodes).all(|node| {
            let memory = usize::from(map[node]);
            (0..s).all(|e| adapter.choose[memory * s + e].encoding == row(node)[e])
        });
        if !reproduces {
            return Contracted::Inconsistent(Inconsistency::Certificate);
        }
        let mut experiments: Vec<Experiment> = Vec::new();
        for i in 0..memories {
            for j in i + 1..memories {
                let (first, second) = (representatives[i], representatives[j]);
                let h = depth - level[first].max(level[second]);
                // Breadth-first over the common suffixes: the shortest, then
                // the first in cut order.
                let mut queue: Vec<(usize, usize, Vec<u16>)> = vec![(first, second, Vec::new())];
                let mut head = 0;
                let mut found: Option<Experiment> = None;
                while head < queue.len() && found.is_none() {
                    let (one, other, suffix) = queue[head].clone();
                    head += 1;
                    if let Some(argument) = (0..s).find(|&e| row(one)[e] != row(other)[e]) {
                        found = Some(Experiment {
                            first,
                            second,
                            suffix,
                            argument,
                            encodings: [row(one)[argument], row(other)[argument]],
                        });
                    } else if (suffix.len() as u32) < h {
                        for cut in 0..cuts {
                            let mut longer = suffix.clone();
                            longer.push(cut as u16);
                            queue.push((child(one, cut), child(other, cut), longer));
                        }
                    }
                }
                match found {
                    Some(experiment) => experiments.push(experiment),
                    None => return Contracted::Inconsistent(Inconsistency::Certificate),
                }
            }
        }
        let separation = Separation {
            representatives,
            experiments,
        };
        if !check_separation(&profile, s, cuts, depth, &level, &separation) {
            return Contracted::Inconsistent(Inconsistency::Certificate);
        }
        trial.adapter = adapter;
        match validate(&trial) {
            Verdict::Exact => Contracted::Exact {
                adapter: trial.adapter,
                map,
                profile,
                separation,
            },
            verdict @ (Verdict::NonExact { .. }
            | Verdict::Exhausted { .. }
            | Verdict::Invalid(Defect::Enabling { .. })
            | Verdict::Invalid(Defect::Envelope { .. })) => Contracted::Unexact {
                adapter: trial.adapter,
                verdict,
            },
            other => Contracted::Inconsistent(Inconsistency::Verdict(other)),
        }
    }

    /// Step 6: `trial.adapter` is the adapter for which [`validate`] gave
    /// `Exact`, and `raw` is tree `index`.
    fn witness(
        mut trial: Instance,
        raw: &Transducer,
        inner: usize,
        index: usize,
        reset: Reset,
    ) -> Synthesis {
        let Some((folded, map)) = certified_fold(&trial.alphabet, raw, inner) else {
            return Synthesis::Inconsistent {
                tree: index,
                inconsistency: Inconsistency::Certificate,
            };
        };
        if folded != trial.adapter {
            trial.adapter = folded;
            let verdict = validate(&trial);
            if verdict != Verdict::Exact {
                return Synthesis::Inconsistent {
                    tree: index,
                    inconsistency: Inconsistency::Verdict(verdict),
                };
            }
        }
        Synthesis::Exact {
            tree: index,
            adapter: trial.adapter,
            map,
            reset,
        }
    }

    /// The size check of the four tables of a transducer with `nodes`
    /// memories: `initial_views` entries in `init`, and per memory
    /// `deliveries`, `views * privates`, and `receipts` entries. More than
    /// [`MAX_TABLE`] entries give [`Resource::Tables`].
    fn fits(alphabet: &Alphabet, nodes: usize) -> Result<(), Resource> {
        let entries = alphabet
            .views
            .checked_mul(alphabet.privates)
            .and_then(|choose| choose.checked_add(alphabet.deliveries))
            .and_then(|memory| memory.checked_add(alphabet.receipts))
            .and_then(|memory| memory.checked_mul(nodes))
            .and_then(|tables| tables.checked_add(alphabet.initial_views));
        match entries {
            Some(entries) if entries <= MAX_TABLE => Ok(()),
            other => Err(Resource::Tables {
                entries: other.unwrap_or(usize::MAX),
            }),
        }
    }

    /// The tree with `nodes` memories in breadth-first order, each encoding
    /// 0. The first `inner` nodes lie above depth L: cut `x` moves such a
    /// node `n` to `n * d + 1 + x`, and each other node keeps its memory.
    /// With `nodes = 1` and `inner = 0` it is the root-only adapter.
    fn tree(alphabet: &Alphabet, nodes: usize, inner: usize, entries: usize) -> Transducer {
        let cuts = alphabet.deliveries.saturating_add(alphabet.receipts);
        // With `inner > 0`, `nodes = 1 + cuts * inner <= NODE_IDS`, so each
        // child is below `nodes` and fits in a `u16`.
        let child = |node: usize, cut: usize| -> u16 {
            let next: usize = if node < inner {
                node * cuts + 1 + cut
            } else {
                node
            };
            next as u16
        };
        let mut observe: Vec<u16> = Vec::new();
        let mut receipt: Vec<u16> = Vec::new();
        for node in 0..nodes {
            for delivery in 0..alphabet.deliveries {
                observe.push(child(node, delivery));
            }
            for index in 0..alphabet.receipts {
                receipt.push(child(node, alphabet.deliveries.saturating_add(index)));
            }
        }
        Transducer {
            memories: nodes,
            init: vec![0; alphabet.initial_views],
            observe,
            choose: vec![
                Pick {
                    encoding: 0,
                    next: 0,
                };
                entries
            ],
            receipt,
        }
    }

    /// The next tree in index order: a base-`choices` increment of the
    /// encodings, entry 0 least significant. After the last tree it returns
    /// `false`, and each encoding is 0 again.
    fn advance(choose: &mut [Pick], choices: usize) -> bool {
        for pick in choose.iter_mut() {
            if usize::from(pick.encoding) + 1 < choices {
                pick.encoding += 1;
                return true;
            }
            pick.encoding = 0;
        }
        false
    }

    /// `base^exponent`, or `None` on overflow.
    fn power(base: usize, exponent: usize) -> Option<usize> {
        match base {
            0 => Some(usize::from(exponent == 0)),
            1 => Some(1),
            _ => u32::try_from(exponent)
                .ok()
                .and_then(|exponent| base.checked_pow(exponent)),
        }
    }

    /// `cuts^0 + ... + cuts^depth`, saturating at `usize::MAX`.
    fn layers(cuts: usize, depth: u32) -> usize {
        let mut total: usize = 1;
        let mut layer: usize = 1;
        for _ in 0..depth {
            layer = layer.saturating_mul(cuts);
            total = total.saturating_add(layer);
        }
        total
    }

    /// `s = views * privates`: the choose entries of one memory, saturating
    /// at `usize::MAX`.
    fn arguments(alphabet: &Alphabet) -> usize {
        alphabet.views.saturating_mul(alphabet.privates)
    }

    /// B_leaf for depth L: `d^0 + ... + d^(L-1) + min(d^L, a^s - 1)` for
    /// L >= 1 with `a` the encodings that a [`Pick`] can name, and 1 for
    /// L = 0. It saturates at `usize::MAX`. At least one internal node
    /// carries a row, so at most `a^s - 1` rows need a representative.
    fn leaf_bound(alphabet: &Alphabet, depth: u32) -> usize {
        if depth == 0 {
            return 1;
        }
        let cuts = alphabet.deliveries.saturating_add(alphabet.receipts);
        let inner = layers(cuts, depth - 1);
        let leaves = power(cuts, depth as usize).unwrap_or(usize::MAX);
        let rows = power(alphabet.encodings.min(PICKABLE), arguments(alphabet))
            .unwrap_or(usize::MAX)
            .saturating_sub(1);
        inner.saturating_add(leaves.min(rows))
    }

    /// The fold of `tree` and its map, when the map passes the certificate
    /// [`check_fold`].
    fn certified_fold(
        alphabet: &Alphabet,
        tree: &Transducer,
        inner: usize,
    ) -> Option<(Transducer, Vec<u16>)> {
        let (folded, map) = fold(alphabet, tree, inner);
        check_fold(alphabet, tree, inner, &folded, &map).then_some((folded, map))
    }

    /// The leaf fold of a tree whose first `inner` nodes are internal, and
    /// the map from tree nodes to its memories. Each internal node keeps its
    /// id. Each leaf goes to the lowest internal node with an equal output
    /// row, else to the representative of its row; the representatives take
    /// the ids after the internal nodes in leaf order. A representative has
    /// the row of its first leaf and keeps its memory on each cut. With
    /// `inner = 0` (L = 0), the fold is the tree.
    fn fold(alphabet: &Alphabet, tree: &Transducer, inner: usize) -> (Transducer, Vec<u16>) {
        let nodes = tree.memories;
        // A tree has at most `NODE_IDS` nodes, so each id fits in a `u16`.
        let id = |node: usize| node as u16;
        if inner == 0 {
            return (tree.clone(), (0..nodes).map(id).collect());
        }
        let s = arguments(alphabet);
        let (deliveries, receipts) = (alphabet.deliveries, alphabet.receipts);
        let same = |one: usize, other: usize| {
            (0..s).all(|e| tree.choose[one * s + e].encoding == tree.choose[other * s + e].encoding)
        };
        let mut map: Vec<u16> = (0..inner).map(id).collect();
        // The first leaf of each representative.
        let mut firsts: Vec<usize> = Vec::new();
        for leaf in inner..nodes {
            let target = match (0..inner).find(|&node| same(node, leaf)) {
                Some(node) => node,
                None => match firsts.iter().position(|&first| same(first, leaf)) {
                    Some(rank) => inner + rank,
                    None => {
                        firsts.push(leaf);
                        inner + firsts.len() - 1
                    }
                },
            };
            map.push(id(target));
        }
        let to = |node: u16| map[usize::from(node)];
        let memories = inner + firsts.len();
        let mut observe: Vec<u16> = Vec::new();
        let mut receipt: Vec<u16> = Vec::new();
        let mut choose: Vec<Pick> = Vec::new();
        for memory in 0..memories {
            let source = if memory < inner {
                memory
            } else {
                firsts[memory - inner]
            };
            for delivery in 0..deliveries {
                observe.push(if memory < inner {
                    to(tree.observe[source * deliveries + delivery])
                } else {
                    id(memory)
                });
            }
            for index in 0..receipts {
                receipt.push(if memory < inner {
                    to(tree.receipt[source * receipts + index])
                } else {
                    id(memory)
                });
            }
            for e in 0..s {
                let pick = tree.choose[source * s + e];
                choose.push(Pick {
                    encoding: pick.encoding,
                    next: to(pick.next),
                });
            }
        }
        let init = tree.init.iter().map(|&node| to(node)).collect();
        (
            Transducer {
                memories,
                init,
                observe,
                choose,
                receipt,
            },
            map,
        )
    }

    /// The certificate of a fold: the hypotheses T4 on `map`. Both
    /// adapters pass the table checks of [`validate`], `map` sends each tree
    /// node to a memory of `folded` and `init` to `init`, each node and its
    /// image have equal encodings and mapped `next` entries, and each
    /// internal node and its image have mapped Observe and Receipt entries.
    /// The Observe and Receipt entries of a leaf are free: no run makes a cut
    /// at a leaf.
    fn check_fold(
        alphabet: &Alphabet,
        tree: &Transducer,
        inner: usize,
        folded: &Transducer,
        map: &[u16],
    ) -> bool {
        let s = arguments(alphabet);
        let (deliveries, receipts) = (alphabet.deliveries, alphabet.receipts);
        let to = |node: u16| map.get(usize::from(node)).copied();
        let keeps = |node: usize, image: usize| {
            (0..s).all(|e| {
                let (pick, picked) = (tree.choose[node * s + e], folded.choose[image * s + e]);
                pick.encoding == picked.encoding && to(pick.next) == Some(picked.next)
            })
        };
        let cuts = |node: usize, image: usize| {
            (0..deliveries).all(|delivery| {
                to(tree.observe[node * deliveries + delivery])
                    == Some(folded.observe[image * deliveries + delivery])
            }) && (0..receipts).all(|index| {
                to(tree.receipt[node * receipts + index])
                    == Some(folded.receipt[image * receipts + index])
            })
        };
        check_transducer(alphabet, tree).is_ok()
            && check_transducer(alphabet, folded).is_ok()
            && map.len() == tree.memories
            && inner <= tree.memories
            && map
                .iter()
                .all(|&image| usize::from(image) < folded.memories)
            && tree
                .init
                .iter()
                .zip(&folded.init)
                .all(|(&node, &image)| to(node) == Some(image))
            && (0..tree.memories).all(|node| keeps(node, usize::from(map[node])))
            && (0..inner).all(|node| cuts(node, usize::from(map[node])))
    }

    /// Class ids by first occurrence: equal keys share an id, and the ids
    /// follow the first key of each class.
    fn number<K: PartialEq>(keys: &[K]) -> Vec<u16> {
        let mut firsts: Vec<&K> = Vec::new();
        let mut ids: Vec<u16> = Vec::new();
        for key in keys {
            let id = match firsts.iter().position(|first| *first == key) {
                Some(id) => id,
                None => {
                    firsts.push(key);
                    firsts.len() - 1
                }
            };
            // At most `MAX_STATES` memories after `validate`.
            ids.push(id as u16);
        }
        ids
    }

    /// The class count of a map from [`number`].
    fn classes(map: &[u16]) -> usize {
        map.iter()
            .map(|&class| usize::from(class) + 1)
            .max()
            .unwrap_or(0)
    }

    /// Moore refinement: the coarsest output-respecting right congruence of
    /// `adapter` over the cut alphabet, as a map to class ids by first
    /// member. The signature of a memory holds its block and the blocks of
    /// each Observe, Receipt and Choose successor. It holds the old block, so
    /// each pass refines the partition, and a pass that keeps the block count
    /// keeps the partition.
    fn congruence(alphabet: &Alphabet, adapter: &Transducer) -> Vec<u16> {
        let memories = adapter.memories;
        let s = arguments(alphabet);
        let (deliveries, receipts) = (alphabet.deliveries, alphabet.receipts);
        let rows: Vec<Vec<u16>> = (0..memories)
            .map(|memory| {
                (0..s)
                    .map(|e| adapter.choose[memory * s + e].encoding)
                    .collect()
            })
            .collect();
        let mut block = number(&rows);
        loop {
            let of = |memory: u16| block[usize::from(memory)];
            let signatures: Vec<Vec<u16>> = (0..memories)
                .map(|memory| {
                    let mut signature = vec![block[memory]];
                    signature.extend(
                        (0..deliveries).map(|x| of(adapter.observe[memory * deliveries + x])),
                    );
                    signature
                        .extend((0..receipts).map(|r| of(adapter.receipt[memory * receipts + r])));
                    signature.extend((0..s).map(|e| of(adapter.choose[memory * s + e].next)));
                    signature
                })
                .collect();
            let next = number(&signatures);
            if classes(&next) == classes(&block) {
                return next;
            }
            block = next;
        }
    }

    /// The quotient of `adapter` by the kernel of `map`, whose class ids
    /// follow the first member: each class reads its least member, and each
    /// memory entry goes through `map`.
    fn quotient(alphabet: &Alphabet, adapter: &Transducer, map: &[u16]) -> Transducer {
        let s = arguments(alphabet);
        let (deliveries, receipts) = (alphabet.deliveries, alphabet.receipts);
        let to = |memory: u16| map[usize::from(memory)];
        let mut least: Vec<usize> = Vec::new();
        for (memory, &class) in map.iter().enumerate() {
            if usize::from(class) == least.len() {
                least.push(memory);
            }
        }
        let mut observe: Vec<u16> = Vec::new();
        let mut receipt: Vec<u16> = Vec::new();
        let mut choose: Vec<Pick> = Vec::new();
        for &memory in &least {
            observe.extend((0..deliveries).map(|x| to(adapter.observe[memory * deliveries + x])));
            receipt.extend((0..receipts).map(|r| to(adapter.receipt[memory * receipts + r])));
            choose.extend((0..s).map(|e| {
                let pick = adapter.choose[memory * s + e];
                Pick {
                    encoding: pick.encoding,
                    next: to(pick.next),
                }
            }));
        }
        Transducer {
            memories: least.len(),
            init: adapter.init.iter().map(|&memory| to(memory)).collect(),
            observe,
            choose,
            receipt,
        }
    }

    /// The certificate of a quotient: `image` passes the table checks of
    /// [`validate`], `map` sends the memories of `adapter` onto the memories
    /// of `image`, `init` to `init`, and each entry of each memory to the
    /// entry of its class: equal encodings, and mapped memories.
    fn check_quotient(
        alphabet: &Alphabet,
        adapter: &Transducer,
        map: &[u16],
        image: &Transducer,
    ) -> bool {
        let s = arguments(alphabet);
        let (deliveries, receipts) = (alphabet.deliveries, alphabet.receipts);
        let to = |memory: u16| map.get(usize::from(memory)).copied();
        let keeps = |memory: usize, class: usize| {
            (0..deliveries).all(|x| {
                to(adapter.observe[memory * deliveries + x])
                    == Some(image.observe[class * deliveries + x])
            }) && (0..receipts).all(|r| {
                to(adapter.receipt[memory * receipts + r])
                    == Some(image.receipt[class * receipts + r])
            }) && (0..s).all(|e| {
                let (pick, picked) = (adapter.choose[memory * s + e], image.choose[class * s + e]);
                pick.encoding == picked.encoding && to(pick.next) == Some(picked.next)
            })
        };
        check_transducer(alphabet, image).is_ok()
            && map.len() == adapter.memories
            && map.iter().all(|&class| usize::from(class) < image.memories)
            && (0..image.memories).all(|class| map.iter().any(|&c| usize::from(c) == class))
            && adapter
                .init
                .iter()
                .zip(&image.init)
                .all(|(&memory, &class)| to(memory) == Some(class))
            && (0..adapter.memories).all(|memory| keeps(memory, usize::from(map[memory])))
    }

    fn is_cut(kind: &Kind) -> bool {
        matches!(kind, Kind::Observe { .. } | Kind::Receipt { .. })
    }

    /// The target of a row that is not a Choose row.
    fn step_target(kind: &Kind) -> Option<usize> {
        match kind {
            Kind::Letter { target, .. }
            | Kind::Silent { target }
            | Kind::Observe { target, .. }
            | Kind::Receipt { target, .. } => Some(usize::from(*target)),
            Kind::Choose { .. } => None,
        }
    }
    /// Per state, the states that it reaches along rows without a Choose row,
    /// itself included. The static checks give `states <= MAX_STATES` and
    /// sources and targets in range.
    fn reach(plant: &Plant) -> Vec<u64> {
        let mut reach: Vec<u64> = (0..plant.states).map(|state| 1u64 << state).collect();
        for row in &plant.rows {
            if let Some(target) = step_target(&row.kind) {
                reach[usize::from(row.source)] |= 1u64 << target;
            }
        }
        for middle in 0..plant.states {
            for state in 0..plant.states {
                if reach[state] & (1u64 << middle) != 0 {
                    reach[state] |= reach[middle];
                }
            }
        }
        reach
    }

    /// The gate: the first Observe or Receipt row whose target reaches its
    /// source along rows without a Choose row.
    fn cut_on_cycle(plant: &Plant) -> Option<usize> {
        let reach = reach(plant);
        plant
            .rows
            .iter()
            .position(|row| match step_target(&row.kind) {
                Some(target) if is_cut(&row.kind) => reach[target] & (1u64 << row.source) != 0,
                _ => false,
            })
    }

    /// L. `longest[s]` is the most Observe and Receipt rows on a path from
    /// `s` without a Choose row. After the gate, no cycle of these rows has a
    /// cut, so a longest path is simple: it has fewer than `states` rows, and
    /// the relaxation is stable after at most `states` passes.
    fn depth(plant: &Plant) -> u32 {
        let mut longest: Vec<u32> = vec![0; plant.states];
        let mut changed = true;
        let mut passes: usize = 0;
        while changed && passes <= plant.states {
            changed = false;
            for row in &plant.rows {
                if let Some(target) = step_target(&row.kind) {
                    let through = longest[target].saturating_add(u32::from(is_cut(&row.kind)));
                    let source = usize::from(row.source);
                    if through > longest[source] {
                        longest[source] = through;
                        changed = true;
                    }
                }
            }
            passes += 1;
        }
        longest.into_iter().max().unwrap_or(0)
    }

    /// The next cut table in index order: a base-`memories` increment of the
    /// Observe entries, then of the Receipt entries, entry 0 least
    /// significant. After the last table it returns `false`, and each entry
    /// is 0 again.
    fn advance_cuts(observe: &mut [u16], receipt: &mut [u16], memories: usize) -> bool {
        for entry in observe.iter_mut().chain(receipt.iter_mut()) {
            if usize::from(*entry) + 1 < memories {
                *entry += 1;
                return true;
            }
            *entry = 0;
        }
        false
    }

    /// The memory of the reset table `adapter` after the cut word of each of
    /// the `nodes` tree nodes, from memory 0, and the index of the tree with
    /// the encodings of `adapter` at those memories (saturating at
    /// `usize::MAX`). The first `inner` nodes lie above depth L.
    fn unrolled(
        alphabet: &Alphabet,
        adapter: &Transducer,
        nodes: usize,
        inner: usize,
    ) -> (Vec<u16>, usize) {
        let cuts = alphabet.deliveries + alphabet.receipts;
        let s = arguments(alphabet);
        let mut map: Vec<u16> = vec![0; nodes];
        for node in 0..inner {
            let memory = usize::from(map[node]);
            for cut in 0..cuts {
                map[node * cuts + 1 + cut] = if cut < alphabet.deliveries {
                    adapter.observe[memory * alphabet.deliveries + cut]
                } else {
                    adapter.receipt[memory * alphabet.receipts + cut - alphabet.deliveries]
                };
            }
        }
        let choices = alphabet.encodings.min(PICKABLE);
        let mut tree: Option<usize> = Some(0);
        let mut weight: Option<usize> = Some(1);
        for entry in 0..nodes * s {
            let memory = usize::from(map[entry / s]);
            let digit = usize::from(adapter.choose[memory * s + entry % s].encoding);
            tree = tree.and_then(|tree| {
                weight
                    .and_then(|weight| weight.checked_mul(digit))
                    .and_then(|term| tree.checked_add(term))
            });
            weight = weight.and_then(|weight| weight.checked_mul(choices));
        }
        (map, tree.unwrap_or(usize::MAX))
    }

    /// The states that Silent rows reach from `state`, itself included. The
    /// static checks give `states <= MAX_STATES`.
    fn silent_closure(plant: &Plant, state: usize) -> u64 {
        let mut set: u64 = 1u64 << state;
        let mut changed = true;
        while changed {
            changed = false;
            for row in &plant.rows {
                if let Kind::Silent { target } = row.kind
                    && set & (1u64 << row.source) != 0
                    && set & (1u64 << target) == 0
                {
                    set |= 1u64 << target;
                    changed = true;
                }
            }
        }
        set
    }

    /// The marks of the terminal states in `set`, as bits, and the letters of
    /// the Letter rows from the states in `set`. A state has a mark exactly
    /// when it has no row.
    fn outcomes(plant: &Plant, set: u64) -> (u8, Vec<u16>) {
        let mut marks: u8 = 0;
        for state in 0..plant.states {
            if set & (1u64 << state) != 0
                && let Some(mark) = plant.endpoint[state]
            {
                marks |= 1u8 << (mark as u8);
            }
        }
        let mut letters: Vec<u16> = Vec::new();
        for row in &plant.rows {
            if let Kind::Letter { letter, .. } = row.kind
                && set & (1u64 << row.source) != 0
                && !letters.contains(&letter)
            {
                letters.push(letter);
            }
        }
        (marks, letters)
    }

    /// The forced encoding of each choose entry of the tree, or the first
    /// refusal in entry order. An encoding `u` of an entry is refused when a
    /// path of C from an anchor, with Silent, Observe and Receipt rows only,
    /// spells the cut word of the node and reaches a Choose row on the view
    /// and private value of the entry, and the Silent closure of the target
    /// of `u` holds a terminal state with a mark, or a Letter row with a
    /// letter, that the Silent closure of the H anchor does not hold. Such a
    /// path reads T only through Observe and Receipt from the initial
    /// memory, so each exact adapter with well-formed sides refuses `u`
    /// there: `Minerva.Transition.Adapter.confined_of_marked` with the empty
    /// word and `confined_of_open` with one letter. This extraction is not
    /// proved. A cut at depth L contradicts the gate and gives
    /// `Inconsistency::Certificate`.
    fn forced(
        instance: &Instance,
        nodes: usize,
        inner: usize,
    ) -> Result<Vec<u16>, Result<Refusal, Inconsistency>> {
        let alphabet = &instance.alphabet;
        let plant = &instance.candidate;
        let s = arguments(alphabet);
        let cuts = alphabet.deliveries + alphabet.receipts;
        let encodings = alphabet.encodings.min(PICKABLE);
        let mut read: Vec<bool> = vec![false; nodes * s];
        let mut allowed: Vec<bool> = vec![true; nodes * s * encodings];
        for anchor in &instance.anchors {
            let h = silent_closure(&instance.canonical, usize::from(anchor.canonical));
            let (marks, letters) = outcomes(&instance.canonical, h);
            // Per tree node, the states of C that a path reaches.
            let mut seen: Vec<u64> = vec![0; nodes];
            let mut queue: Vec<(usize, usize)> = vec![(usize::from(anchor.candidate), 0)];
            seen[0] = 1u64 << anchor.candidate;
            let mut head = 0;
            while head < queue.len() {
                let (state, node) = queue[head];
                head += 1;
                for row in plant
                    .rows
                    .iter()
                    .filter(|row| usize::from(row.source) == state)
                {
                    let step = match &row.kind {
                        Kind::Silent { target } => Some((usize::from(*target), node)),
                        Kind::Observe { delivery, target } => Some((
                            usize::from(*target),
                            node * cuts + 1 + usize::from(*delivery),
                        )),
                        Kind::Receipt { receipt, target } => Some((
                            usize::from(*target),
                            node * cuts + 1 + alphabet.deliveries + usize::from(*receipt),
                        )),
                        Kind::Letter { .. } => None,
                        Kind::Choose {
                            view,
                            private,
                            targets,
                        } => {
                            let entry = node * s
                                + usize::from(*view) * alphabet.privates
                                + usize::from(*private);
                            read[entry] = true;
                            for (u, &target) in targets.iter().enumerate().take(encodings) {
                                let after = silent_closure(plant, usize::from(target));
                                let (found, shown) = outcomes(plant, after);
                                if found & !marks != 0
                                    || shown.iter().any(|letter| !letters.contains(letter))
                                {
                                    allowed[entry * encodings + u] = false;
                                }
                            }
                            None
                        }
                    };
                    if let Some((target, next)) = step {
                        if is_cut(&row.kind) && node >= inner {
                            return Err(Err(Inconsistency::Certificate));
                        }
                        if seen[next] & (1u64 << target) == 0 {
                            seen[next] |= 1u64 << target;
                            queue.push((target, next));
                        }
                    }
                }
            }
        }
        let mut profile: Vec<u16> = Vec::new();
        for entry in 0..nodes * s {
            if !read[entry] {
                return Err(Ok(Refusal::Unread { entry }));
            }
            let row = &allowed[entry * encodings..(entry + 1) * encodings];
            match row.iter().filter(|&&open| open).count() {
                0 => return Err(Ok(Refusal::Conflict { entry })),
                1 => profile.extend(row.iter().position(|&open| open).map(|u| u as u16)),
                allowed => return Err(Ok(Refusal::Open { entry, allowed })),
            }
        }
        Ok(profile)
    }

    /// The forced row of tree node `node`.
    fn row_of(profile: &[u16], s: usize, node: usize) -> &[u16] {
        &profile[node * s..(node + 1) * s]
    }

    /// The forced rows at `one` and `other` are equal after each common
    /// suffix of at most `h` cuts.
    fn similar(profile: &[u16], s: usize, cuts: usize, one: usize, other: usize, h: u32) -> bool {
        row_of(profile, s, one) == row_of(profile, s, other)
            && (h == 0
                || (0..cuts).all(|cut| {
                    similar(
                        profile,
                        s,
                        cuts,
                        one * cuts + 1 + cut,
                        other * cuts + 1 + cut,
                        h - 1,
                    )
                }))
    }

    /// The certificate of a separated set over a forced profile: one
    /// experiment per pair of representatives, in pair order; each suffix
    /// stays within depth L from both nodes; and the forced encodings at the
    /// two endpoints are the recorded ones and differ.
    fn check_separation(
        profile: &[u16],
        s: usize,
        cuts: usize,
        depth: u32,
        level: &[u32],
        separation: &Separation,
    ) -> bool {
        let representatives = &separation.representatives;
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for i in 0..representatives.len() {
            for j in i + 1..representatives.len() {
                pairs.push((representatives[i], representatives[j]));
            }
        }
        let walk = |start: usize, suffix: &[u16]| -> Option<usize> {
            let mut node = start;
            for &cut in suffix {
                if level[node] >= depth || usize::from(cut) >= cuts {
                    return None;
                }
                node = node * cuts + 1 + usize::from(cut);
            }
            Some(node)
        };
        pairs.len() == separation.experiments.len()
            && pairs
                .iter()
                .zip(&separation.experiments)
                .all(|(&(first, second), experiment)| {
                    let at = |start: usize, encoding: u16| {
                        walk(start, &experiment.suffix)
                            .is_some_and(|node| profile[node * s + experiment.argument] == encoding)
                    };
                    experiment.first == first
                        && experiment.second == second
                        && experiment.argument < s
                        && experiment.encodings[0] != experiment.encodings[1]
                        && at(first, experiment.encodings[0])
                        && at(second, experiment.encodings[1])
                })
    }
}

#[cfg(test)]
mod tests {
    use super::reset::{
        Census, Contracted, Experiment, Gate, Least, MAX_TABLE, Minimized, Refusal, Reset,
        Resource, Search, Separation, Source, Stop, Synthesis, contract, least, minimize,
        synthesize,
    };
    use super::{
        Alphabet, Anchor, AnchorFault, Defect, EntryFault, Instance, Kind, Mark, Mismatch, Pick,
        Plant, Row, RowFault, Side, StateFault, Table, Transducer, Verdict, validate,
    };

    /// The package's private values are `0`, `1`, and this absent delivery.
    const ABSENT: u16 = 2;

    /// A budget above the visited pairs of every diagnostic.
    const BUDGET: usize = 4096;

    /// One encoder's outcome in a package operation table.
    #[derive(Clone, Copy, PartialEq)]
    enum Out {
        /// Emit the packet, then reach the named boundary state.
        Emit(&'static str, &'static str),
        End(Mark),
    }

    /// One owner residual: its private value and its outcome per encoder.
    struct Residual {
        z: u16,
        on: [Out; 2],
    }

    /// One boundary state of a package operation table.
    struct Op {
        name: &'static str,
        view: &'static str,
        rows: Vec<Residual>,
    }

    fn emit(packet: &'static str, next: &'static str) -> Out {
        Out::Emit(packet, next)
    }

    fn same(z: u16, out: Out) -> Residual {
        Residual { z, on: [out, out] }
    }

    fn split(z: u16, zero: Out, one: Out) -> Residual {
        Residual { z, on: [zero, one] }
    }

    fn op(name: &'static str, view: &'static str, rows: Vec<Residual>) -> Op {
        Op { name, view, rows }
    }

    fn position(ops: &[Op], name: &str) -> usize {
        ops.iter()
            .position(|op| op.name == name)
            .expect("named boundary state")
    }

    /// Interned names; `call:tick`, the only input, is letter 0.
    struct Names {
        letters: Vec<String>,
        views: Vec<&'static str>,
    }

    impl Names {
        fn new() -> Self {
            let mut names = Self {
                letters: Vec::new(),
                views: Vec::new(),
            };
            names.letter("call:tick");
            names
        }

        fn letter(&mut self, name: &str) -> u16 {
            match self.letters.iter().position(|known| known == name) {
                Some(id) => id as u16,
                None => {
                    self.letters.push(name.to_string());
                    (self.letters.len() - 1) as u16
                }
            }
        }

        fn view(&mut self, name: &'static str) -> u16 {
            match self.views.iter().position(|known| *known == name) {
                Some(id) => id as u16,
                None => {
                    self.views.push(name);
                    (self.views.len() - 1) as u16
                }
            }
        }

        fn id(&self, name: &str) -> u16 {
            self.letters
                .iter()
                .position(|known| known == name)
                .expect("interned letter") as u16
        }

        fn word(&self, letters: &[&str]) -> Vec<u16> {
            letters.iter().map(|name| self.id(name)).collect()
        }
    }

    #[derive(Default)]
    struct Draft {
        rows: Vec<Row>,
        endpoint: Vec<Option<Mark>>,
        rank: Vec<u32>,
    }

    impl Draft {
        fn state(&mut self, rank: u32, mark: Option<Mark>) -> u16 {
            self.endpoint.push(mark);
            self.rank.push(rank);
            (self.rank.len() - 1) as u16
        }

        fn row(&mut self, source: u16, kind: Kind) {
            self.rows.push(Row { source, kind });
        }

        fn plant(self) -> Plant {
            Plant {
                states: self.rank.len(),
                rows: self.rows,
                endpoint: self.endpoint,
                rank: self.rank,
            }
        }
    }

    /// The shared continuation of one outcome: `reader`, `event`, and `post`
    /// letters back to a boundary state, or a terminal state with its mark.
    fn outcome(
        draft: &mut Draft,
        names: &mut Names,
        ops: &[Op],
        built: &mut Vec<(Out, u16)>,
        out: Out,
    ) -> u16 {
        if let Some(&(_, state)) = built.iter().find(|(known, _)| *known == out) {
            return state;
        }
        let state = match out {
            Out::End(mark) => draft.state(0, Some(mark)),
            Out::Emit(packet, next) => {
                let boundary = position(ops, next) as u16;
                let start = draft.state(1, None);
                let letters = [
                    format!("reader:{packet}"),
                    format!("event:{packet}"),
                    format!("post:{}", ops[boundary as usize].view),
                ];
                let mut at = start;
                for (step, name) in letters.iter().enumerate() {
                    let target = if step == 2 {
                        boundary
                    } else {
                        draft.state(1, None)
                    };
                    let letter = names.letter(name);
                    draft.row(at, Kind::Letter { letter, target });
                    at = target;
                }
                start
            }
        };
        built.push((out, state));
        state
    }

    /// The package's operation expansion: per boundary state, the retained
    /// cuts `pre:<view>:ready`, `call:tick`, `sigma:step`; per residual,
    /// `publish:constant`, then the erased delivery and encoding as one Silent
    /// row on H (encoder 0, as the package compiles H) and one Choose row on
    /// C. Boundary states keep their table indices.
    fn expand(names: &mut Names, ops: &[Op], side: Side) -> Plant {
        let mut draft = Draft::default();
        for _ in ops {
            draft.state(3, None);
        }
        let mut built = Vec::new();
        for (boundary, op) in ops.iter().enumerate() {
            let view = names.view(op.view);
            let mut at = boundary as u16;
            for name in [
                format!("pre:{}:ready", op.view),
                "call:tick".to_string(),
                "sigma:step".to_string(),
            ] {
                let next = draft.state(3, None);
                let letter = names.letter(&name);
                draft.row(
                    at,
                    Kind::Letter {
                        letter,
                        target: next,
                    },
                );
                at = next;
            }
            for residual in &op.rows {
                let cut = draft.state(2, None);
                let letter = names.letter("publish:constant");
                draft.row(
                    at,
                    Kind::Letter {
                        letter,
                        target: cut,
                    },
                );
                let kind = match side {
                    Side::Canonical => Kind::Silent {
                        target: outcome(&mut draft, names, ops, &mut built, residual.on[0]),
                    },
                    Side::Candidate => {
                        let mut targets = Vec::new();
                        for out in residual.on {
                            targets.push(outcome(&mut draft, names, ops, &mut built, out));
                        }
                        Kind::Choose {
                            view,
                            private: residual.z,
                            targets,
                        }
                    }
                };
                draft.row(cut, kind);
            }
        }
        draft.plant()
    }

    /// A package instance: `U = {0, 1}`, `Z = {0, 1, absent}`, every initial
    /// memory zero, the initial view of an anchor its candidate state's view,
    /// and `pick(memory, view, z)` filling the choice table.
    fn package(
        h: &[Op],
        c: &[Op],
        anchors: &[(&str, &str)],
        memories: usize,
        pick: impl Fn(u16, &str, u16) -> (u16, u16),
    ) -> (Names, Instance) {
        let mut names = Names::new();
        let canonical = expand(&mut names, h, Side::Canonical);
        let candidate = expand(&mut names, c, Side::Candidate);
        let mut starts = Vec::new();
        for &(at_h, at_c) in anchors {
            let candidate = position(c, at_c);
            starts.push(Anchor {
                canonical: position(h, at_h) as u16,
                candidate: candidate as u16,
                initial_view: names.view(c[candidate].view),
            });
        }
        let views = names.views.len();
        let mut choose = Vec::new();
        for memory in 0..memories {
            for view in 0..views {
                for z in 0..3 {
                    let (encoding, next) = pick(memory as u16, names.views[view], z);
                    choose.push(Pick { encoding, next });
                }
            }
        }
        let instance = Instance {
            alphabet: Alphabet {
                letters: names.letters.len(),
                inputs: 1,
                encodings: 2,
                privates: 3,
                views,
                deliveries: 0,
                receipts: 0,
                initial_views: views,
            },
            canonical,
            candidate,
            anchors: starts,
            adapter: Transducer {
                memories,
                init: vec![0; views],
                observe: Vec::new(),
                choose,
                receipt: Vec::new(),
            },
            budget: BUDGET,
        };
        (names, instance)
    }

    fn constant(encoding: u16) -> impl Fn(u16, &str, u16) -> (u16, u16) {
        move |_, _, _| (encoding, 0)
    }

    /// One operation: the retained cuts up to the erased choice.
    fn operation(view: &str) -> Vec<String> {
        [
            format!("pre:{view}:ready"),
            "call:tick".to_string(),
            "sigma:step".to_string(),
            "publish:constant".to_string(),
        ]
        .to_vec()
    }

    fn word(names: &Names, letters: &[String]) -> Vec<u16> {
        let borrowed: Vec<&str> = letters.iter().map(String::as_str).collect();
        names.word(&borrowed)
    }

    fn non_exact(verdict: Verdict) -> (usize, Vec<u16>, Mismatch) {
        match verdict {
            Verdict::NonExact {
                anchor,
                word,
                mismatch,
            } => (anchor, word, mismatch),
            other => panic!("expected NonExact, found {other:?}"),
        }
    }

    fn recurring() -> (Vec<Op>, Vec<Op>) {
        let h = vec![
            op("S", "store", vec![same(ABSENT, emit("ACK", "V"))]),
            op("V", "use", vec![same(ABSENT, emit("OK", "S"))]),
        ];
        let c = vec![
            op(
                "S",
                "store",
                vec![same(0, emit("ACK", "V0")), same(1, emit("ACK", "V1"))],
            ),
            op(
                "V0",
                "use",
                vec![split(ABSENT, emit("OK", "S"), emit("ERR", "S"))],
            ),
            op(
                "V1",
                "use",
                vec![split(ABSENT, emit("ERR", "S"), emit("OK", "S"))],
            ),
        ];
        (h, c)
    }

    /// The two-memory table of the recurring bit: store the private bit, then
    /// encode it at the use.
    fn remember(memory: u16, view: &str, z: u16) -> (u16, u16) {
        if view == "store" {
            (0, if z == ABSENT { 0 } else { z })
        } else {
            (memory, memory)
        }
    }

    #[test]
    fn recurring_bit_needs_two_memories() {
        let (h, c) = recurring();
        let (_, instance) = package(&h, &c, &[("S", "S")], 2, remember);
        assert_eq!(
            (instance.canonical.states, instance.candidate.states * 2),
            (16, 56)
        );
        assert_eq!(validate(&instance), Verdict::Exact);
        for table in 0..8u16 {
            let bits = [table & 1, (table >> 1) & 1, (table >> 2) & 1];
            let one = move |_: u16, view: &str, z: u16| match (view, z) {
                ("store", 0) => (bits[0], 0),
                ("store", 1) => (bits[1], 0),
                ("use", ABSENT) => (bits[2], 0),
                _ => (0, 0),
            };
            let (names, instance) = package(&h, &c, &[("S", "S")], 1, one);
            let (anchor, witness, mismatch) = non_exact(validate(&instance));
            let mut expected = operation("store");
            expected.extend(["reader:ACK", "event:ACK", "post:use"].map(String::from));
            expected.extend(operation("use"));
            assert_eq!((anchor, witness), (0, word(&names, &expected)));
            assert_eq!(
                mismatch,
                Mismatch::Letter {
                    letter: names.id("reader:ERR"),
                    present_on: Side::Candidate,
                }
            );
        }
    }

    fn blind() -> (Vec<Op>, Vec<Op>) {
        let h = vec![op("H", "use", vec![same(ABSENT, emit("OK", "H"))])];
        let c = vec![
            op(
                "C0",
                "use",
                vec![split(ABSENT, emit("OK", "C0"), emit("ERR", "C0"))],
            ),
            op(
                "C1",
                "use",
                vec![split(ABSENT, emit("ERR", "C1"), emit("OK", "C1"))],
            ),
        ];
        (h, c)
    }

    #[test]
    fn blind_initialization_fails_one_anchor() {
        let (h, c) = blind();
        let anchors = [("H", "C0"), ("H", "C1")];
        for (encoding, failing) in [(0, 1), (1, 0)] {
            let (names, instance) = package(&h, &c, &anchors, 1, constant(encoding));
            assert_eq!(
                validate(&instance),
                Verdict::NonExact {
                    anchor: failing,
                    word: word(&names, &operation("use")),
                    mismatch: Mismatch::Letter {
                        letter: names.id("reader:OK"),
                        present_on: Side::Canonical,
                    },
                }
            );
        }
        // Both anchors share one initial view, so every two-memory table makes
        // one first choice at both.
        for table in 0..32u16 {
            let pick = move |memory: u16, _: &str, _: u16| {
                let entry = table >> (1 + 2 * memory);
                (entry & 1, (entry >> 1) & 1)
            };
            let (_, mut instance) = package(&h, &c, &anchors, 2, pick);
            instance.adapter.init = vec![table & 1];
            assert!(matches!(validate(&instance), Verdict::NonExact { .. }));
        }
        // Distinct initial views may seed distinct memories, and copying the
        // memory into the encoding then serves both anchors.
        let (_, mut seeded) = package(&h, &c, &anchors, 2, |memory, _, _| (memory, memory));
        seeded.alphabet.initial_views = 2;
        seeded.adapter.init = vec![0, 1];
        seeded.anchors[1].initial_view = 1;
        assert_eq!(validate(&seeded), Verdict::Exact);
    }

    fn union() -> (Vec<Op>, Vec<Op>) {
        let h = vec![op(
            "H",
            "v",
            vec![same(ABSENT, emit("X", "H")), same(ABSENT, emit("Y", "H"))],
        )];
        let c = vec![op(
            "C",
            "v",
            vec![
                split(0, emit("X", "C"), emit("ERR", "C")),
                split(1, emit("ERR", "C"), emit("Y", "C")),
            ],
        )];
        (h, c)
    }

    fn match_z(_: u16, _: &str, z: u16) -> (u16, u16) {
        (if z == ABSENT { 0 } else { z }, 0)
    }

    #[test]
    fn union_over_private_histories_is_exact() {
        let (h, c) = union();
        let (_, instance) = package(&h, &c, &[("H", "C")], 1, match_z);
        assert_eq!(validate(&instance), Verdict::Exact);
        // A constant encoder meets the other lane's ERR.
        let (names, instance) = package(&h, &c, &[("H", "C")], 1, constant(0));
        assert_eq!(
            validate(&instance),
            Verdict::NonExact {
                anchor: 0,
                word: word(&names, &operation("v")),
                mismatch: Mismatch::Letter {
                    letter: names.id("reader:Y"),
                    present_on: Side::Canonical,
                },
            }
        );
        // One fixed private history covers one word only.
        for (lane, missing) in [(0, "reader:Y"), (1, "reader:X")] {
            let (_, mut c) = union();
            let kept = c.remove(0).rows.remove(lane);
            let only = vec![op("C", "v", vec![kept])];
            let (names, instance) = package(&h, &only, &[("H", "C")], 1, match_z);
            let (_, _, mismatch) = non_exact(validate(&instance));
            assert_eq!(
                mismatch,
                Mismatch::Letter {
                    letter: names.id(missing),
                    present_on: Side::Canonical,
                }
            );
        }
    }

    #[test]
    fn typed_recovery_differs_at_the_third_operation() {
        let cycle = |last: &'static str| {
            vec![
                op("A", "v", vec![same(ABSENT, emit("ACK", "R"))]),
                op("R", "v", vec![same(ABSENT, emit("REFUSE_BUSY", "F"))]),
                op("F", "v", vec![same(ABSENT, emit(last, "A"))]),
            ]
        };
        let (h, c) = (cycle("OK"), cycle("RECOVERY_ERR"));
        let (names, instance) = package(&h, &c, &[("A", "A")], 1, constant(0));
        let mut expected = operation("v");
        expected.extend(["reader:ACK", "event:ACK", "post:v"].map(String::from));
        expected.extend(operation("v"));
        expected.extend(["reader:REFUSE_BUSY", "event:REFUSE_BUSY", "post:v"].map(String::from));
        expected.extend(operation("v"));
        assert_eq!(
            validate(&instance),
            Verdict::NonExact {
                anchor: 0,
                word: word(&names, &expected),
                mismatch: Mismatch::Letter {
                    letter: names.id("reader:OK"),
                    present_on: Side::Canonical,
                },
            }
        );
        let calls = expected.iter().filter(|letter| *letter == "call:tick");
        assert_eq!(calls.count(), 3);
    }

    /// The greatest two-sided relation between boundary states of equal view
    /// in which each outcome of either side has an equal outcome of the other
    /// leading into the relation; the package computes the same fixpoint.
    fn greatest_relation(h: &[Op], c: &[Op]) -> Vec<(usize, usize)> {
        let moves = |ops: &[Op], state: usize| -> Vec<(&'static str, usize)> {
            let outcomes = ops[state].rows.iter().map(|row| match row.on[0] {
                Out::Emit(packet, next) => (packet, position(ops, next)),
                Out::End(_) => panic!("the separator has no endpoint"),
            });
            outcomes.collect()
        };
        let mut relation = Vec::new();
        for x in 0..h.len() {
            for y in (0..c.len()).filter(|&y| h[x].view == c[y].view) {
                relation.push((x, y));
            }
        }
        loop {
            let matched = |from: &[(&str, usize)], to: &[(&str, usize)], flip: bool| {
                from.iter().all(|&(packet, a)| {
                    to.iter().any(|&(other, b)| {
                        packet == other && relation.contains(&if flip { (b, a) } else { (a, b) })
                    })
                })
            };
            let kept: Vec<(usize, usize)> = relation
                .iter()
                .copied()
                .filter(|&(x, y)| {
                    let (left, right) = (moves(h, x), moves(c, y));
                    matched(&left, &right, false) && matched(&right, &left, true)
                })
                .collect();
            if kept.len() == relation.len() {
                return relation;
            }
            relation = kept;
        }
    }

    #[test]
    fn separator_is_exact_without_a_shared_relation() {
        let h = vec![
            op(
                "p",
                "v",
                vec![
                    same(ABSENT, emit("X", "p")),
                    same(ABSENT, emit("X", "q")),
                    same(ABSENT, emit("Y", "p")),
                ],
            ),
            op("q", "v", vec![same(ABSENT, emit("X", "q"))]),
        ];
        let c = vec![op(
            "c",
            "v",
            vec![same(ABSENT, emit("X", "c")), same(ABSENT, emit("Y", "c"))],
        )];
        let (_, instance) = package(&h, &c, &[("p", "c")], 1, constant(0));
        assert_eq!(validate(&instance), Verdict::Exact);
        // Bisimulation is the stronger certificate: none relates p to c.
        assert!(greatest_relation(&h, &c).is_empty());
    }

    #[test]
    fn hidden_blocked_endpoint_is_caught_by_its_mark() {
        let h = vec![op("h", "v", vec![same(ABSENT, emit("X", "h"))])];
        let candidate = |end: Option<Mark>| {
            let mut rows = vec![same(ABSENT, emit("X", "c"))];
            rows.extend(end.map(|mark| same(ABSENT, Out::End(mark))));
            vec![op("c", "v", rows)]
        };
        let (names, blocked) = package(
            &h,
            &candidate(Some(Mark::BlockedPending)),
            &[("h", "c")],
            1,
            constant(0),
        );
        let reached = word(&names, &operation("v"));
        assert_eq!(
            validate(&blocked),
            Verdict::NonExact {
                anchor: 0,
                word: reached.clone(),
                mismatch: Mismatch::Mark {
                    mark: Mark::BlockedPending,
                    present_on: Side::Candidate,
                },
            }
        );
        // Every endpoint is compared: a successful stop is a stop H lacks.
        let (_, success) = package(
            &h,
            &candidate(Some(Mark::Success)),
            &[("h", "c")],
            1,
            constant(0),
        );
        let (_, _, mismatch) = non_exact(validate(&success));
        assert_eq!(
            mismatch,
            Mismatch::Mark {
                mark: Mark::Success,
                present_on: Side::Candidate,
            }
        );
        // The letters agree: without the blocked residual, C is exact.
        let (_, progressing) = package(&h, &candidate(None), &[("h", "c")], 1, constant(0));
        assert_eq!(validate(&progressing), Verdict::Exact);
        // The package's unmarked weakening is not expressible here.
        let mut unmarked = blocked;
        let terminal = unmarked
            .candidate
            .endpoint
            .iter()
            .position(Option::is_some)
            .expect("blocked state");
        unmarked.candidate.endpoint[terminal] = None;
        assert_eq!(
            validate(&unmarked),
            Verdict::Invalid(Defect::State {
                side: Side::Candidate,
                state: terminal,
                fault: StateFault::Unmarked,
            })
        );
    }

    fn plant(rank: &[u32], endpoint: &[Option<Mark>], rows: &[(u16, Kind)]) -> Plant {
        Plant {
            states: rank.len(),
            rows: rows
                .iter()
                .map(|(source, kind)| Row {
                    source: *source,
                    kind: kind.clone(),
                })
                .collect(),
            endpoint: endpoint.to_vec(),
            rank: rank.to_vec(),
        }
    }

    /// One anchor at state 0, one initial view, and a one-memory transducer
    /// without adapter tables.
    fn plain(letters: usize, inputs: usize, canonical: Plant, candidate: Plant) -> Instance {
        Instance {
            alphabet: Alphabet {
                letters,
                inputs,
                encodings: 0,
                privates: 0,
                views: 0,
                deliveries: 0,
                receipts: 0,
                initial_views: 1,
            },
            canonical,
            candidate,
            anchors: vec![Anchor {
                canonical: 0,
                candidate: 0,
                initial_view: 0,
            }],
            adapter: Transducer {
                memories: 1,
                init: vec![0],
                observe: Vec::new(),
                choose: Vec::new(),
                receipt: Vec::new(),
            },
            budget: BUDGET,
        }
    }

    fn letter(letter: u16, target: u16) -> Kind {
        Kind::Letter { letter, target }
    }

    #[test]
    fn silent_cycle_fails_the_rank_check() {
        let h = plant(&[0], &[None], &[(0, letter(0, 0))]);
        let c = plant(
            &[1, 0],
            &[None, None],
            &[
                (0, letter(0, 0)),
                (0, Kind::Silent { target: 1 }),
                (1, Kind::Silent { target: 1 }),
            ],
        );
        assert_eq!(
            validate(&plain(1, 0, h, c)),
            Verdict::Invalid(Defect::Row {
                side: Side::Candidate,
                row: 2,
                fault: RowFault::Rank,
            })
        );
    }

    /// A compact recurring bit through Observe and Receipt rows. Letters:
    /// `tick` (input), `ACK`, `OK`, `ERR`. The lane bit reaches T as delivery
    /// `b`; a receipt follows `ACK`; the use choice sees no private value.
    fn observed(receipt: Vec<u16>) -> Instance {
        let h = plant(
            &[0, 0, 0, 0],
            &[None; 4],
            &[
                (0, letter(0, 1)),
                (1, letter(1, 2)),
                (2, letter(0, 3)),
                (3, letter(2, 0)),
            ],
        );
        let lane = |b: u16| {
            [
                (
                    2 + b,
                    Kind::Observe {
                        delivery: b,
                        target: 4 + b,
                    },
                ),
                (4 + b, letter(1, 6 + b)),
                (
                    6 + b,
                    Kind::Receipt {
                        receipt: 0,
                        target: 8 + b,
                    },
                ),
                (8 + b, letter(0, 10 + b)),
            ]
        };
        let mut rows = vec![
            (0, letter(0, 1)),
            (1, Kind::Silent { target: 2 }),
            (1, Kind::Silent { target: 3 }),
            (12, letter(2, 0)),
            (13, letter(3, 0)),
        ];
        rows.extend(lane(0));
        rows.extend(lane(1));
        rows.push((
            10,
            Kind::Choose {
                view: 0,
                private: 0,
                targets: vec![12, 13],
            },
        ));
        rows.push((
            11,
            Kind::Choose {
                view: 0,
                private: 0,
                targets: vec![13, 12],
            },
        ));
        let c = plant(
            &[9, 8, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4],
            &[None; 14],
            &rows,
        );
        let mut instance = plain(4, 1, h, c);
        instance.alphabet = Alphabet {
            letters: 4,
            inputs: 1,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 1,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![0, 1, 0, 1],
            choose: vec![
                Pick {
                    encoding: 0,
                    next: 0,
                },
                Pick {
                    encoding: 1,
                    next: 1,
                },
            ],
            receipt,
        };
        instance
    }

    #[test]
    fn observe_and_receipt_carry_memory() {
        assert_eq!(validate(&observed(vec![0, 1])), Verdict::Exact);
        // A receipt that forgets the bit chooses wrongly after lane 1.
        assert_eq!(
            validate(&observed(vec![0, 0])),
            Verdict::NonExact {
                anchor: 0,
                word: vec![0, 1, 0],
                mismatch: Mismatch::Letter {
                    letter: 3,
                    present_on: Side::Candidate,
                },
            }
        );
        let mut blind = observed(vec![0, 1]);
        blind.adapter.observe = vec![0, 0, 0, 0];
        assert!(matches!(validate(&blind), Verdict::NonExact { .. }));
    }

    /// The delayed echo over a queue of `bits` bits, all zero at first. Each
    /// round, C asks T for the oldest bit (Choose), reads `ok` (letter 0), and
    /// shows T a fresh bit (Observe) that enters the queue. A wrong encoding
    /// goes to BAD, a terminal state marked Deadlock. H reads `ok` forever and
    /// has no mark. For each content `q`, a `bits`-bit number with the oldest
    /// bit most significant, the states are A_q = q, B_q = 2^bits + q and
    /// D_q = 2 * 2^bits + q; BAD is 3 * 2^bits. T has one memory per entry of
    /// `encoding`, starts in memory 0, and keeps its memory at the Choose row.
    fn echo(bits: u32, observe: Vec<u16>, encoding: &[u16]) -> Instance {
        let contents = 1u16 << bits;
        let bad = 3 * contents;
        let mut rows = Vec::new();
        for q in 0..contents {
            let oldest = q >> (bits - 1);
            let targets = (0..2)
                .map(|e| if e == oldest { contents + q } else { bad })
                .collect();
            rows.push((
                q,
                Kind::Choose {
                    view: 0,
                    private: 0,
                    targets,
                },
            ));
            rows.push((contents + q, letter(0, 2 * contents + q)));
            for b in 0..2 {
                let target = ((q << 1) | b) & (contents - 1);
                rows.push((
                    2 * contents + q,
                    Kind::Observe {
                        delivery: b,
                        target,
                    },
                ));
            }
        }
        let size = contents as usize;
        let mut rank = vec![1; size];
        rank.extend(vec![0; size]);
        rank.extend(vec![2; size]);
        rank.push(0);
        let mut endpoint = vec![None; 3 * size];
        endpoint.push(Some(Mark::Deadlock));
        let h = plant(&[0], &[None], &[(0, letter(0, 0))]);
        let mut instance = plain(1, 0, h, plant(&rank, &endpoint, &rows));
        instance.alphabet = Alphabet {
            letters: 1,
            inputs: 0,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: encoding.len(),
            init: vec![0],
            observe,
            choose: (0..encoding.len())
                .map(|memory| Pick {
                    encoding: encoding[memory],
                    next: memory as u16,
                })
                .collect(),
            receipt: Vec::new(),
        };
        instance
    }

    /// The shift register: memory is the queue content. T encodes the oldest
    /// bit and shifts each fresh bit in.
    fn register(bits: u32) -> Instance {
        let contents = 1u16 << bits;
        let observe = (0..contents)
            .flat_map(|memory| (0..2).map(move |b| ((memory << 1) | b) & (contents - 1)))
            .collect();
        let encoding: Vec<u16> = (0..contents).map(|memory| memory >> (bits - 1)).collect();
        echo(bits, observe, &encoding)
    }

    /// The `len` lowest base-`base` digits of `value`, least significant first.
    fn digits(value: usize, base: usize, len: usize) -> Vec<u16> {
        let mut rest = value;
        let mut found = Vec::new();
        for _ in 0..len {
            found.push((rest % base) as u16);
            rest /= base;
        }
        found
    }

    /// The delayed echo needs 2^bits memories, and the shift register has
    /// enough: it is exact for 1 and 2 bits, and each adapter with fewer
    /// memories is not. T encodes before it observes the fresh bit, so a round
    /// maps memory m to observe[choose[m].next][b], and `next = m` with some
    /// observe table gives each such map: the loops below cover every adapter
    /// with fewer memories, after a renaming that starts it in memory 0.
    #[test]
    fn delayed_echo_needs_a_memory_per_queue_content() {
        let mut refuted = Vec::new();
        for (bits, product) in [(1, 14), (2, 52)] {
            let instance = register(bits);
            assert_eq!(
                (
                    instance.canonical.states,
                    instance.candidate.states * instance.adapter.memories,
                ),
                (1, product)
            );
            assert_eq!(validate(&instance), Verdict::Exact);
            let mut count = 0;
            for memories in 1..(1usize << bits) {
                for table in 0..memories.pow(2 * memories as u32) {
                    let observe = digits(table, memories, 2 * memories);
                    for code in 0..(1usize << memories) {
                        let instance = echo(bits, observe.clone(), &digits(code, 2, memories));
                        assert!(matches!(
                            validate(&instance),
                            Verdict::NonExact { anchor: 0, .. }
                        ));
                        count += 1;
                    }
                }
            }
            refuted.push(count);
        }
        assert_eq!(refuted, [2, 5898]);
        // The one-memory constant encoder fails when a fresh 1 first becomes
        // the oldest bit, after `bits` letters.
        let late = Mismatch::Mark {
            mark: Mark::Deadlock,
            present_on: Side::Candidate,
        };
        for (bits, word) in [(1, vec![0]), (2, vec![0, 0])] {
            assert_eq!(
                validate(&echo(bits, vec![0, 0], &[0])),
                Verdict::NonExact {
                    anchor: 0,
                    word,
                    mismatch: late,
                }
            );
        }
        // For 3 bits, the 25 states of C times 8 memories exceed the envelope.
        assert_eq!(
            validate(&register(3)),
            Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            })
        );
    }

    /// The public-window family over `n`
    /// bits. Letters: the bits 0 and 1, and `#` (letter 2). All three are
    /// inputs. H reads bits at state 0 and reads `#` into state 1, marked
    /// Success. C keeps one hidden monitor `(j, b)`: it requires the bit `b`
    /// after `j` more bits. Its states:
    ///
    /// * P_(j,b) = 2j + b for j < n: the input state of monitor (j, b).
    /// * F_x = 2n + x: the delivery of bit x into P_(n-1,x), a fresh monitor.
    /// * R_(j,b,x) = 2n + 2 + 4j + 2b + x for j < n - 1: the delivery of bit x
    ///   into P_(j,b), which keeps the old bit b one step older.
    /// * Q_0 and Q_1 = 6n - 2 and 6n - 1, and Q_any = 6n for n >= 2: the
    ///   Choose states after `#`.
    /// * OK, marked Success, and BAD, marked Deadlock: the last two states.
    ///
    /// On bit x, P_(j,b) reads x into F_x, and for j > 0 also into
    /// R_(j-1,b,x). Each delivery shows T the bit that C read, so the
    /// nondeterminism selects the monitored bit and not a private value. On
    /// `#`, P_(0,b) enters Q_b, and P_(j,b) with j > 0 enters Q_any. Q_b goes
    /// to OK on encoding b and to BAD on the other encoding; Q_any goes to OK
    /// on each encoding. The anchor is P_(n-1,0). Thus C has 8 states for
    /// n = 1 and 6n + 3 states for n >= 2. T has one memory per entry of
    /// `encoding`, starts in memory 0, and keeps its memory at the Choose row.
    /// T needs 2^n memories: two words of n bits that differ at position i
    /// need different encodings after i more zeros.
    fn public_window(n: u16, observe: Vec<u16>, encoding: &[u16]) -> Instance {
        let fresh = |x: u16| 2 * n + x;
        let kept = |j: u16, b: u16, x: u16| 2 * n + 2 + 4 * j + 2 * b + x;
        let choose = 6 * n - 2;
        let any = 6 * n;
        let ok = if n == 1 { choose + 2 } else { any + 1 };
        let bad = ok + 1;
        let mut rows = Vec::new();
        for j in 0..n {
            for b in 0..2 {
                let source = 2 * j + b;
                for x in 0..2 {
                    rows.push((source, letter(x, fresh(x))));
                    if j > 0 {
                        rows.push((source, letter(x, kept(j - 1, b, x))));
                    }
                }
                let target = if j == 0 { choose + b } else { any };
                rows.push((source, letter(2, target)));
            }
        }
        for x in 0..2 {
            let target = 2 * (n - 1) + x;
            rows.push((
                fresh(x),
                Kind::Observe {
                    delivery: x,
                    target,
                },
            ));
        }
        for j in 0..n - 1 {
            for b in 0..2 {
                for x in 0..2 {
                    let target = 2 * j + b;
                    rows.push((
                        kept(j, b, x),
                        Kind::Observe {
                            delivery: x,
                            target,
                        },
                    ));
                }
            }
        }
        let mut states = vec![choose, choose + 1];
        if n > 1 {
            states.push(any);
        }
        for (b, &state) in states.iter().enumerate() {
            let targets = (0..2)
                .map(|e| if b == 2 || e == b { ok } else { bad })
                .collect();
            rows.push((
                state,
                Kind::Choose {
                    view: 0,
                    private: 0,
                    targets,
                },
            ));
        }
        let size = 2 * n as usize;
        let mut rank = vec![1; size];
        rank.extend(vec![2; (choose as usize) - size]);
        rank.extend(vec![1; states.len()]);
        rank.extend([0, 0]);
        let mut endpoint = vec![None; ok as usize];
        endpoint.extend([Some(Mark::Success), Some(Mark::Deadlock)]);
        let h = plant(
            &[0, 0],
            &[None, Some(Mark::Success)],
            &[(0, letter(0, 0)), (0, letter(1, 0)), (0, letter(2, 1))],
        );
        let mut instance = plain(3, 3, h, plant(&rank, &endpoint, &rows));
        instance.anchors[0].candidate = 2 * (n - 1);
        instance.alphabet = Alphabet {
            letters: 3,
            inputs: 3,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: encoding.len(),
            init: vec![0],
            observe,
            choose: (0..encoding.len())
                .map(|memory| Pick {
                    encoding: encoding[memory],
                    next: memory as u16,
                })
                .collect(),
            receipt: Vec::new(),
        };
        instance
    }

    /// The shift register over the last `n` public bits, all zero at first.
    /// T encodes the oldest bit and shifts each delivered bit in.
    fn window_register(n: u16) -> Instance {
        let contents = 1u16 << n;
        let observe = (0..contents)
            .flat_map(|memory| (0..2).map(move |b| ((memory << 1) | b) & (contents - 1)))
            .collect();
        let encoding: Vec<u16> = (0..contents).map(|memory| memory >> (n - 1)).collect();
        public_window(n, observe, &encoding)
    }

    /// The one-shot label family over `r`
    /// labels. Letter 0, `ok`, is an observed event. H reads `ok` into state 1,
    /// marked Success. C has 2r + 4 states. State 0 moves silently to
    /// O_l = 1 + l for each label l. O_l delivers l to T and enters the Choose
    /// state Q_l = 1 + r + l, which goes to E = 2r + 1 on encoding l and to
    /// BAD = 2r + 3, marked Deadlock, on each other encoding. E reads `ok` into
    /// OK = 2r + 2, marked Success. T has one memory per entry of `encoding`,
    /// starts in memory 0, and keeps its memory at the Choose row. T needs r
    /// memories: two labels in one memory get one encoding.
    fn one_shot_label(r: u16, observe: Vec<u16>, encoding: &[u16]) -> Instance {
        let emitter = 2 * r + 1;
        let bad = 2 * r + 3;
        let mut rows = Vec::new();
        for l in 0..r {
            rows.push((0, Kind::Silent { target: 1 + l }));
        }
        for l in 0..r {
            rows.push((
                1 + l,
                Kind::Observe {
                    delivery: l,
                    target: 1 + r + l,
                },
            ));
        }
        for l in 0..r {
            let targets = (0..r).map(|e| if e == l { emitter } else { bad }).collect();
            rows.push((
                1 + r + l,
                Kind::Choose {
                    view: 0,
                    private: 0,
                    targets,
                },
            ));
        }
        rows.push((emitter, letter(0, emitter + 1)));
        let size = r as usize;
        let mut rank = vec![3];
        rank.extend(vec![2; size]);
        rank.extend(vec![1; size]);
        rank.extend([0, 0, 0]);
        let mut endpoint = vec![None; 2 * size + 2];
        endpoint.extend([Some(Mark::Success), Some(Mark::Deadlock)]);
        let h = plant(&[0, 0], &[None, Some(Mark::Success)], &[(0, letter(0, 1))]);
        let mut instance = plain(1, 0, h, plant(&rank, &endpoint, &rows));
        instance.alphabet = Alphabet {
            letters: 1,
            inputs: 0,
            encodings: size,
            privates: 1,
            views: 1,
            deliveries: size,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: encoding.len(),
            init: vec![0],
            observe,
            choose: (0..encoding.len())
                .map(|memory| Pick {
                    encoding: encoding[memory],
                    next: memory as u16,
                })
                .collect(),
            receipt: Vec::new(),
        };
        instance
    }

    /// The label table: T stores the delivered label and encodes it.
    fn label_register(r: u16) -> Instance {
        let observe = (0..r).flat_map(|_| 0..r).collect();
        let encoding: Vec<u16> = (0..r).collect();
        one_shot_label(r, observe, &encoding)
    }

    /// The public window needs 2^n memories, but its observation history has
    /// width one: each delivery is the public bit that C read. After a word
    /// of n - 1 bits or more, one monitor has age 0. It holds the n-th latest
    /// bit, or the initial zero, and T must encode that bit at `#`. Let two
    /// words of n bits differ at position i, counted from the oldest bit.
    /// After i more zeros, `#` requires their bits at position i, so the two
    /// words need different memories. The shift register over n bits is exact
    /// for n = 1 and n = 2. The loops cover each adapter with fewer memories,
    /// after a renaming that starts it in memory 0. No adapter row follows a
    /// Choose row, so its next memory has no effect.
    #[test]
    fn public_window_needs_a_memory_per_bit() {
        let mut refuted = Vec::new();
        for (n, states, product, pairs) in [(1, 8, 16, 7), (2, 15, 60, 14)] {
            let instance = window_register(n);
            assert_eq!(
                (
                    instance.canonical.states,
                    instance.candidate.states,
                    instance.candidate.states * instance.adapter.memories,
                ),
                (2, states, product)
            );
            assert_eq!(validate(&instance), Verdict::Exact);
            // The search visits `pairs` pairs: one budget less stops it.
            assert_eq!(bounded(&instance, pairs), Verdict::Exact);
            assert_eq!(
                bounded(&instance, pairs - 1),
                Verdict::Exhausted {
                    anchor: 0,
                    visited: pairs - 1,
                }
            );
            let mut count = 0;
            for memories in 1..(1usize << n) {
                for table in 0..memories.pow(2 * memories as u32) {
                    let observe = digits(table, memories, 2 * memories);
                    for code in 0..(1usize << memories) {
                        let instance =
                            public_window(n, observe.clone(), &digits(code, 2, memories));
                        assert!(matches!(
                            validate(&instance),
                            Verdict::NonExact { anchor: 0, .. }
                        ));
                        count += 1;
                    }
                }
            }
            refuted.push(count);
        }
        assert_eq!(refuted, [2, 5898]);
        // The constant encoders fail at `#` when the initial zero or a public
        // 1 reaches age 0. For n = 1, Q_0 or Q_1 is the only Choose state, so
        // Success is missing on C; for n >= 2, Q_any keeps Success, and C adds
        // the Deadlock mark. A 1-memory adapter fits for n = 3.
        let missing = Mismatch::Mark {
            mark: Mark::Success,
            present_on: Side::Canonical,
        };
        let deadlock = Mismatch::Mark {
            mark: Mark::Deadlock,
            present_on: Side::Candidate,
        };
        for (n, encoding, word, mismatch) in [
            (1, 1, vec![2], missing),
            (1, 0, vec![1, 2], missing),
            (2, 1, vec![0, 2], deadlock),
            (2, 0, vec![1, 0, 2], deadlock),
            (3, 0, vec![1, 0, 0, 2], deadlock),
        ] {
            assert_eq!(
                validate(&public_window(n, vec![0, 0], &[encoding])),
                Verdict::NonExact {
                    anchor: 0,
                    word,
                    mismatch,
                }
            );
        }
        // For n = 3, the 21 states of C times 8 memories exceed the envelope.
        assert_eq!(
            validate(&window_register(3)),
            Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            })
        );
    }

    /// The one-shot label needs r memories, and its observation history has
    /// width r. T reads the label once, and Q_l requires it with a constant
    /// view and private value. If two labels reach one memory, they get one
    /// encoding, so one of them reaches BAD. Each run is silent up to the
    /// Choose row, so the empty word is the witness: `ok` is missing on C when
    /// no label reaches E, and otherwise C has the Deadlock mark. The table
    /// that stores the label is exact. The loops cover each adapter with
    /// fewer memories, after a renaming that starts it in memory 0. The only
    /// Observe row reads memory 0, so the other observe entries have no
    /// effect, and no adapter row follows a Choose row.
    #[test]
    fn one_shot_label_needs_r_memories() {
        let mut refuted = Vec::new();
        for (r, states, product) in [(1, 6, 6), (2, 8, 16), (3, 10, 30), (4, 12, 48)] {
            let instance = label_register(r);
            assert_eq!(
                (
                    instance.canonical.states,
                    instance.candidate.states,
                    instance.candidate.states * instance.adapter.memories,
                ),
                (2, states, product)
            );
            assert_eq!(validate(&instance), Verdict::Exact);
            assert_eq!(bounded(&instance, 2), Verdict::Exact);
            assert_eq!(
                bounded(&instance, 1),
                Verdict::Exhausted {
                    anchor: 0,
                    visited: 1,
                }
            );
            let size = r as usize;
            let (mut silent, mut marked) = (0, 0);
            for memories in 1..size {
                for table in 0..memories.pow(r as u32) {
                    let mut observe = digits(table, memories, size);
                    observe.extend(vec![0; (memories - 1) * size]);
                    for code in 0..size.pow(memories as u32) {
                        let instance =
                            one_shot_label(r, observe.clone(), &digits(code, size, memories));
                        let (anchor, word, mismatch) = non_exact(validate(&instance));
                        assert_eq!((anchor, word), (0, Vec::new()));
                        match mismatch {
                            Mismatch::Letter {
                                letter: 0,
                                present_on: Side::Canonical,
                            } => silent += 1,
                            Mismatch::Mark {
                                mark: Mark::Deadlock,
                                present_on: Side::Candidate,
                            } => marked += 1,
                            other => panic!("unexpected mismatch {other:?}"),
                        }
                    }
                }
            }
            refuted.push((silent, marked));
        }
        assert_eq!(refuted, [(0, 0), (0, 2), (12, 63), (1272, 4172)]);
        // For r = 5, the 14 states of C times 5 memories exceed the envelope.
        assert_eq!(
            validate(&label_register(5)),
            Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            })
        );
    }

    #[test]
    fn receptiveness_is_checked_on_each_side() {
        // State 0 silently reaches 1, which accepts input 0, and 2, which does not.
        let split = plant(
            &[2, 1, 1, 0],
            &[None, None, None, Some(Mark::Success)],
            &[
                (0, Kind::Silent { target: 1 }),
                (0, Kind::Silent { target: 2 }),
                (1, letter(0, 3)),
                (2, letter(1, 3)),
            ],
        );
        let uniform = plant(
            &[0, 0],
            &[None, Some(Mark::Success)],
            &[(0, letter(0, 1)), (0, letter(1, 1))],
        );
        for (side, h, c) in [
            (Side::Canonical, split.clone(), uniform.clone()),
            (Side::Candidate, uniform.clone(), split.clone()),
        ] {
            assert_eq!(
                validate(&plain(2, 1, h, c)),
                Verdict::Invalid(Defect::Enabling {
                    anchor: 0,
                    side,
                    word: Vec::new(),
                    input: 0,
                    enabled: 1,
                    refused: 2,
                })
            );
        }
        // These are splitX and splitY of ExactnessExamples.lean, where
        // split_not_receptive and split_not_exact refute the pair with both
        // letters inputs. With x and y observed events, the pair is exact.
        assert_eq!(validate(&plain(2, 0, split, uniform)), Verdict::Exact);
    }

    #[test]
    fn input_outside_cut_is_invalid() {
        // Letters x = 0 and y = 1. State 0 of `split` enables y and moves
        // silently to state 2, which refuses y. A context that calls y at
        // the empty word can then stop without a mark.
        let split = plant(
            &[1, 0, 0, 0],
            &[None, Some(Mark::Success), None, Some(Mark::Success)],
            &[
                (0, letter(1, 1)),
                (0, Kind::Silent { target: 2 }),
                (2, letter(0, 3)),
            ],
        );
        let direct = plant(
            &[0, 0, 0],
            &[None, Some(Mark::Success), Some(Mark::Success)],
            &[(0, letter(1, 1)), (0, letter(0, 2))],
        );
        for (side, h, c) in [
            (Side::Canonical, split.clone(), direct.clone()),
            (Side::Candidate, direct.clone(), split.clone()),
        ] {
            assert_eq!(
                validate(&plain(2, 2, h, c)),
                Verdict::Invalid(Defect::Row {
                    side,
                    row: 0,
                    fault: RowFault::Cut,
                })
            );
        }
        // The languages agree: with x and y observed events, the pair is exact.
        assert_eq!(validate(&plain(2, 0, split, direct)), Verdict::Exact);
    }

    /// earlyLegalX and earlyLegalY of ExactnessExamples.lean. State 0 of
    /// `early` reads the input and moves silently to state 1, which reads it
    /// too. earlyLegal_exact shows the pair exact under the monitor
    /// firstLegal through exact_iff_masked, which does not take InputsAtCuts.
    /// The cut rule rejects the pair on each side: it is a format rule that is
    /// stricter than exactness needs.
    #[test]
    fn early_legal_input_is_invalid_at_the_cut() {
        let early = plant(
            &[1, 0, 0],
            &[None, None, Some(Mark::Success)],
            &[
                (0, Kind::Silent { target: 1 }),
                (0, letter(0, 2)),
                (1, letter(0, 2)),
            ],
        );
        let once = plant(&[0, 0], &[None, Some(Mark::Success)], &[(0, letter(0, 1))]);
        for (side, h, c) in [
            (Side::Canonical, early.clone(), once.clone()),
            (Side::Candidate, once.clone(), early.clone()),
        ] {
            assert_eq!(
                validate(&plain(1, 1, h, c)),
                Verdict::Invalid(Defect::Row {
                    side,
                    row: 1,
                    fault: RowFault::Cut,
                })
            );
        }
        // With the letter an observed event, the cut rule is vacuous.
        assert_eq!(validate(&plain(1, 0, early, once)), Verdict::Exact);
    }

    fn bounded(instance: &Instance, budget: usize) -> Verdict {
        let mut bounded = instance.clone();
        bounded.budget = budget;
        validate(&bounded)
    }

    /// The recurring bit's two-memory table visits 19 pairs. A smaller budget
    /// stops the search at the first new pair beyond it.
    #[test]
    fn budget_bounds_each_search() {
        let (h, c) = recurring();
        let (_, instance) = package(&h, &c, &[("S", "S")], 2, remember);
        for budget in 1..19 {
            assert_eq!(
                bounded(&instance, budget),
                Verdict::Exhausted {
                    anchor: 0,
                    visited: budget,
                }
            );
        }
        assert_eq!(bounded(&instance, 19), Verdict::Exact);
        assert_eq!(bounded(&instance, 0), Verdict::Invalid(Defect::Budget));
        // Anchor 0 visits 7 pairs. Exhaustion there stops the search before
        // anchor 1, which a larger budget shows to be NonExact.
        let (h, c) = blind();
        let anchors = [("H", "C0"), ("H", "C1")];
        let (_, instance) = package(&h, &c, &anchors, 1, constant(0));
        assert_eq!(
            bounded(&instance, 6),
            Verdict::Exhausted {
                anchor: 0,
                visited: 6,
            }
        );
        assert!(matches!(
            bounded(&instance, 7),
            Verdict::NonExact { anchor: 1, .. }
        ));
    }

    #[test]
    fn defects_are_located() {
        let (h, c) = union();
        let (_, base) = package(&h, &c, &[("H", "C")], 1, match_z);
        let invalid = |edit: &dyn Fn(&mut Instance)| {
            let mut instance = base.clone();
            edit(&mut instance);
            match validate(&instance) {
                Verdict::Invalid(defect) => defect,
                other => panic!("expected Invalid, found {other:?}"),
            }
        };
        let observe = Kind::Observe {
            delivery: 0,
            target: 0,
        };
        let rows = base.canonical.rows.len();
        assert_eq!(
            invalid(&|instance| instance.canonical.rows.push(Row {
                source: 0,
                kind: observe.clone()
            })),
            Defect::Row {
                side: Side::Canonical,
                row: rows,
                fault: RowFault::Adapter
            }
        );
        assert_eq!(
            invalid(&|instance| instance.adapter.memories = 5),
            Defect::Envelope {
                side: Side::Candidate
            }
        );
        assert_eq!(
            invalid(&|instance| instance.canonical.states = 65),
            Defect::Envelope {
                side: Side::Canonical
            }
        );
        let choice = base
            .candidate
            .rows
            .iter()
            .position(|row| matches!(row.kind, Kind::Choose { .. }))
            .expect("a choice row");
        let at = base.candidate.rows[choice].source;
        assert_eq!(
            invalid(&|instance| instance.candidate.rows.push(Row {
                source: at,
                kind: letter(0, 0)
            })),
            Defect::Row {
                side: Side::Candidate,
                row: choice,
                fault: RowFault::Shared
            }
        );
        assert_eq!(
            invalid(&|instance| {
                if let Kind::Choose { targets, .. } = &mut instance.candidate.rows[choice].kind {
                    targets.pop();
                }
            }),
            Defect::Row {
                side: Side::Candidate,
                row: choice,
                fault: RowFault::Width
            }
        );
        assert_eq!(
            invalid(&|instance| instance.candidate.endpoint[0] = Some(Mark::Deadlock)),
            Defect::State {
                side: Side::Candidate,
                state: 0,
                fault: StateFault::Marked
            }
        );
        let terminal = |instance: &mut Instance| {
            instance.canonical.states += 1;
            instance.canonical.endpoint.push(None);
            instance.canonical.rank.push(0);
        };
        let states = base.canonical.states;
        assert_eq!(
            invalid(&terminal),
            Defect::State {
                side: Side::Canonical,
                state: states,
                fault: StateFault::Unmarked
            }
        );
        assert_eq!(
            invalid(&|instance| {
                instance.adapter.choose.pop();
            }),
            Defect::Length {
                table: Table::Choose
            }
        );
        assert_eq!(
            invalid(&|instance| instance.adapter.init[0] = 1),
            Defect::Entry {
                table: Table::Init,
                entry: 0,
                fault: EntryFault::Memory
            }
        );
        assert_eq!(
            invalid(&|instance| instance.adapter.choose[1].encoding = 2),
            Defect::Entry {
                table: Table::Choose,
                entry: 1,
                fault: EntryFault::Encoding
            }
        );
        assert_eq!(
            invalid(&|instance| instance.anchors[0].initial_view = 9),
            Defect::Anchor {
                anchor: 0,
                fault: AnchorFault::View
            }
        );
        assert_eq!(
            invalid(&|instance| instance.alphabet.inputs = 99),
            Defect::Inputs
        );
        assert_eq!(
            invalid(&|instance| instance.adapter.memories = 0),
            Defect::Memories
        );
        assert_eq!(
            invalid(&|instance| instance.anchors.clear()),
            Defect::Anchors
        );
    }

    /// A tree cap above the tree count of each family.
    const CAP: usize = 1 << 12;

    fn reset(depth: u32, nodes: usize, bound: usize, trees: usize, search: Search) -> Reset {
        Reset {
            depth,
            nodes,
            bound,
            trees,
            search,
        }
    }

    /// `instance` with `adapter` in place of its adapter.
    fn with(instance: &Instance, adapter: Transducer) -> Instance {
        let mut found = instance.clone();
        found.adapter = adapter;
        found
    }

    /// Every reset-conforming adapter with `memories` memories (`init` 0 and
    /// each `next` 0): the table count and the exact tables.
    fn conforming(instance: &Instance, memories: usize) -> (usize, Vec<Transducer>) {
        let alphabet = instance.alphabet;
        let cut_entries = memories * (alphabet.deliveries + alphabet.receipts);
        let entries = memories * alphabet.views * alphabet.privates;
        let mut exact = Vec::new();
        let mut total = 0;
        for cut in 0..memories.pow(cut_entries as u32) {
            let cut = digits(cut, memories, cut_entries);
            for code in 0..alphabet.encodings.pow(entries as u32) {
                let adapter = Transducer {
                    memories,
                    init: vec![0; alphabet.initial_views],
                    observe: cut[..memories * alphabet.deliveries].to_vec(),
                    choose: digits(code, alphabet.encodings, entries)
                        .into_iter()
                        .map(root_pick)
                        .collect(),
                    receipt: cut[memories * alphabet.deliveries..].to_vec(),
                };
                total += 1;
                if validate(&with(instance, adapter.clone())) == Verdict::Exact {
                    exact.push(adapter);
                }
            }
        }
        (total, exact)
    }

    fn root_pick(encoding: u16) -> Pick {
        Pick { encoding, next: 0 }
    }

    /// The one-bit echo: each round has one Observe row between Choose rows,
    /// so L = 1, K = 1 + 2 = 3, B_leaf = 2, and there are 2^3 trees. Tree 4
    /// has the encodings [0, 0, 1]: the root, which only the first Choose row
    /// reads, encodes the initial zero, and nodes 1 and 2, after deliveries 0
    /// and 1, encode that bit. Nodes 1 and 2 are the leaves. Leaf 1 has the
    /// row of the root, so the fold maps it to the root, and the witness has
    /// 2 memories and 14 product states. The fold is not a quotient: the tree
    /// is its own quotient. The register with each `next = 0` is another
    /// two-memory reset adapter, and no one-memory reset adapter is exact.
    #[test]
    fn reset_finds_the_within_operation_echo() {
        let instance = register(1);
        assert_eq!(instance.candidate.states, 7);
        let tree = Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![1, 2, 1, 1, 2, 2],
            choose: vec![root_pick(0), root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        let folded = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![0, 1, 1, 1],
            choose: vec![root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 4,
                adapter: folded,
                map: vec![0, 0, 1],
                reset: reset(1, 3, 2, 8, Search::Trees),
            }
        );
        assert_eq!(validate(&with(&instance, tree.clone())), Verdict::Exact);
        assert_eq!(
            minimize(&with(&instance, tree.clone())),
            Minimized::Exact {
                adapter: tree,
                map: vec![0, 1, 2],
            }
        );
        let mut rooted = register(1);
        for pick in &mut rooted.adapter.choose {
            pick.next = 0;
        }
        assert_eq!(validate(&rooted), Verdict::Exact);
        assert_eq!(conforming(&instance, 1), (2, Vec::new()));
    }

    /// A hidden branch at state 0 picks a lane. Lane 0 makes an Observe cut,
    /// then a Receipt cut, and reaches the Choose state 5; lane 1 makes the
    /// two cuts in the other order and reaches the Choose state 6. Each
    /// Choose state has one target marked Success (state 7) and one marked
    /// Deadlock (state 8), and H is a terminal state marked Success. Thus
    /// d = 2, L = 2, and K = 1 + 2 + 4 = 7; the lanes end at the depth-2
    /// nodes 4 and 5.
    fn crossed() -> Instance {
        let h = plant(&[0], &[Some(Mark::Success)], &[]);
        let observe = |target| Kind::Observe {
            delivery: 0,
            target,
        };
        let receipt = |target| Kind::Receipt { receipt: 0, target };
        let choose = |targets| Kind::Choose {
            view: 0,
            private: 0,
            targets,
        };
        let c = plant(
            &[5, 4, 4, 3, 3, 2, 2, 0, 0],
            &[
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                Some(Mark::Success),
                Some(Mark::Deadlock),
            ],
            &[
                (0, Kind::Silent { target: 1 }),
                (0, Kind::Silent { target: 2 }),
                (1, observe(3)),
                (3, receipt(5)),
                (2, receipt(4)),
                (4, observe(6)),
                (5, choose(vec![7, 8])),
                (6, choose(vec![8, 7])),
            ],
        );
        let mut instance = plain(0, 0, h, c);
        instance.alphabet = Alphabet {
            letters: 0,
            inputs: 0,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 1,
            receipts: 1,
            initial_views: 1,
        };
        instance
    }

    /// Tree 32 has the encodings [0, 0, 0, 0, 0, 1, 0]: node 4 (Observe,
    /// then Receipt) encodes 0, and node 5 (Receipt, then Observe) encodes 1.
    /// The leaves 3, 4 and 6 have the row of the root, and leaf 5 gets the
    /// representative 3, so the fold has B_leaf = 4 memories and 36 product
    /// states. The fold is its own quotient, and the quotient of the tree
    /// also has 4 memories. A two-memory reset adapter is exact: 6 of the 64
    /// two-memory tables, and none of the 2 one-memory tables.
    #[test]
    fn reset_reads_receipts_at_depth_two() {
        let instance = crossed();
        assert_eq!(instance.candidate.states, 9);
        let mut choose = vec![root_pick(0); 7];
        choose[5] = root_pick(1);
        let tree = Transducer {
            memories: 7,
            init: vec![0],
            observe: vec![1, 3, 5, 3, 4, 5, 6],
            choose,
            receipt: vec![2, 4, 6, 3, 4, 5, 6],
        };
        let folded = Transducer {
            memories: 4,
            init: vec![0],
            observe: vec![1, 0, 3, 3],
            choose: vec![root_pick(0), root_pick(0), root_pick(0), root_pick(1)],
            receipt: vec![2, 0, 0, 3],
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 32,
                adapter: folded.clone(),
                map: vec![0, 1, 2, 0, 0, 3, 0],
                reset: reset(2, 7, 4, 128, Search::Trees),
            }
        );
        assert_eq!(validate(&with(&instance, tree.clone())), Verdict::Exact);
        assert_eq!(
            minimize(&with(&instance, folded.clone())),
            Minimized::Exact {
                adapter: folded,
                map: vec![0, 1, 2, 3],
            }
        );
        match minimize(&with(&instance, tree)) {
            Minimized::Exact { adapter, map } => {
                assert_eq!(adapter.memories, 4);
                assert_eq!(map, vec![0, 1, 2, 1, 1, 3, 1]);
            }
            other => panic!("{other:?}"),
        }
        let pair = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![1, 0],
            choose: vec![root_pick(0), root_pick(1)],
            receipt: vec![0, 0],
        };
        assert_eq!(conforming(&instance, 1), (2, Vec::new()));
        let (tables, exact) = conforming(&instance, 2);
        assert_eq!((tables, exact.len()), (64, 6));
        assert!(exact.contains(&pair));
    }

    /// The two-bit echo encodes a bit that T observes one round before the
    /// last Choose row, and the reset law erases it. The four-memory register
    /// is exact; it keeps its memory at each Choose row.
    #[test]
    fn reset_excludes_the_two_bit_echo() {
        let instance = register(2);
        assert_eq!(validate(&instance), Verdict::Exact);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Absent {
                reset: reset(1, 3, 2, 8, Search::Trees),
            }
        );
    }

    /// The package has no Observe or Receipt rows, so K = 1, and each tree is
    /// a table over the view and the private value. The stored bit is used
    /// after a Choose row, which the reset law erases.
    #[test]
    fn reset_excludes_the_recurring_bit() {
        let (h, c) = recurring();
        let (_, instance) = package(&h, &c, &[("S", "S")], 2, remember);
        assert_eq!(validate(&instance), Verdict::Exact);
        let alphabet = instance.alphabet;
        assert_eq!((alphabet.views, alphabet.privates), (2, 3));
        let trees = 1usize << (alphabet.views * alphabet.privates);
        assert_eq!(trees, 64);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Absent {
                reset: reset(0, 1, 1, trees, Search::Trees),
            }
        );
    }

    /// Tree 2 encodes z = 0 as 0 and z = 1 as 1, and the absent value as 0:
    /// it is the `match_z` table.
    #[test]
    fn reset_finds_the_memoryless_union() {
        let (h, c) = union();
        let (_, instance) = package(&h, &c, &[("H", "C")], 1, match_z);
        assert_eq!(validate(&instance), Verdict::Exact);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 2,
                adapter: instance.adapter.clone(),
                map: vec![0],
                reset: reset(0, 1, 1, 8, Search::Trees),
            }
        );
    }

    /// The two anchors have one view and one private value, so each tree makes
    /// one choice at both, and one anchor fails.
    #[test]
    fn reset_reports_blind_initialization() {
        let (h, c) = blind();
        let anchors = [("H", "C0"), ("H", "C1")];
        let (_, instance) = package(&h, &c, &anchors, 1, constant(0));
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Absent {
                reset: reset(0, 1, 1, 8, Search::Trees),
            }
        );
    }

    /// Two deliveries and one receipt give d = 3, and each lane has an Observe
    /// row and a Receipt row before its Choose row, so L = 2,
    /// K = 1 + 3 + 9 = 13, and B_leaf = 1 + 3 + min(9, 1) = 5. K and B_leaf
    /// times the 14 states of C exceed the envelope: 5 * 14 = 70.
    #[test]
    fn reset_stops_at_the_envelope() {
        let instance = observed(vec![0, 1]);
        assert_eq!(instance.candidate.states, 14);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Resource(Resource::Envelope {
                nodes: 13,
                bound: 5,
            })
        );
    }

    /// The one-bit register with a new state N: D_0 observes delivery 0 into
    /// N (row 8), and N reads `ok` back into D_0 (row 9). Row 8 is on a cycle
    /// without a Choose row. The Observe rows of the register lead to Choose
    /// states, so they are not. The gate refuses a general instance on which
    /// the register is exact.
    #[test]
    fn reset_rejects_a_cut_cycle() {
        let mut instance = register(1);
        let d0 = 4;
        let n = instance.candidate.states as u16;
        let candidate = &mut instance.candidate;
        candidate.states += 1;
        candidate.rank.push(0);
        candidate.endpoint.push(None);
        candidate.rows.push(Row {
            source: d0,
            kind: Kind::Observe {
                delivery: 0,
                target: n,
            },
        });
        candidate.rows.push(Row {
            source: n,
            kind: letter(0, d0),
        });
        assert_eq!(validate(&instance), Verdict::Exact);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Outside(Gate::Cycle { row: 8 })
        );
    }

    /// The monitor loop of the public window has no Choose row: F_0 delivers
    /// bit 0 into P_(n-1,0), which reads bit 0 back into F_0. The row of F_0
    /// follows the 10n - 4 Letter rows of the P states, so the gate names row
    /// 10n - 4. The gate runs before the size checks, so n = 3 is Outside
    /// too, although its register exceeds the envelope.
    #[test]
    fn reset_rejects_the_public_window() {
        for (n, row) in [(1, 6), (2, 16), (3, 26)] {
            let instance = window_register(n);
            assert_eq!(
                synthesize(&instance, CAP),
                Synthesis::Outside(Gate::Cycle { row })
            );
        }
    }

    /// The label is delivered and used in one operation, so the reset law
    /// covers it: L = 1, K = r + 1, B_leaf = 1 + min(r, r - 1) = r, and
    /// r^(r + 1) trees. The first exact tree moves label l to node 1 + l, and
    /// node 1 + l encodes l. The Choose row follows the delivery, so no run
    /// reads the root entry. The root encodes 0, as leaf 1 does, so the fold
    /// maps leaf 1 to the root, and leaf 1 + l to the representative l for
    /// l >= 1: the witness has r memories, the minimum.
    #[test]
    fn reset_finds_the_one_shot_label() {
        for (r, index, trees) in [(1u16, 0, 1), (2, 4, 8), (3, 63, 81), (4, 912, 1024)] {
            let size = r as usize;
            let mut observe: Vec<u16> = (0..r).collect();
            for memory in 1..r {
                observe.extend(vec![memory; size]);
            }
            let mut map = vec![0];
            map.extend(0..r);
            assert_eq!(
                synthesize(&label_register(r), CAP),
                Synthesis::Exact {
                    tree: index,
                    adapter: Transducer {
                        memories: size,
                        init: vec![0],
                        observe,
                        choose: (0..r).map(root_pick).collect(),
                        receipt: Vec::new(),
                    },
                    map,
                    reset: reset(1, size + 1, size, trees, Search::Trees),
                }
            );
        }
    }

    #[test]
    fn reset_passes_table_defects_through() {
        let mut defective = observed(vec![0, 1]);
        defective.alphabet.letters = 3;
        let defect = Defect::Row {
            side: Side::Candidate,
            row: 4,
            fault: RowFault::Letter,
        };
        assert_eq!(validate(&defective), Verdict::Invalid(defect.clone()));
        assert_eq!(synthesize(&defective, CAP), Synthesis::Invalid(defect));
        // The driver does not read the supplied adapter.
        let mut unread = register(1);
        unread.adapter.memories = 0;
        assert_eq!(validate(&unread), Verdict::Invalid(Defect::Memories));
        assert!(matches!(
            synthesize(&unread, CAP),
            Synthesis::Exact { tree: 4, .. }
        ));
    }

    /// State 0 moves silently to 1, which reads the input, and to 2, which
    /// chooses a target among `targets`. State 3 is a terminal marked
    /// Deadlock, a quiescent state without the input.
    fn unreceptive(targets: Vec<u16>) -> Instance {
        let h = plant(&[0, 0], &[None, Some(Mark::Success)], &[(0, letter(0, 1))]);
        let c = plant(
            &[2, 0, 1, 0, 0],
            &[None, None, None, Some(Mark::Deadlock), Some(Mark::Success)],
            &[
                (0, Kind::Silent { target: 1 }),
                (0, Kind::Silent { target: 2 }),
                (1, letter(0, 4)),
                (
                    2,
                    Kind::Choose {
                        view: 0,
                        private: 0,
                        targets,
                    },
                ),
            ],
        );
        let mut instance = plain(1, 1, h, c);
        instance.alphabet.encodings = 2;
        instance.alphabet.views = 1;
        instance.alphabet.privates = 1;
        instance.adapter.choose = vec![root_pick(0)];
        instance
    }

    /// Encoding 0 puts state 3 beside state 1, so tree 0 fails receptiveness;
    /// the search goes on, and tree 1 is exact. With both targets at state 3,
    /// no tree is exact, and the result is `Unreceptive` at tree 0.
    #[test]
    fn reset_skips_an_unreceptive_tree() {
        let enabling = Defect::Enabling {
            anchor: 0,
            side: Side::Candidate,
            word: Vec::new(),
            input: 0,
            enabled: 1,
            refused: 3,
        };
        let instance = unreceptive(vec![3, 1]);
        assert_eq!(validate(&instance), Verdict::Invalid(enabling.clone()));
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 1,
                adapter: Transducer {
                    choose: vec![root_pick(1)],
                    ..instance.adapter.clone()
                },
                map: vec![0],
                reset: reset(0, 1, 1, 2, Search::Trees),
            }
        );
        assert_eq!(
            synthesize(&unreceptive(vec![3, 3]), CAP),
            Synthesis::Unreceptive {
                tree: 0,
                defect: enabling,
                reset: reset(0, 1, 1, 2, Search::Trees),
            }
        );
    }

    #[test]
    fn reset_stops_at_the_tree_cap() {
        let instance = register(1);
        assert_eq!(
            synthesize(&instance, 4),
            Synthesis::Resource(Resource::Trees { trees: 8, cap: 4 })
        );
        assert!(matches!(
            synthesize(&instance, 8),
            Synthesis::Exact { tree: 4, .. }
        ));
        // 2^100 trees overflow the count, which saturates.
        let (h, c) = union();
        let (_, mut wide) = package(&h, &c, &[("H", "C")], 1, match_z);
        wide.alphabet.privates = 100;
        assert_eq!(
            synthesize(&wide, CAP),
            Synthesis::Resource(Resource::Trees {
                trees: usize::MAX,
                cap: CAP,
            })
        );
    }

    /// The driver bounds the generated tables before it builds them. With
    /// `usize::MAX` views, the root-only adapter has no table, whatever the
    /// cap. With `MAX_TABLE - 5` initial views, the root-only adapter of the
    /// one-bit register fits, and its trees with 3 memories do not.
    #[test]
    fn reset_bounds_the_tables() {
        let (h, c) = union();
        let (_, mut wide) = package(&h, &c, &[("H", "C")], 1, match_z);
        wide.alphabet.views = usize::MAX;
        assert_eq!(
            synthesize(&wide, 0),
            Synthesis::Resource(Resource::Tables {
                entries: usize::MAX,
            })
        );
        let mut initial = register(1);
        initial.alphabet.initial_views = MAX_TABLE - 5;
        assert_eq!(
            synthesize(&initial, CAP),
            Synthesis::Resource(Resource::Tables {
                entries: MAX_TABLE + 4,
            })
        );
    }

    /// Tree 0 stops at the first new pair; the later trees are not searched.
    #[test]
    fn reset_reports_exhaustion() {
        let mut instance = register(1);
        instance.budget = 1;
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Resource(Resource::Exhausted {
                tree: 0,
                anchor: 0,
                visited: 1,
            })
        );
    }

    /// Each prefix w of length at most L (d = 2) can ask a Choose row at once,
    /// and `labels[w]`, in breadth-first order, is the correct encoding.
    /// L = 1: X_e 0, E_0 1, E_1 2, Q_0 3, Q_1 4, OK 5, BAD 6. L = 2: X_e 0,
    /// X_0 1, X_1 2, E_e0 3, E_e1 4, E_00 5, E_01 6, E_10 7, E_11 8, Q_0 9,
    /// Q_1 10, OK 11, BAD 12. Q_b needs encoding b, OK reads `ok` back to X_e,
    /// and BAD is marked Deadlock. `prefix_query(2, &[1, 1, 1, 1, 0, 0, 0])`
    /// is the depth-two fixture.
    fn prefix_query(depth: u32, labels: &[u16]) -> Instance {
        let observe = |delivery, target| Kind::Observe { delivery, target };
        let silent = |target| Kind::Silent { target };
        let choose = |targets| Kind::Choose {
            view: 0,
            private: 0,
            targets,
        };
        let h = plant(&[0], &[None], &[(0, letter(0, 0))]);
        let c = match depth {
            1 => {
                let q = |label: u16| 3 + label;
                plant(
                    &[3, 2, 2, 1, 1, 0, 0],
                    &[None, None, None, None, None, None, Some(Mark::Deadlock)],
                    &[
                        (0, silent(q(labels[0]))),
                        (0, silent(1)),
                        (0, silent(2)),
                        (1, observe(0, q(labels[1]))),
                        (2, observe(1, q(labels[2]))),
                        (3, choose(vec![5, 6])),
                        (4, choose(vec![6, 5])),
                        (5, letter(0, 0)),
                    ],
                )
            }
            _ => {
                let q = |label: u16| 9 + label;
                let mut endpoint = vec![None; 12];
                endpoint.push(Some(Mark::Deadlock));
                plant(
                    &[5, 3, 3, 4, 4, 2, 2, 2, 2, 1, 1, 0, 0],
                    &endpoint,
                    &[
                        (0, silent(q(labels[0]))),
                        (0, silent(3)),
                        (0, silent(4)),
                        (1, silent(q(labels[1]))),
                        (1, silent(5)),
                        (1, silent(6)),
                        (2, silent(q(labels[2]))),
                        (2, silent(7)),
                        (2, silent(8)),
                        (3, observe(0, 1)),
                        (4, observe(1, 2)),
                        (5, observe(0, q(labels[3]))),
                        (6, observe(1, q(labels[4]))),
                        (7, observe(0, q(labels[5]))),
                        (8, observe(1, q(labels[6]))),
                        (9, choose(vec![11, 12])),
                        (10, choose(vec![12, 11])),
                        (11, letter(0, 0)),
                    ],
                )
            }
        };
        let mut instance = plain(1, 0, h, c);
        instance.alphabet = Alphabet {
            letters: 1,
            inputs: 0,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: 1,
            init: vec![0],
            observe: vec![0, 0],
            choose: vec![root_pick(0)],
            receipt: Vec::new(),
        };
        instance
    }

    /// The depth-two fixture with `None` for a word that no Choose row
    /// queries. An internal word loses its Silent row to `Q_b`, and a leaf
    /// delivers into `Q_any` 13, a Choose row whose two encodings both reach
    /// OK. With each label present, it is `prefix_query(2, labels)`.
    fn partial_query(labels: &[Option<u16>; 7]) -> Instance {
        let mut instance = prefix_query(2, &labels.map(|label| label.unwrap_or(0)));
        if labels.iter().all(Option::is_some) {
            return instance;
        }
        let candidate = &mut instance.candidate;
        candidate.rows.retain(|row| {
            let word = usize::from(row.source);
            word > 2
                || labels[word].is_some()
                || !matches!(row.kind, Kind::Silent { target } if target > 8)
        });
        for row in &mut candidate.rows {
            if let (source @ 5..=8, Kind::Observe { target, .. }) = (row.source, &mut row.kind)
                && labels[usize::from(source) - 2].is_none()
            {
                *target = 13;
            }
        }
        candidate.rows.push(Row {
            source: 13,
            kind: Kind::Choose {
                view: 0,
                private: 0,
                targets: vec![11, 11],
            },
        });
        candidate.states = 14;
        candidate.rank.push(1);
        candidate.endpoint.push(None);
        instance
    }

    /// One allowed set of encodings per prefix e, 0 and 1, with d = 2, L = 1
    /// and a = K = 3: X_e 0, E_0 1, E_1 2, X_0 3, X_1 4, Q_e 5, Q_0 6, Q_1 7,
    /// OK 8, BAD 9, so C has 3K + 1 states. Q_w reaches OK on an encoding in
    /// the set of w, and BAD on another.
    fn allowed_sets(sets: [&[u16]; 3]) -> Instance {
        let observe = |delivery, target| Kind::Observe { delivery, target };
        let silent = |target| Kind::Silent { target };
        let need = |set: &[u16]| Kind::Choose {
            view: 0,
            private: 0,
            targets: (0..3)
                .map(|e| if set.contains(&e) { 8 } else { 9 })
                .collect(),
        };
        let h = plant(&[0], &[None], &[(0, letter(0, 0))]);
        let mut endpoint = vec![None; 9];
        endpoint.push(Some(Mark::Deadlock));
        let c = plant(
            &[4, 3, 3, 2, 2, 1, 1, 1, 0, 0],
            &endpoint,
            &[
                (0, silent(5)),
                (0, silent(1)),
                (0, silent(2)),
                (1, observe(0, 3)),
                (2, observe(1, 4)),
                (3, silent(6)),
                (4, silent(7)),
                (5, need(sets[0])),
                (6, need(sets[1])),
                (7, need(sets[2])),
                (8, letter(0, 0)),
            ],
        );
        let mut instance = plain(1, 0, h, c);
        instance.alphabet = Alphabet {
            letters: 1,
            inputs: 0,
            encodings: 3,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: 1,
            init: vec![0],
            observe: vec![0, 0],
            choose: vec![root_pick(0)],
            receipt: Vec::new(),
        };
        instance
    }

    /// Prefix identification: `Q_w` needs the encoding of w, so e gives 0, 0
    /// gives 1, and 1 gives 2.
    fn prefix_identification() -> Instance {
        allowed_sets([&[0], &[1], &[2]])
    }

    /// The word echo: T observes `bits` bits, then one Choose row with view
    /// i asks for bit i, and the plant picks i. There are `bits` views and 2
    /// encodings. bits = 1: S 0, Q_(0,0) 1, Q_(0,1) 2, OK 3, BAD 4. bits = 2:
    /// S 0, Y_0 1, Y_1 2, Q_(i,b) = 3 + 2i + b, OK 7, BAD 8; Y_b has four
    /// Observe rows: delivery x to Q_(1,x), and delivery x to Q_(0,b).
    fn word_echo(bits: u16) -> Instance {
        let observe = |delivery, target| Kind::Observe { delivery, target };
        let ask = |view: u16, bit: u16, ok: u16, bad: u16| Kind::Choose {
            view,
            private: 0,
            targets: (0..2).map(|e| if e == bit { ok } else { bad }).collect(),
        };
        let h = plant(&[0], &[None], &[(0, letter(0, 0))]);
        let c = match bits {
            1 => plant(
                &[2, 1, 1, 0, 0],
                &[None, None, None, None, Some(Mark::Deadlock)],
                &[
                    (0, observe(0, 1)),
                    (0, observe(1, 2)),
                    (1, ask(0, 0, 3, 4)),
                    (2, ask(0, 1, 3, 4)),
                    (3, letter(0, 0)),
                ],
            ),
            _ => {
                let mut rows = vec![(0, observe(0, 1)), (0, observe(1, 2))];
                for b in 0..2u16 {
                    for x in 0..2u16 {
                        rows.push((1 + b, observe(x, 5 + x)));
                        rows.push((1 + b, observe(x, 3 + b)));
                    }
                }
                for i in 0..2u16 {
                    for b in 0..2u16 {
                        rows.push((3 + 2 * i + b, ask(i, b, 7, 8)));
                    }
                }
                rows.push((7, letter(0, 0)));
                let mut endpoint = vec![None; 8];
                endpoint.push(Some(Mark::Deadlock));
                plant(&[3, 2, 2, 1, 1, 1, 1, 0, 0], &endpoint, &rows)
            }
        };
        let mut instance = plain(1, 0, h, c);
        instance.alphabet = Alphabet {
            letters: 1,
            inputs: 0,
            encodings: 2,
            privates: 1,
            views: bits as usize,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: 1,
            init: vec![0],
            observe: vec![0, 0],
            choose: vec![root_pick(0); bits as usize],
            receipt: Vec::new(),
        };
        instance
    }

    /// The depth-two fixture: d = 2, L = 2, K = 7, B_leaf = 4, and C has
    /// 13 states. A tree needs 91 product states, above the envelope, so the
    /// driver folds each tree. Tree 15 has the labels [1, 1, 1, 1, 0, 0, 0]:
    /// leaf 00 has the row of the root, and the leaves 01, 10 and 11 share
    /// the representative 3. The fold has 4 memories and 52 product states,
    /// and no reset adapter with at most 3 memories is exact.
    #[test]
    fn reset_folds_the_depth_two_witness() {
        let instance = prefix_query(2, &[1, 1, 1, 1, 0, 0, 0]);
        assert_eq!(instance.candidate.states, 13);
        let mut choose = vec![root_pick(1); 4];
        choose.extend([root_pick(0); 3]);
        let tree = Transducer {
            memories: 7,
            init: vec![0],
            observe: vec![1, 2, 3, 4, 5, 6, 3, 3, 4, 4, 5, 5, 6, 6],
            choose,
            receipt: Vec::new(),
        };
        assert_eq!(
            validate(&with(&instance, tree)),
            Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            })
        );
        let folded = Transducer {
            memories: 4,
            init: vec![0],
            observe: vec![1, 2, 0, 3, 3, 3, 3, 3],
            choose: vec![root_pick(1), root_pick(1), root_pick(1), root_pick(0)],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 15,
                adapter: folded.clone(),
                map: vec![0, 1, 2, 0, 3, 3, 3],
                reset: reset(2, 7, 4, 128, Search::Folds),
            }
        );
        assert_eq!(folded.memories * instance.candidate.states, 52);
        assert_eq!(validate(&with(&instance, folded)), Verdict::Exact);
        for (memories, tables) in [(1, 2), (2, 64), (3, 5832)] {
            assert_eq!(conforming(&instance, memories), (tables, Vec::new()));
        }
    }

    /// A Silent row from the root to Q_0 makes the root need both encodings,
    /// so each fold is `NonExact`.
    #[test]
    fn reset_absent_through_folds() {
        let mut instance = prefix_query(2, &[1, 1, 1, 1, 0, 0, 0]);
        instance.candidate.rows.push(Row {
            source: 0,
            kind: Kind::Silent { target: 9 },
        });
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Absent {
                reset: reset(2, 7, 4, 128, Search::Folds),
            }
        );
    }

    /// The depth-two fixture with input 0, so that `validate` checks
    /// receptiveness, and an H that stops with Success after the input. Each
    /// node of a tree moves one Choose row to OK or to BAD, both at memory 0.
    /// OK enables the input, and BAD is a terminal that enables no input.
    /// Thus, after the empty word, the fold of a tree fails receptiveness
    /// when some nodes move to OK and others to BAD. No tree is exact: tree
    /// 15, which moves each Choose row to OK, and tree 112, which moves each
    /// to BAD, are `NonExact`, and the other 126 folds fail receptiveness.
    /// The result is `Unreceptive` at tree 0. Tree 0 needs 91 product states,
    /// so `validate` gives `Invalid(Envelope)` for the tree. The defect is on
    /// its fold with 3 memories: OK and BAD at memory 0 have the product ids
    /// 33 and 36. Over the 126 folds, the ids are 11 * m and 12 * m for m
    /// memories: m = 3 for 98 folds, and m = 4 for 28. This pins that the ids
    /// of an `Unreceptive` defect under `Search::Folds` are product ids of
    /// the fold, not of the tree. The loop gets the fold of tree t as the
    /// witness of labelling t, which is `Exact` at tree t.
    #[test]
    fn reset_reports_an_unreceptive_fold() {
        let mut instance = prefix_query(2, &[1, 1, 1, 1, 0, 0, 0]);
        instance.alphabet.inputs = 1;
        instance.canonical = plant(&[0, 0], &[None, Some(Mark::Success)], &[(0, letter(0, 1))]);
        let enabling = |memories: u16| Defect::Enabling {
            anchor: 0,
            side: Side::Candidate,
            word: Vec::new(),
            input: 0,
            enabled: 11 * memories,
            refused: 12 * memories,
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Unreceptive {
                tree: 0,
                defect: enabling(3),
                reset: reset(2, 7, 4, 128, Search::Folds),
            }
        );
        let raw = Transducer {
            memories: 7,
            init: vec![0],
            observe: vec![1, 2, 3, 4, 5, 6, 3, 3, 4, 4, 5, 5, 6, 6],
            choose: vec![root_pick(0); 7],
            receipt: Vec::new(),
        };
        assert_eq!(
            validate(&with(&instance, raw)),
            Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            })
        );
        let mut nonexact = Vec::new();
        let mut folds = [0usize; 5];
        for index in 0..128 {
            let Synthesis::Exact { tree, adapter, .. } =
                synthesize(&prefix_query(2, &digits(index, 2, 7)), CAP)
            else {
                panic!("labelling {index} has no witness");
            };
            assert_eq!(tree, index);
            let memories = adapter.memories;
            match validate(&with(&instance, adapter)) {
                Verdict::NonExact { .. } => nonexact.push(index),
                verdict => {
                    assert_eq!(verdict, Verdict::Invalid(enabling(memories as u16)));
                    folds[memories] += 1;
                }
            }
        }
        assert_eq!(nonexact, vec![15, 112]);
        assert_eq!(folds, [0, 0, 0, 98, 28]);
    }

    /// Each node of the tree needs its own encoding, so B_leaf = K = 3, and
    /// the fold of the exact tree is the tree. Only tree 21, the encodings
    /// [0, 1, 2], is exact, with 30 product states, and no reset adapter with
    /// fewer memories is exact.
    #[test]
    fn reset_identifies_prefixes() {
        let instance = prefix_identification();
        assert_eq!(instance.candidate.states, 10);
        let tree = |index: usize| Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![1, 2, 1, 1, 2, 2],
            choose: digits(index, 3, 3).into_iter().map(root_pick).collect(),
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 21,
                adapter: tree(21),
                map: vec![0, 1, 2],
                reset: reset(1, 3, 3, 27, Search::Trees),
            }
        );
        let exact: Vec<usize> = (0..27)
            .filter(|&index| validate(&with(&instance, tree(index))) == Verdict::Exact)
            .collect();
        assert_eq!(exact, vec![21]);
        for (memories, tables) in [(1, 3), (2, 144)] {
            assert_eq!(conforming(&instance, memories), (tables, Vec::new()));
        }
    }

    /// The word echo needs 2^L memories. For L = 1, the fold of tree 4 has 2.
    /// For L = 2, s = 2 and B_leaf = 3 + min(4, 3) = 6. The 16384 trees
    /// exceed the cap of 4096. With a cap of 2^14, the fold of tree 13824 has
    /// 6 memories and 54 product states and is its own quotient, and the
    /// four-memory shift register is exact with 36. No reset adapter with
    /// fewer memories is exact: 2 tables for L = 1, and 4, 256 and 46656
    /// tables for L = 2.
    #[test]
    fn reset_word_echo_needs_two_to_the_depth() {
        let one = word_echo(1);
        assert_eq!(
            synthesize(&one, CAP),
            Synthesis::Exact {
                tree: 4,
                adapter: Transducer {
                    memories: 2,
                    init: vec![0],
                    observe: vec![0, 1, 1, 1],
                    choose: vec![root_pick(0), root_pick(1)],
                    receipt: Vec::new(),
                },
                map: vec![0, 0, 1],
                reset: reset(1, 3, 2, 8, Search::Trees),
            }
        );
        assert_eq!(conforming(&one, 1), (2, Vec::new()));
        let two = word_echo(2);
        assert_eq!(two.candidate.states, 9);
        assert_eq!(
            synthesize(&two, CAP),
            Synthesis::Resource(Resource::Trees {
                trees: 16384,
                cap: CAP,
            })
        );
        let folded = Transducer {
            memories: 6,
            init: vec![0],
            observe: vec![1, 2, 0, 3, 4, 5, 3, 3, 4, 4, 5, 5],
            choose: [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1].map(root_pick).to_vec(),
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&two, 1 << 14),
            Synthesis::Exact {
                tree: 13824,
                adapter: folded.clone(),
                map: vec![0, 1, 2, 0, 3, 4, 5],
                reset: reset(2, 7, 6, 16384, Search::Trees),
            }
        );
        assert_eq!(
            minimize(&with(&two, folded.clone())),
            Minimized::Exact {
                adapter: folded,
                map: vec![0, 1, 2, 3, 4, 5],
            }
        );
        let shift = Transducer {
            memories: 4,
            init: vec![0],
            observe: vec![0, 1, 2, 3, 0, 0, 0, 0],
            choose: [0, 0, 0, 1, 1, 0, 1, 1].map(root_pick).to_vec(),
            receipt: Vec::new(),
        };
        assert_eq!(validate(&with(&two, shift)), Verdict::Exact);
        for (memories, tables) in [(1, 4), (2, 256), (3, 46656)] {
            assert_eq!(conforming(&two, memories), (tables, Vec::new()));
        }
    }

    /// `minimize` merges the memories with equal rows and equal successor
    /// classes. A one-bit register whose memory 2 copies memory 1 gives the
    /// register, and the two-bit register keeps its 4 memories. The fold of
    /// the constant depth-two instance keeps its 3 internal nodes, and its
    /// quotient has 1 memory. An input that is not `Exact` gives `Unexact`.
    #[test]
    fn minimize_quotients_an_exact_adapter() {
        let mut padded = register(1);
        padded.adapter = Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![0, 1, 0, 2, 0, 1],
            choose: vec![
                Pick {
                    encoding: 0,
                    next: 0,
                },
                Pick {
                    encoding: 1,
                    next: 1,
                },
                Pick {
                    encoding: 1,
                    next: 2,
                },
            ],
            receipt: Vec::new(),
        };
        assert_eq!(validate(&padded), Verdict::Exact);
        assert_eq!(
            minimize(&padded),
            Minimized::Exact {
                adapter: register(1).adapter,
                map: vec![0, 1, 1],
            }
        );
        let two = register(2);
        assert_eq!(
            minimize(&two),
            Minimized::Exact {
                adapter: two.adapter.clone(),
                map: vec![0, 1, 2, 3],
            }
        );
        let constant = prefix_query(2, &[0; 7]);
        let folded = Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![1, 2, 0, 0, 0, 0],
            choose: vec![root_pick(0); 3],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&constant, CAP),
            Synthesis::Exact {
                tree: 0,
                adapter: folded.clone(),
                map: vec![0, 1, 2, 0, 0, 0, 0],
                reset: reset(2, 7, 4, 128, Search::Folds),
            }
        );
        assert_eq!(
            minimize(&with(&constant, folded)),
            Minimized::Exact {
                adapter: Transducer {
                    memories: 1,
                    init: vec![0],
                    observe: vec![0, 0],
                    choose: vec![root_pick(0)],
                    receipt: Vec::new(),
                },
                map: vec![0, 0, 0],
            }
        );
        assert_eq!(
            minimize(&echo(1, vec![0, 0], &[0])),
            Minimized::Unexact(Verdict::NonExact {
                anchor: 0,
                word: vec![0],
                mismatch: Mismatch::Mark {
                    mark: Mark::Deadlock,
                    present_on: Side::Candidate,
                },
            })
        );
        assert_eq!(
            minimize(&register(3)),
            Minimized::Unexact(Verdict::Invalid(Defect::Envelope {
                side: Side::Candidate,
            }))
        );
    }

    /// Over the 128 labellings of the depth-two fixture, each gives `Exact`
    /// under `Search::Folds` at the tree of its labels. The fold has 3
    /// memories for 98 labellings and 4 for 30. Its quotient has 1, 2, 3 and
    /// 4 memories for 2, 24, 78 and 24 labellings. The smallest exact reset
    /// adapter has 1, 2, 3 and 4 memories for 2, 24, 90 and 12 labellings, so
    /// the quotient is above the minimum for 12.
    #[test]
    fn reset_folds_every_depth_two_labelling() {
        let mut folds = [0usize; 5];
        let mut quotients = [0usize; 5];
        let mut minima = [0usize; 5];
        let mut above = 0;
        for index in 0..128 {
            let instance = prefix_query(2, &digits(index, 2, 7));
            let Synthesis::Exact {
                tree,
                adapter,
                reset: found,
                ..
            } = synthesize(&instance, CAP)
            else {
                panic!("labelling {index} has no witness");
            };
            assert_eq!((tree, found.search), (index, Search::Folds));
            let fold = adapter.memories;
            let Minimized::Exact { adapter, .. } = minimize(&with(&instance, adapter)) else {
                panic!("labelling {index} has no quotient");
            };
            let quotient = adapter.memories;
            let least = (1..fold)
                .find(|&memories| !conforming(&instance, memories).1.is_empty())
                .unwrap_or(fold);
            folds[fold] += 1;
            quotients[quotient] += 1;
            minima[least] += 1;
            above += usize::from(quotient > least);
        }
        assert_eq!(folds, [0, 0, 0, 98, 30]);
        assert_eq!(quotients, [0, 2, 24, 78, 24]);
        assert_eq!(minima, [0, 2, 24, 90, 12]);
        assert_eq!(above, 12);
    }

    /// The tree adapter of prefix depth one with the encodings of `index`,
    /// in base 3 with the root digit least significant.
    fn depth_one_tree(index: usize, encodings: usize) -> Transducer {
        Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![1, 2, 1, 1, 2, 2],
            choose: digits(index, encodings, 3)
                .into_iter()
                .map(root_pick)
                .collect(),
            receipt: Vec::new(),
        }
    }

    /// A different action policy saves a memory. The allowed sets {0, 1},
    /// {1, 2} and {2} give `Exact` at tree 21 of 27, the encodings
    /// [0, 1, 2]. They differ, so the fold is the tree, and its quotient
    /// keeps 3 memories. Trees 21, 22, 24 and 25 are exact. Tree 24,
    /// [0, 2, 2], lets both prefixes share the encoding 2, and its quotient
    /// has 2 memories. 12 of the 144 two-memory reset adapters are exact,
    /// among them a table whose root also answers prefix 0, and none of the
    /// 3 one-memory adapters. The minimum is 2, below the fold and the
    /// quotient of the witness.
    #[test]
    fn reset_policy_choice_saves_a_memory() {
        let instance = allowed_sets([&[0, 1], &[1, 2], &[2]]);
        let tree = |index| depth_one_tree(index, 3);
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 21,
                adapter: tree(21),
                map: vec![0, 1, 2],
                reset: reset(1, 3, 3, 27, Search::Trees),
            }
        );
        assert_eq!(
            minimize(&with(&instance, tree(21))),
            Minimized::Exact {
                adapter: tree(21),
                map: vec![0, 1, 2],
            }
        );
        let exact: Vec<usize> = (0..27)
            .filter(|&index| validate(&with(&instance, tree(index))) == Verdict::Exact)
            .collect();
        assert_eq!(exact, vec![21, 22, 24, 25]);
        let shared = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![1, 1, 1, 1],
            choose: vec![root_pick(0), root_pick(2)],
            receipt: Vec::new(),
        };
        assert_eq!(
            minimize(&with(&instance, tree(24))),
            Minimized::Exact {
                adapter: shared,
                map: vec![0, 1, 1],
            }
        );
        let back = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![0, 1, 0, 0],
            choose: vec![root_pick(1), root_pick(2)],
            receipt: Vec::new(),
        };
        let (tables, two) = conforming(&instance, 2);
        assert_eq!((tables, two.len()), (144, 12));
        assert!(two.contains(&back));
        assert_eq!(conforming(&instance, 1), (3, Vec::new()));
    }

    /// The allowed sets {0, 1}, {1, 2} and {0, 2} meet in pairs, but no
    /// encoding is in all three, so pairwise compatibility does not give one
    /// memory. The result is `Exact` at tree 3 of 27, the encodings
    /// [0, 1, 0]: prefix 1 has the row of the root, so the fold has 2
    /// memories (map [0, 1, 0]), and it is its own quotient. Eight trees and
    /// 24 of the 144 two-memory reset adapters are exact, and none of the 3
    /// one-memory adapters.
    #[test]
    fn reset_setwise_sets_need_two_memories() {
        let instance = allowed_sets([&[0, 1], &[1, 2], &[0, 2]]);
        let folded = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![1, 0, 1, 1],
            choose: vec![root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 3,
                adapter: folded.clone(),
                map: vec![0, 1, 0],
                reset: reset(1, 3, 3, 27, Search::Trees),
            }
        );
        assert_eq!(
            minimize(&with(&instance, folded.clone())),
            Minimized::Exact {
                adapter: folded,
                map: vec![0, 1],
            }
        );
        let exact: Vec<usize> = (0..27)
            .filter(|&index| validate(&with(&instance, depth_one_tree(index, 3))) == Verdict::Exact)
            .collect();
        assert_eq!(exact, vec![3, 4, 6, 7, 21, 22, 24, 25]);
        let (tables, two) = conforming(&instance, 2);
        assert_eq!((tables, two.len()), (144, 24));
        assert_eq!(conforming(&instance, 1), (3, Vec::new()));
    }

    /// Correlated lanes: C observes delivery 0 or 1 into one Choose row, and
    /// encoding u emits letter u and ends with `Success`. H admits each
    /// letter. States: R 0, Q 1, `L_0` 2, `L_1` 3, T 4.
    fn correlated() -> Instance {
        let observe = |delivery, target| Kind::Observe { delivery, target };
        let h = plant(
            &[0, 0],
            &[None, Some(Mark::Success)],
            &[(0, letter(0, 1)), (0, letter(1, 1))],
        );
        let c = plant(
            &[2, 1, 0, 0, 0],
            &[None, None, None, None, Some(Mark::Success)],
            &[
                (0, observe(0, 1)),
                (0, observe(1, 1)),
                (
                    1,
                    Kind::Choose {
                        view: 0,
                        private: 0,
                        targets: vec![2, 3],
                    },
                ),
                (2, letter(0, 4)),
                (3, letter(1, 4)),
            ],
        );
        let mut instance = plain(2, 0, h, c);
        instance.alphabet = Alphabet {
            letters: 2,
            inputs: 0,
            encodings: 2,
            privates: 1,
            views: 1,
            deliveries: 2,
            receipts: 0,
            initial_views: 1,
        };
        instance.adapter = Transducer {
            memories: 1,
            init: vec![0],
            observe: vec![0, 0],
            choose: vec![root_pick(0)],
            receipt: Vec::new(),
        };
        instance
    }

    /// Each delivery of the correlated lanes allows each encoding, but the
    /// two deliveries need different encodings. Each one-memory table is
    /// `NonExact` at the empty word with the other letter on H only: the
    /// coverage half of exactness. Trees 2 to 5 of 8 are exact, two policies
    /// with a free root encoding. Tree 2 gives a 2-memory fold (map
    /// [0, 1, 0]), its own quotient, and 16 of the 64 two-memory reset
    /// adapters are exact.
    #[test]
    fn reset_correlated_lanes_need_two_memories() {
        let instance = correlated();
        for (encoding, missing) in [(0, 1), (1, 0)] {
            let mut one = instance.clone();
            one.adapter.choose = vec![root_pick(encoding)];
            assert_eq!(
                validate(&one),
                Verdict::NonExact {
                    anchor: 0,
                    word: Vec::new(),
                    mismatch: Mismatch::Letter {
                        letter: missing,
                        present_on: Side::Canonical,
                    },
                }
            );
        }
        let folded = Transducer {
            memories: 2,
            init: vec![0],
            observe: vec![1, 0, 1, 1],
            choose: vec![root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 2,
                adapter: folded.clone(),
                map: vec![0, 1, 0],
                reset: reset(1, 3, 2, 8, Search::Trees),
            }
        );
        assert_eq!(
            minimize(&with(&instance, folded.clone())),
            Minimized::Exact {
                adapter: folded,
                map: vec![0, 1],
            }
        );
        let exact: Vec<usize> = (0..8)
            .filter(|&index| validate(&with(&instance, depth_one_tree(index, 2))) == Verdict::Exact)
            .collect();
        assert_eq!(exact, vec![2, 3, 4, 5]);
        let (tables, two) = conforming(&instance, 2);
        assert_eq!((tables, two.len()), (64, 16));
        assert_eq!(conforming(&instance, 1), (2, Vec::new()));
    }

    /// An unread output saves a memory. The first-bit echo queries only the
    /// leaves of the depth-two fixture: 00 and 01 need encoding 0, and 10
    /// and 11 need 1. The result is `Exact` at tree 96 of 128 under
    /// `Search::Folds`, whose internal nodes encode 0. The fold has 4
    /// memories (map [0, 1, 2, 0, 0, 3, 3]) and is its own quotient. No run
    /// reads the encoding of an internal node, so the adapter that keeps the
    /// first bit is exact with 3 memories. 84 of the 5832 three-memory reset
    /// adapters are exact, and none of the 2 and 64 smaller ones: the minimum
    /// is 3. Over the 2187 labellings with a label or `None` per word, the
    /// quotient of the fold is above the minimum on 1135. That sweep takes
    /// about 12 s in a debug build, so it is not a test.
    #[test]
    fn reset_first_bit_echo_saves_a_memory() {
        let instance = partial_query(&[None, None, None, Some(0), Some(0), Some(1), Some(1)]);
        assert_eq!(instance.candidate.states, 14);
        let folded = Transducer {
            memories: 4,
            init: vec![0],
            observe: vec![1, 2, 0, 0, 3, 3, 3, 3],
            choose: vec![root_pick(0), root_pick(0), root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        assert_eq!(
            synthesize(&instance, CAP),
            Synthesis::Exact {
                tree: 96,
                adapter: folded.clone(),
                map: vec![0, 1, 2, 0, 0, 3, 3],
                reset: reset(2, 7, 4, 128, Search::Folds),
            }
        );
        assert_eq!(
            minimize(&with(&instance, folded.clone())),
            Minimized::Exact {
                adapter: folded,
                map: vec![0, 1, 2, 3],
            }
        );
        let keep = Transducer {
            memories: 3,
            init: vec![0],
            observe: vec![1, 2, 1, 1, 2, 2],
            choose: vec![root_pick(0), root_pick(0), root_pick(1)],
            receipt: Vec::new(),
        };
        let (tables, three) = conforming(&instance, 3);
        assert_eq!((tables, three.len()), (5832, 84));
        assert!(three.contains(&keep));
        for (memories, tables) in [(1, 2), (2, 64)] {
            assert_eq!(conforming(&instance, memories), (tables, Vec::new()));
        }
    }

    /// A census cap for [`least`]: above the 2 + 64 + 5832 tables below the
    /// depth-two minima and the 4 + 256 + 46656 + 45352 validations of the
    /// word echo at L = 2.
    const LEAST_CAP: usize = 1 << 17;

    /// The census levels with these memories, tables and unreceptive
    /// tables.
    fn levels(counts: &[(usize, usize, usize)]) -> Vec<Census> {
        counts
            .iter()
            .map(|&(memories, tables, unreceptive)| Census {
                memories,
                tables,
                unreceptive,
            })
            .collect()
    }

    /// The invariants of a [`least`] witness, for `Exact` and `Bounded`: a
    /// reset table with the stated memories, for which `validate` gives
    /// `Exact`; one census level per memory count below the lower end, with
    /// its full table count; `map` as the run of the witness over the tree;
    /// `tree` as its policy; and a separated set with as many
    /// representatives as the minimum.
    fn least_invariants(instance: &Instance, outcome: &Least) {
        let (memories, lower, adapter, tree, map, census, reset) = match outcome {
            Least::Exact {
                memories,
                adapter,
                tree,
                map,
                census,
                separation,
                reset,
                ..
            } => {
                if let Some(found) = separation {
                    assert_eq!(found.representatives.len(), *memories);
                }
                (*memories, *memories, adapter, *tree, map, census, reset)
            }
            Least::Bounded {
                lower,
                upper,
                adapter,
                tree,
                map,
                census,
                reset,
                ..
            } => (*upper, *lower, adapter, *tree, map, census, reset),
            Least::Synthesis(_) | Least::Inconsistent { .. } => return,
        };
        let alphabet = instance.alphabet;
        let cuts = alphabet.deliveries + alphabet.receipts;
        let s = alphabet.views * alphabet.privates;
        assert_eq!(adapter.memories, memories);
        assert!(adapter.init.iter().all(|&memory| memory == 0));
        assert!(adapter.choose.iter().all(|pick| pick.next == 0));
        assert_eq!(validate(&with(instance, adapter.clone())), Verdict::Exact);
        assert_eq!(census.len(), lower - 1);
        for (index, level) in census.iter().enumerate() {
            let k = index + 1;
            let tables = k.pow((k * cuts) as u32) * alphabet.encodings.pow((k * s) as u32);
            assert_eq!((level.memories, level.tables), (k, tables));
        }
        assert_eq!((map.len(), map[0]), (reset.nodes, 0));
        for node in 1..reset.nodes {
            let (parent, cut) = ((node - 1) / cuts, (node - 1) % cuts);
            let memory = usize::from(map[parent]);
            let next = if cut < alphabet.deliveries {
                adapter.observe[memory * alphabet.deliveries + cut]
            } else {
                adapter.receipt[memory * alphabet.receipts + cut - alphabet.deliveries]
            };
            assert_eq!(map[node], next);
        }
        let policy = digits(tree, alphabet.encodings, reset.nodes * s);
        for (entry, &encoding) in policy.iter().enumerate() {
            let memory = usize::from(map[entry / s]);
            assert_eq!(adapter.choose[memory * s + entry % s].encoding, encoding);
        }
    }

    /// `least` gives the minima of `reset_folds_every_depth_two_labelling`
    /// without `conforming`. Over the 128 complete depth-two labellings, the
    /// minimum is 1, 2, 3 and 4 memories for 2, 24, 90 and 12. The witness
    /// is the fold for 84, its quotient for 32 and the contraction for 12,
    /// and the census refutes 76764 tables in all. `contract` applies to
    /// each labelling: the forced profile is the labelling, and the
    /// separated set has as many representatives as the minimum, with 366
    /// experiments in all. Over the 2187 labellings with a label or `None`
    /// per word, the minimum is 1, 2, 3 and 4 memories for 255, 1136, 776
    /// and 20; the census finds a table below the witness on 1123; and
    /// `contract` applies to the 128 complete ones and refuses 1539 with
    /// `Unread` and 520 with `Open`. That sweep takes about 2 s in a debug
    /// build, so it is not a test.
    #[test]
    fn least_reproduces_the_depth_two_minima() {
        let mut minima = [0usize; 5];
        let mut sources = [0usize; 4];
        let mut refuted = 0;
        let mut experiments = 0;
        for index in 0..128 {
            let labels = digits(index, 2, 7);
            let instance = prefix_query(2, &labels);
            let outcome = least(&instance, LEAST_CAP);
            least_invariants(&instance, &outcome);
            let Least::Exact {
                memories,
                source,
                census,
                separation: Some(found),
                ..
            } = outcome
            else {
                panic!("labelling {index} has no certified minimum");
            };
            minima[memories] += 1;
            sources[source as usize] += 1;
            refuted += census.iter().map(|level| level.tables).sum::<usize>();
            let Contracted::Exact {
                adapter,
                profile,
                separation,
                ..
            } = contract(&instance, LEAST_CAP)
            else {
                panic!("labelling {index} has no contraction");
            };
            assert_eq!((adapter.memories, profile), (memories, labels));
            assert_eq!(separation, found);
            experiments += separation.experiments.len();
        }
        assert_eq!(minima, [0, 2, 24, 90, 12]);
        assert_eq!(sources, [84, 32, 12, 0]);
        assert_eq!((refuted, experiments), (76764, 366));
    }

    /// The census finds a table below the witness. Policy choice: the fold
    /// and its quotient have 3 memories, and the minimum 2 is the first
    /// exact two-memory table of `conforming`, at tree 22, the encodings
    /// (1, 1, 2). First-bit echo: the fold has 4 memories, and the minimum
    /// 3 is at tree 100. Crossed lanes: the fold has 4 memories, and the
    /// minimum 2 is at tree 34. For the setwise sets, the correlated lanes
    /// and prefix identification, the fold is the minimum, and only prefix
    /// identification has a separated set: e, 0 and 1.
    #[test]
    fn least_saves_a_memory_below_the_witness() {
        let policy = allowed_sets([&[0, 1], &[1, 2], &[2]]);
        let first_bit = partial_query(&[None, None, None, Some(0), Some(0), Some(1), Some(1)]);
        let cases = [
            (
                policy.clone(),
                2,
                Source::Census,
                22,
                levels(&[(1, 3, 0)]),
                None,
            ),
            (
                first_bit,
                3,
                Source::Census,
                100,
                levels(&[(1, 2, 0), (2, 64, 0)]),
                None,
            ),
            (crossed(), 2, Source::Census, 34, levels(&[(1, 2, 0)]), None),
            (
                allowed_sets([&[0, 1], &[1, 2], &[0, 2]]),
                2,
                Source::Fold,
                3,
                levels(&[(1, 3, 0)]),
                None,
            ),
            (correlated(), 2, Source::Fold, 2, levels(&[(1, 2, 0)]), None),
            (
                prefix_identification(),
                3,
                Source::Fold,
                21,
                levels(&[(1, 3, 0), (2, 144, 0)]),
                Some(vec![0, 1, 2]),
            ),
        ];
        for (instance, minimum, origin, policy_tree, counts, words) in cases {
            let outcome = least(&instance, LEAST_CAP);
            least_invariants(&instance, &outcome);
            let Least::Exact {
                memories,
                tree,
                source,
                census,
                separation,
                ..
            } = outcome
            else {
                panic!("no minimum: {outcome:?}");
            };
            assert_eq!((memories, source, tree), (minimum, origin, policy_tree));
            assert_eq!(census, counts);
            assert_eq!(separation.map(|found| found.representatives), words);
        }
        let Least::Exact { adapter, .. } = least(&policy, LEAST_CAP) else {
            panic!("policy choice has no minimum");
        };
        assert_eq!(adapter, conforming(&policy, 2).1[0]);
    }

    /// A cap gives an interval. The word echo at L = 2 has a 6-memory fold.
    /// With a cap of 2^14, the census refutes the 4 and 256 tables with 1
    /// and 2 memories and stops among the 46656 with 3: `Bounded` [3, 6].
    /// With 2^17, it refutes each table with 3 memories and finds an exact
    /// table with 4 at validation 92268, tree 13879. The one-shot label with
    /// r = 4 has a 4-memory fold, and with 2^17 the census stops among the
    /// 34012224 tables with 3 memories: `Bounded` [3, 4]. With 2^26 it
    /// gives `Exact` 4 after about 17 s in a release build, so that run is
    /// not a test.
    #[test]
    fn least_bounds_at_the_cap() {
        let echo = word_echo(2);
        let outcome = least(&echo, 1 << 14);
        least_invariants(&echo, &outcome);
        let Least::Bounded {
            lower: 3,
            upper: 6,
            tree: 13824,
            source: Source::Fold,
            census,
            stop,
            ..
        } = outcome
        else {
            panic!("word echo at 2^14: {outcome:?}");
        };
        assert_eq!(census, levels(&[(1, 4, 0), (2, 256, 0)]));
        assert_eq!(
            stop,
            Stop::Cap {
                memories: 3,
                tables: 46656,
                cap: 1 << 14,
            }
        );
        let outcome = least(&echo, LEAST_CAP);
        least_invariants(&echo, &outcome);
        let Least::Exact {
            memories: 4,
            tree: 13879,
            source: Source::Census,
            census,
            ..
        } = outcome
        else {
            panic!("word echo at 2^17: {outcome:?}");
        };
        assert_eq!(census, levels(&[(1, 4, 0), (2, 256, 0), (3, 46656, 0)]));
        let label = label_register(4);
        let outcome = least(&label, LEAST_CAP);
        least_invariants(&label, &outcome);
        let Least::Bounded {
            lower: 3,
            upper: 4,
            tree: 912,
            source: Source::Fold,
            census,
            stop,
            ..
        } = outcome
        else {
            panic!("label 4 at 2^17: {outcome:?}");
        };
        assert_eq!(census, levels(&[(1, 4, 0), (2, 4096, 0)]));
        assert_eq!(
            stop,
            Stop::Cap {
                memories: 3,
                tables: 34012224,
                cap: LEAST_CAP,
            }
        );
    }

    /// Without a witness, `least` gives the outcome of `synthesize` and runs
    /// no census: `Absent` for the two-bit register, `Outside` at row 6 for
    /// the public window, and `Resource(Trees)` for the one-bit register
    /// with a cap of 4.
    #[test]
    fn least_passes_synthesis_through() {
        assert_eq!(
            least(&register(2), LEAST_CAP),
            Least::Synthesis(Synthesis::Absent {
                reset: reset(1, 3, 2, 8, Search::Trees),
            })
        );
        assert_eq!(
            least(&window_register(1), LEAST_CAP),
            Least::Synthesis(Synthesis::Outside(Gate::Cycle { row: 6 }))
        );
        assert_eq!(
            least(&register(1), 4),
            Least::Synthesis(Synthesis::Resource(Resource::Trees { trees: 8, cap: 4 }))
        );
    }

    /// `contract` on the depth-two fixture `1111000`: each choose entry
    /// is forced, and the contraction is the 4-memory fold of tree 15 (map
    /// [0, 1, 2, 0, 3, 3, 3]). Six experiments separate the representatives
    /// e, 0, 1 and 01 (nodes 0, 1, 2 and 4), as in the Lean regression
    /// `Separation.le_four_of_1111000`, so no exact adapter has fewer than 4
    /// memories. Prefix identification gives 3 memories, with the
    /// representatives e, 0 and 1 separated at the empty suffix. A cap below
    /// the 7 tree nodes gives `Resource::Nodes`.
    #[test]
    fn contract_certifies_the_fixture() {
        let experiment = |first, second, suffix: &[u16], encodings| Experiment {
            first,
            second,
            suffix: suffix.to_vec(),
            argument: 0,
            encodings,
        };
        let fixture = prefix_query(2, &[1, 1, 1, 1, 0, 0, 0]);
        let mut choose = vec![root_pick(1); 3];
        choose.push(root_pick(0));
        assert_eq!(
            contract(&fixture, LEAST_CAP),
            Contracted::Exact {
                adapter: Transducer {
                    memories: 4,
                    init: vec![0],
                    observe: vec![1, 2, 0, 3, 3, 3, 3, 3],
                    choose,
                    receipt: Vec::new(),
                },
                map: vec![0, 1, 2, 0, 3, 3, 3],
                profile: vec![1, 1, 1, 1, 0, 0, 0],
                separation: Separation {
                    representatives: vec![0, 1, 2, 4],
                    experiments: vec![
                        experiment(0, 1, &[1], [1, 0]),
                        experiment(0, 2, &[0], [1, 0]),
                        experiment(0, 4, &[], [1, 0]),
                        experiment(1, 2, &[0], [1, 0]),
                        experiment(1, 4, &[], [1, 0]),
                        experiment(2, 4, &[], [1, 0]),
                    ],
                },
            }
        );
        assert_eq!(
            contract(&prefix_identification(), LEAST_CAP),
            Contracted::Exact {
                adapter: depth_one_tree(21, 3),
                map: vec![0, 1, 2],
                profile: vec![0, 1, 2],
                separation: Separation {
                    representatives: vec![0, 1, 2],
                    experiments: vec![
                        experiment(0, 1, &[], [0, 1]),
                        experiment(0, 2, &[], [0, 2]),
                        experiment(1, 2, &[], [1, 2]),
                    ],
                },
            }
        );
        assert_eq!(
            contract(&fixture, 6),
            Contracted::Resource(Resource::Nodes { nodes: 7, cap: 6 })
        );
    }

    /// `contract` applies only at a complete forced horizon. The policy
    /// choice and the setwise sets allow two encodings at the root: `Open`.
    /// No run of the correlated lanes or of the first-bit echo reads the
    /// root entry: `Unread`. A run of the one-bit register reads entry 1
    /// only after a Choose row, and the rule misses it: `Unread`. With no
    /// allowed encoding at prefix 0, each encoding of entry 1 is refused:
    /// `Conflict`, and `least` passes `Absent` through.
    #[test]
    fn contract_refuses_free_rows() {
        let none = allowed_sets([&[0], &[], &[2]]);
        let cases = [
            (
                allowed_sets([&[0, 1], &[1, 2], &[2]]),
                Refusal::Open {
                    entry: 0,
                    allowed: 2,
                },
            ),
            (
                allowed_sets([&[0, 1], &[1, 2], &[0, 2]]),
                Refusal::Open {
                    entry: 0,
                    allowed: 2,
                },
            ),
            (correlated(), Refusal::Unread { entry: 0 }),
            (
                partial_query(&[None, None, None, Some(0), Some(0), Some(1), Some(1)]),
                Refusal::Unread { entry: 0 },
            ),
            (register(1), Refusal::Unread { entry: 1 }),
            (none.clone(), Refusal::Conflict { entry: 1 }),
        ];
        for (instance, refusal) in cases {
            assert_eq!(contract(&instance, LEAST_CAP), Contracted::Refused(refusal));
        }
        assert_eq!(
            least(&none, LEAST_CAP),
            Least::Synthesis(Synthesis::Absent {
                reset: reset(1, 3, 3, 27, Search::Trees),
            })
        );
    }
}
