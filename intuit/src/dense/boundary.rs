//! One shared Boolean formula decides the bad-assignment predicate of a whole boundary.
//!
//! The formula has one atom per boundary bit, ordered by pending world and then
//! explicit implication. Its nodes follow `MinervaOrder.IntuitionisticBoundaryCircuit`
//! exactly: two constants, one reconstruction block per formula node and observed world,
//! then local-law, inclusion, and excluded-profile detectors, then the final conjunction.
//! The root is true exactly at the assignments with the wrong root value and no admitted
//! defect. A hinted refutation of its asserted classical CNF proves the requested claim
//! when every excluded record is unrealizable.

use super::{
    DenseClaim, DenseExclusion, DenseExclusions, DenseSaturation, count_implications,
    count_pending, preflight,
};
use crate::{
    Budget, Cnf, EncodingError, Formula, FrontierQuery, LimitKind, Limits, Literal, Node, Refusal,
    RupError, RupStep, bound,
};

/// A failed certification grants no receipt or opposite claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum BoundaryError {
    /// An execution limit is insufficient.
    #[error("boundary certification refused: {0}")]
    Refused(Refusal),
    /// Encoding the boundary formula failed.
    #[error("boundary encoding failed: {0}")]
    Encoding(EncodingError),
    /// Proof admission or replay failed.
    #[error("boundary refutation failed: {0}")]
    Proof(RupError),
    /// The assumption row does not cover exactly the boundary bits.
    #[error("assumptions cover {actual} cells; {expected} boundary bits")]
    AssumptionLength {
        /// Boundary bit count.
        expected: usize,
        /// Supplied cell count.
        actual: usize,
    },
    /// A boundary bit was assumed true.
    #[error("boundary bit {position} was assumed")]
    Assumption {
        /// Assumed atom position.
        position: usize,
    },
}

impl From<Refusal> for BoundaryError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<EncodingError> for BoundaryError {
    fn from(error: EncodingError) -> Self {
        Self::Encoding(error)
    }
}

impl From<RupError> for BoundaryError {
    fn from(error: RupError) -> Self {
        Self::Proof(error)
    }
}

/// Exact dimensions of the boundary formula for one subject and exclusion table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryLayout {
    atoms: usize,
    implications: usize,
    pending_worlds: usize,
    records: usize,
    nodes: usize,
    work: usize,
}

impl BoundaryLayout {
    /// Boundary bits: `pending_worlds * implications`.
    #[must_use]
    pub const fn atoms(self) -> usize {
        self.atoms
    }

    /// Explicit implication nodes of the formula, including unused ones.
    #[must_use]
    pub const fn implications(self) -> usize {
        self.implications
    }

    /// Observed rows without an exhaustion declaration.
    #[must_use]
    pub const fn pending_worlds(self) -> usize {
        self.pending_worlds
    }

    /// Present exclusion records the formula tests at every observed world.
    #[must_use]
    pub const fn records(self) -> usize {
        self.records
    }

    /// Node count of the boundary formula.
    #[must_use]
    pub const fn nodes(self) -> usize {
        self.nodes
    }

    /// Complete work of writing the formula, including its sizing scans.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

/// Untrusted hinted refutation tables for one boundary formula.
#[derive(Clone, Copy, Debug)]
pub struct BoundaryProof<'p> {
    /// Candidate-literal and hint partitions.
    pub steps: &'p [RupStep],
    /// Candidate literal occurrences.
    pub literals: &'p [Literal],
    /// One-based clause references.
    pub hints: &'p [usize],
}

/// Caller-owned encoding and replay storage for one certification.
#[derive(Debug)]
pub struct BoundaryScratch<'b, 'a, 't> {
    /// Exclusive clause ends of the encoded formula.
    pub ends: &'b mut [usize],
    /// Literal occurrences of the encoded formula.
    pub literals: &'b mut [Literal],
    /// One partial assignment per compiled variable.
    pub assignments: &'a mut [Option<bool>],
    /// One rollback entry per compiled variable.
    pub trail: &'t mut [usize],
}

/// The boundary formula of one subject, claim, and exclusion table, in caller storage.
///
/// The formula is valid by construction: every operand precedes its user and every
/// atom lies below `layout().atoms()`. It is a classical circuit; intuitionistic
/// evaluation of it has no meaning. Writing it grants no logical result.
///
/// ```compile_fail
/// use intuit::{DenseClaim, FrontierQuery, Limits, Node};
/// fn overwrite(subject: FrontierQuery<'_, '_, '_>, storage: &mut [Node], limits: Limits) {
///     let formula = subject.boundary_formula(DenseClaim::Forced, storage, limits).unwrap();
///     storage[0] = Node::Top;
///     let _ = formula.formula();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct BoundaryFormula<'r, 'm, 'f, 's> {
    subject: FrontierQuery<'r, 'm, 'f>,
    claim: DenseClaim,
    layout: BoundaryLayout,
    formula: Formula<'s>,
}

/// A universal root claim proved by refuting the boundary formula.
///
/// The claim is relative to the exact immutable observation, formula, root, and the
/// unrealizability of every present exclusion record. Neither the formula storage nor
/// the proof tables are retained.
#[derive(Clone, Copy, Debug)]
pub struct BoundaryConclusion<'r, 'm, 'f> {
    subject: FrontierQuery<'r, 'm, 'f>,
    claim: DenseClaim,
    records: usize,
    work: usize,
}

struct Dims {
    worlds: usize,
    atoms: usize,
    nodes: usize,
    implications: usize,
    slots: usize,
    records: usize,
    chain: usize,
    nonlocal_base: usize,
    edge_base: usize,
    member_base: usize,
    member_slot: usize,
    final_base: usize,
}

const fn add(left: usize, right: usize) -> Result<usize, Refusal> {
    let Some(total) = left.checked_add(right) else {
        return Err(Refusal::Overflow);
    };
    Ok(total)
}

const fn mul(left: usize, right: usize) -> Result<usize, Refusal> {
    let Some(total) = left.checked_mul(right) else {
        return Err(Refusal::Overflow);
    };
    Ok(total)
}

fn dimensions(
    worlds: usize,
    atoms: usize,
    nodes: usize,
    implications: usize,
    slots: usize,
    records: usize,
) -> Result<Dims, Refusal> {
    let chain = add(mul(worlds, 4)?, 1)?;
    let recon = mul(mul(nodes, worlds)?, chain)?;
    let nonlocal = mul(mul(implications, worlds)?, 4)?;
    let edge = mul(mul(mul(worlds, worlds)?, implications)?, 3)?;
    let member_slot = add(mul(implications, 2)?, 2)?;
    let member = mul(mul(worlds, records)?, member_slot)?;
    let nonlocal_base = add(2, recon)?;
    let edge_base = add(nonlocal_base, nonlocal)?;
    let member_base = add(edge_base, edge)?;
    let final_base = add(member_base, member)?;
    Ok(Dims {
        worlds,
        atoms,
        nodes,
        implications,
        slots,
        records,
        chain,
        nonlocal_base,
        edge_base,
        member_base,
        member_slot,
        final_base,
    })
}

impl Dims {
    const fn total(&self) -> Result<usize, Refusal> {
        add(self.final_base, 8)
    }

    const fn value(&self, node: usize, world: usize) -> usize {
        2 + (node * self.worlds + world) * self.chain + self.worlds * 4
    }
}

fn count_records(
    records: Option<&[Option<DenseExclusion>]>,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let Some(table) = records else {
        return Ok((0, budget));
    };
    let mut present = 0;
    let mut slot = 0;
    while slot < table.len() {
        budget = budget.spend()?;
        if table[slot].is_some() {
            present += 1;
        }
        slot += 1;
    }
    Ok((present, budget))
}

const fn slots(records: Option<&[Option<DenseExclusion>]>) -> usize {
    match records {
        Some(table) => table.len(),
        None => 0,
    }
}

fn layout(
    subject: FrontierQuery<'_, '_, '_>,
    records: Option<&[Option<DenseExclusion>]>,
    limits: Limits,
) -> Result<BoundaryLayout, Refusal> {
    preflight(subject, limits)?;
    bound(slots(records), limits.cells, LimitKind::Cells)?;
    let dag = subject.query().formula();
    let recorded = subject.observation().reachability().rows();
    let budget = Budget {
        remaining: limits.work,
    };
    let (implications, budget) = count_implications(dag.nodes(), budget)?;
    let (pending_worlds, budget) = count_pending(recorded.prefixes(), budget)?;
    let (present, budget) = count_records(records, budget)?;
    let atoms = mul(pending_worlds, implications)?;
    bound(atoms, limits.atoms, LimitKind::Atoms)?;
    let dims = dimensions(
        recorded.worlds(),
        dag.atoms(),
        dag.nodes().len(),
        implications,
        slots(records),
        present,
    )?;
    let nodes = dims.total()?;
    bound(nodes, limits.nodes, LimitKind::Nodes)?;
    bound(nodes, limits.cells, LimitKind::Cells)?;
    let sizing = limits.work - budget.remaining;
    let atom_scans = mul(recorded.worlds(), dag.atoms())?;
    let slot_scans = mul(recorded.worlds(), slots(records))?;
    let work = add(add(add(sizing, atom_scans)?, slot_scans)?, nodes)?;
    Ok(BoundaryLayout {
        atoms,
        implications,
        pending_worlds,
        records: present,
        nodes,
        work,
    })
}

fn write_formula<'r, 'm, 'f, 's>(
    subject: FrontierQuery<'r, 'm, 'f>,
    records: Option<&[Option<DenseExclusion>]>,
    claim: DenseClaim,
    storage: &'s mut [Node],
    limits: Limits,
) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
    let sized = layout(subject, records, limits)?;
    if storage.len() < sized.nodes {
        return Err(Refusal::Storage {
            required: sized.nodes,
            available: storage.len(),
        });
    }
    bound(sized.work, limits.work, LimitKind::Work)?;
    let dag = subject.query().formula();
    let recorded = subject.observation().reachability().rows();
    let dims = dimensions(
        recorded.worlds(),
        dag.atoms(),
        dag.nodes().len(),
        sized.implications,
        slots(records),
        sized.records,
    )?;
    write(subject, claim, records, storage, &dims);
    Ok(BoundaryFormula {
        subject,
        claim,
        layout: sized,
        formula: Formula {
            atoms: sized.atoms,
            nodes: &storage[..sized.nodes],
        },
    })
}

impl<'r, 'm, 'f> FrontierQuery<'r, 'm, 'f> {
    /// Size the boundary formula with no excluded profiles.
    ///
    /// The scan charges one unit per formula node and observed row. The reported work
    /// is the complete cost of [`Self::boundary_formula`]: this scan, one unit per atom
    /// at every observed world, and one unit per node. `atoms` bounds the boundary bits;
    /// `nodes` and `cells` bound the node count. Sizing grants no formula.
    ///
    /// # Errors
    /// Refuses exceeded input limits, insufficient scan work, or unrepresentable
    /// dimensions or work.
    pub fn boundary_layout(self, limits: Limits) -> Result<BoundaryLayout, Refusal> {
        layout(self, None, limits)
    }

    /// Write the boundary formula with no excluded profiles.
    ///
    /// Without exclusions every unrealizable pending profile survives as a candidate,
    /// so a refutation may not exist even for a true claim. Admission covers dimensions,
    /// storage, and the complete work before any write; every error preserves storage.
    /// Success borrows exactly the written prefix.
    ///
    /// # Errors
    /// Has the refusal contract of [`Self::boundary_layout`], then refuses short
    /// storage or work.
    pub fn boundary_formula<'s>(
        self,
        claim: DenseClaim,
        storage: &'s mut [Node],
        limits: Limits,
    ) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
        write_formula(self, None, claim, storage, limits)
    }
}

impl<'r, 'm, 'f> DenseSaturation<'r, 'm, 'f, '_> {
    /// Size the boundary formula over this settled exclusion table.
    ///
    /// Adds one unit per table slot to the sizing scan and one unit per slot at every
    /// observed world to the complete work of [`Self::boundary_formula`].
    ///
    /// # Errors
    /// Has the contract of [`FrontierQuery::boundary_layout`]; `cells` also bounds the table.
    pub fn boundary_layout(&self, limits: Limits) -> Result<BoundaryLayout, Refusal> {
        layout(self.layout().subject(), Some(self.exclusions()), limits)
    }

    /// Write the boundary formula that treats every settled record as excluded.
    ///
    /// # Errors
    /// Has the contract of [`FrontierQuery::boundary_formula`].
    pub fn boundary_formula<'s>(
        &self,
        claim: DenseClaim,
        storage: &'s mut [Node],
        limits: Limits,
    ) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
        write_formula(
            self.layout().subject(),
            Some(self.exclusions()),
            claim,
            storage,
            limits,
        )
    }
}

impl<'r, 'm, 'f> DenseExclusions<'r, 'm, 'f, '_> {
    /// Size the boundary formula over this validated exclusion table.
    ///
    /// # Errors
    /// Has the contract of [`DenseSaturation::boundary_layout`].
    pub fn boundary_layout(&self, limits: Limits) -> Result<BoundaryLayout, Refusal> {
        layout(
            self.certificate().layout().subject(),
            Some(self.certificate().exclusions()),
            limits,
        )
    }

    /// Write the boundary formula that treats every validated record as excluded.
    ///
    /// # Errors
    /// Has the contract of [`FrontierQuery::boundary_formula`].
    pub fn boundary_formula<'s>(
        &self,
        claim: DenseClaim,
        storage: &'s mut [Node],
        limits: Limits,
    ) -> Result<BoundaryFormula<'r, 'm, 'f, 's>, Refusal> {
        write_formula(
            self.certificate().layout().subject(),
            Some(self.certificate().exclusions()),
            claim,
            storage,
            limits,
        )
    }
}

const fn write(
    subject: FrontierQuery<'_, '_, '_>,
    claim: DenseClaim,
    records: Option<&[Option<DenseExclusion>]>,
    storage: &mut [Node],
    dims: &Dims,
) {
    storage[0] = Node::Bottom;
    storage[1] = Node::Top;
    write_reconstruction(subject, storage, dims);
    write_nonlocal(subject, storage, dims);
    write_edges(subject, storage, dims);
    if let Some(table) = records {
        write_members(subject, table, storage, dims);
    }
    write_final(subject, claim, storage, dims);
}

const fn write_reconstruction(
    subject: FrontierQuery<'_, '_, '_>,
    storage: &mut [Node],
    dims: &Dims,
) {
    let nodes = subject.query().formula().nodes();
    let mut ordinal = 0;
    let mut node = 0;
    while node < dims.nodes {
        let entry = nodes[node];
        write_node_blocks(subject, node, ordinal, entry, storage, dims);
        if let Node::Imp(_, _) = entry {
            ordinal += 1;
        }
        node += 1;
    }
}

const fn write_node_blocks(
    subject: FrontierQuery<'_, '_, '_>,
    node: usize,
    ordinal: usize,
    entry: Node,
    storage: &mut [Node],
    dims: &Dims,
) {
    let headers = subject.observation().reachability().rows().prefixes();
    let mut pending = 0;
    let mut world = 0;
    while world < dims.worlds {
        let base = 2 + (node * dims.worlds + world) * dims.chain;
        let exhausted = headers[world].exhausted;
        let chained = if let Node::Imp(left, right) = entry
            && exhausted
        {
            storage[base] = Node::Top;
            write_chain(subject, world, ordinal, left, right, base, storage, dims);
            true
        } else {
            false
        };
        if !chained {
            write_padding(base, Node::Top, storage, dims);
            storage[base + dims.chain - 1] =
                value_gate(subject, world, pending, ordinal, entry, dims);
        }
        if !exhausted {
            pending += 1;
        }
        world += 1;
    }
}

const fn value_gate(
    subject: FrontierQuery<'_, '_, '_>,
    world: usize,
    pending: usize,
    ordinal: usize,
    entry: Node,
    dims: &Dims,
) -> Node {
    match entry {
        Node::Atom(atom) => {
            if subject.query().model().value(world, atom) {
                Node::Top
            } else {
                Node::Bottom
            }
        }
        Node::Bottom => Node::Bottom,
        Node::Top => Node::Top,
        Node::And(left, right) => Node::And(dims.value(left, world), dims.value(right, world)),
        Node::Or(left, right) => Node::Or(dims.value(left, world), dims.value(right, world)),
        Node::Imp(_, _) => Node::Atom(pending * dims.implications + ordinal),
    }
}

const fn write_padding(base: usize, filler: Node, storage: &mut [Node], dims: &Dims) {
    let mut slot = 0;
    while slot + 1 < dims.chain {
        storage[base + slot] = filler;
        slot += 1;
    }
}

#[allow(clippy::too_many_arguments)]
const fn write_chain(
    subject: FrontierQuery<'_, '_, '_>,
    world: usize,
    ordinal: usize,
    left: usize,
    right: usize,
    base: usize,
    storage: &mut [Node],
    dims: &Dims,
) {
    let frame = subject.query().model().frame();
    let headers = subject.observation().reachability().rows().prefixes();
    let mut pending = 0;
    let mut future = 0;
    while future < dims.worlds {
        let slot = base + 1 + future * 4;
        let exhausted = headers[future].exhausted;
        let reach = frame.relates(world, future);
        storage[slot] = if reach {
            Node::Imp(dims.value(left, future), dims.value(right, future))
        } else {
            Node::Top
        };
        storage[slot + 1] = if reach && !exhausted {
            Node::Atom(pending * dims.implications + ordinal)
        } else {
            Node::Top
        };
        storage[slot + 2] = Node::And(base + future * 4, slot);
        storage[slot + 3] = Node::And(slot + 2, slot + 1);
        if !exhausted {
            pending += 1;
        }
        future += 1;
    }
}

const fn write_nonlocal(subject: FrontierQuery<'_, '_, '_>, storage: &mut [Node], dims: &Dims) {
    let nodes = subject.query().formula().nodes();
    let mut ordinal = 0;
    let mut node = 0;
    while node < dims.nodes {
        let entry = nodes[node];
        if let Node::Imp(left, right) = entry {
            write_nonlocal_blocks(node, ordinal, left, right, storage, dims);
            ordinal += 1;
        }
        node += 1;
    }
}

const fn write_nonlocal_blocks(
    node: usize,
    ordinal: usize,
    left: usize,
    right: usize,
    storage: &mut [Node],
    dims: &Dims,
) {
    let mut world = 0;
    while world < dims.worlds {
        let block = ordinal * dims.worlds + world;
        let base = dims.nonlocal_base + block * 4;
        storage[base] = Node::And(dims.value(node, world), dims.value(left, world));
        storage[base + 1] = Node::Imp(dims.value(right, world), 0);
        storage[base + 2] = Node::And(base, base + 1);
        storage[base + 3] = Node::Or(if block == 0 { 0 } else { base - 1 }, base + 2);
        world += 1;
    }
}

const fn write_edges(subject: FrontierQuery<'_, '_, '_>, storage: &mut [Node], dims: &Dims) {
    let mut world = 0;
    while world < dims.worlds {
        write_edge_row(subject, world, storage, dims);
        world += 1;
    }
}

const fn write_edge_row(
    subject: FrontierQuery<'_, '_, '_>,
    world: usize,
    storage: &mut [Node],
    dims: &Dims,
) {
    let frame = subject.query().model().frame();
    let mut future = 0;
    while future < dims.worlds {
        write_edge_pair(
            subject,
            world,
            future,
            frame.relates(world, future),
            storage,
            dims,
        );
        future += 1;
    }
}

const fn write_edge_pair(
    subject: FrontierQuery<'_, '_, '_>,
    world: usize,
    future: usize,
    reach: bool,
    storage: &mut [Node],
    dims: &Dims,
) {
    let nodes = subject.query().formula().nodes();
    let mut ordinal = 0;
    let mut node = 0;
    while node < dims.nodes {
        let entry = nodes[node];
        if let Node::Imp(_, _) = entry {
            let block = (world * dims.worlds + future) * dims.implications + ordinal;
            let base = dims.edge_base + block * 3;
            storage[base] = if reach {
                Node::Imp(dims.value(node, future), 0)
            } else {
                Node::Bottom
            };
            storage[base + 1] = if reach {
                Node::And(dims.value(node, world), base)
            } else {
                Node::Bottom
            };
            storage[base + 2] = Node::Or(if block == 0 { 0 } else { base - 1 }, base + 1);
            ordinal += 1;
        }
        node += 1;
    }
}

const fn observed_atoms(subject: FrontierQuery<'_, '_, '_>, world: usize, atoms: usize) -> usize {
    let model = subject.query().model();
    let mut profile = 0;
    let mut atom = 0;
    while atom < atoms {
        if model.value(world, atom) {
            profile |= 1 << atom;
        }
        atom += 1;
    }
    profile
}

const fn write_members(
    subject: FrontierQuery<'_, '_, '_>,
    records: &[Option<DenseExclusion>],
    storage: &mut [Node],
    dims: &Dims,
) {
    let mut world = 0;
    while world < dims.worlds {
        write_member_row(subject, records, world, storage, dims);
        world += 1;
    }
}

const fn write_member_row(
    subject: FrontierQuery<'_, '_, '_>,
    records: &[Option<DenseExclusion>],
    world: usize,
    storage: &mut [Node],
    dims: &Dims,
) {
    let observed = observed_atoms(subject, world, dims.atoms);
    let mut record = 0;
    let mut slot = 0;
    while slot < dims.slots {
        if records[slot].is_some() {
            write_member_block(subject, world, record, slot, observed, storage, dims);
            record += 1;
        }
        slot += 1;
    }
}

#[allow(clippy::too_many_arguments)]
const fn write_member_block(
    subject: FrontierQuery<'_, '_, '_>,
    world: usize,
    record: usize,
    listed: usize,
    observed: usize,
    storage: &mut [Node],
    dims: &Dims,
) {
    let nodes = subject.query().formula().nodes();
    let block = world * dims.records + record;
    let base = dims.member_base + block * dims.member_slot;
    let mask = if dims.atoms < usize::BITS as usize {
        (1usize << dims.atoms) - 1
    } else {
        usize::MAX
    };
    storage[base] = if listed & mask == observed {
        Node::Top
    } else {
        Node::Bottom
    };
    let mut ordinal = 0;
    let mut node = 0;
    while node < dims.nodes {
        let entry = nodes[node];
        if let Node::Imp(_, _) = entry {
            let literal = base + 1 + ordinal * 2;
            let value = dims.value(node, world);
            storage[literal] = if (listed >> (dims.atoms + ordinal)) & 1 != 0 {
                Node::And(value, value)
            } else {
                Node::Imp(value, 0)
            };
            storage[literal + 1] = Node::And(base + ordinal * 2, literal);
            ordinal += 1;
        }
        node += 1;
    }
    let last = base + dims.implications * 2;
    storage[last + 1] = Node::Or(
        if block == 0 {
            0
        } else {
            base - dims.member_slot + dims.implications * 2 + 1
        },
        last,
    );
}

const fn write_final(
    subject: FrontierQuery<'_, '_, '_>,
    claim: DenseClaim,
    storage: &mut [Node],
    dims: &Dims,
) {
    let question = subject.query();
    let root = dims.value(dims.nodes - 1, question.world());
    let nonlocal = if dims.implications * dims.worlds == 0 {
        0
    } else {
        dims.edge_base - 1
    };
    let edges = if dims.worlds * dims.worlds * dims.implications == 0 {
        0
    } else {
        dims.member_base - 1
    };
    let members = if dims.worlds * dims.records == 0 {
        0
    } else {
        dims.final_base - 1
    };
    let base = dims.final_base;
    storage[base] = Node::Imp(root, 0);
    storage[base + 1] = Node::Imp(base, 0);
    storage[base + 2] = Node::Imp(nonlocal, 0);
    storage[base + 3] = Node::Imp(edges, 0);
    storage[base + 4] = Node::Imp(members, 0);
    let wrong = match claim {
        DenseClaim::Forced => base,
        DenseClaim::NotForced => base + 1,
    };
    storage[base + 5] = Node::And(wrong, base + 2);
    storage[base + 6] = Node::And(base + 3, base + 4);
    storage[base + 7] = Node::And(base + 5, base + 6);
}

fn unassumed(assumptions: &[bool], mut budget: Budget) -> Result<Budget, BoundaryError> {
    let mut position = 0;
    while position < assumptions.len() {
        budget = budget.spend()?;
        if assumptions[position] {
            return Err(BoundaryError::Assumption { position });
        }
        position += 1;
    }
    Ok(budget)
}

fn certify_encoded(
    encoded: Cnf<'_, '_>,
    proof: BoundaryProof<'_>,
    assumptions: &[bool],
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
    limits: Limits,
) -> Result<usize, BoundaryError> {
    let admitted = encoded.rup_proof(proof.steps, proof.literals, proof.hints, limits)?;
    let remaining = limits.work - admitted.admission_work();
    let refutation = admitted.check(
        assumptions,
        assignments,
        trail,
        Limits {
            work: remaining,
            ..limits
        },
    )?;
    Ok(admitted.admission_work() + refutation.work())
}

impl<'r, 'm, 'f, 's> BoundaryFormula<'r, 'm, 'f, 's> {
    /// The exact observation, formula, and root the boundary formula describes.
    #[must_use]
    pub const fn subject(&self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// The root claim whose bad assignments the formula detects.
    #[must_use]
    pub const fn claim(&self) -> DenseClaim {
        self.claim
    }

    /// Exact dimensions and the work this construction consumed.
    #[must_use]
    pub const fn layout(&self) -> BoundaryLayout {
        self.layout
    }

    /// The written classical formula over the boundary bits, ending with the bad root.
    #[must_use]
    pub const fn formula(&self) -> Formula<'s> {
        self.formula
    }

    /// Encode this formula, replay a hinted refutation of it, and issue the receipt.
    ///
    /// `assumptions` must hold one false cell per boundary bit. One allowance pays
    /// the assumption scan, the encoding, proof admission, and replay in that order,
    /// each with the remaining budget. Refusal or rejection anywhere returns no receipt.
    /// Scratch follows the encoder's and checker's frames: preflight failures preserve
    /// it, later failures may leave partial prefixes, and tails survive every outcome.
    ///
    /// # Errors
    /// Rejects an assumption row of the wrong length or with a true cell; propagates
    /// encoding, admission, and replay errors; refuses insufficient work.
    pub fn certify(
        &self,
        proof: BoundaryProof<'_>,
        assumptions: &[bool],
        scratch: BoundaryScratch<'_, '_, '_>,
        limits: Limits,
    ) -> Result<BoundaryConclusion<'r, 'm, 'f>, BoundaryError> {
        if assumptions.len() != self.layout.atoms {
            return Err(BoundaryError::AssumptionLength {
                expected: self.layout.atoms,
                actual: assumptions.len(),
            });
        }
        let budget = unassumed(
            assumptions,
            Budget {
                remaining: limits.work,
            },
        )?;
        let BoundaryScratch {
            ends,
            literals,
            assignments,
            trail,
        } = scratch;
        let encoded = self.formula.encode_cnf(
            ends,
            literals,
            Limits {
                work: budget.remaining,
                ..limits
            },
        )?;
        let after_encoding = budget.remaining - encoded.work();
        let checked = certify_encoded(
            encoded,
            proof,
            assumptions,
            assignments,
            trail,
            Limits {
                work: after_encoding,
                ..limits
            },
        )?;
        Ok(BoundaryConclusion {
            subject: self.subject,
            claim: self.claim,
            records: self.layout.records,
            work: limits.work - after_encoding + checked,
        })
    }
}

impl<'r, 'm, 'f> BoundaryConclusion<'r, 'm, 'f> {
    /// The exact observation, formula, and root.
    #[must_use]
    pub const fn subject(&self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// The proved universal claim.
    #[must_use]
    pub const fn claim(&self) -> DenseClaim {
        self.claim
    }

    /// Number of exclusion records the receipt relied on.
    #[must_use]
    pub const fn records(&self) -> usize {
        self.records
    }

    /// Charged assumption, encoding, admission, and replay work of the certification.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}
