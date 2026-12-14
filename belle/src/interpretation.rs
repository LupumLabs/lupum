//! Subject-bound finite-model interpretation of Belle's implication fragment.
//!
//! The `intuit` feature adds evaluation, not an inference rule. A named
//! [`Vocabulary`] binds both the lowered subject and its [`Model`]. A
//! [`Judgement`] retains the exact source, vocabulary, model and world; it never
//! constructs a [`Theorem`]. All answers are relative to the supplied complete
//! finite table, without asserting coverage of an external transition system.
//!
//! Each operation has its own work allowance. Lowering shares one allowance
//! across every hypothesis and the conclusion. Evaluation likewise shares one
//! allowance across the complete DAG and all premise classifications. Node and
//! evaluation storage belong to the caller. Bounded role lists and unknown-atom
//! diagnostics allocate.
//!
//! ```
//! use belle::{Formula, interpretation::{Frame, Limits, Model, Node, Subject, Truth, Vocabulary}};
//!
//! let limits = Limits { worlds: 2, atoms: 1, nodes: 1, cells: 4, work: 100 };
//! let vocabulary = Vocabulary::new(&["P"], limits)?;
//! let frame = Frame::new(2, &[true, true, false, true], limits)?;
//! let model = Model::new(vocabulary, frame, &[false, true], limits)?;
//! let source = Formula::parse("P")?;
//! let mut nodes = [Node::Top];
//! let interpreted = Subject::Formula(&source).interpret(vocabulary, &mut nodes, limits)?;
//! let answer = interpreted.query(model, 0, limits)?.evaluate(&mut [false; 2], limits)?;
//! assert_eq!(answer.truth(), Truth::Neither);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use alloc::{string::String, vec::Vec};
use core::fmt;

use crate::{Formula, MAX_ATOM_BYTES, Theorem};

pub use ::intuit::{Frame, LimitKind, Limits, Node, Refusal, Truth};

/// The role of one formula in the exact source subject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// A hypothesis in the theorem's retained first-occurrence order.
    Hypothesis(usize),
    /// The formula subject or theorem conclusion.
    Conclusion,
}

/// A rejected named interpretation, distinct from Intuit's structural checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// A vocabulary entry is not a bounded Belle atom spelling.
    Atom {
        /// Offending vocabulary position.
        position: usize,
    },
    /// The same spelling occupies two vocabulary positions.
    DuplicateAtom {
        /// Earlier vocabulary position.
        first: usize,
        /// Repeated vocabulary position.
        second: usize,
    },
    /// The source uses an atom absent from the explicit vocabulary.
    UnknownAtom {
        /// Source formula containing the atom.
        role: Role,
        /// Exact bounded source spelling.
        atom: String,
    },
    /// The model and subject have different ordered atom names.
    Vocabulary,
}

/// Validation and resource errors grant no interpretation judgement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// Named bridge validation failed.
    Bridge(Rejection),
    /// Intuit rejected the finite model or selected world.
    Intuit(::intuit::Rejection),
    /// Storage or an operation's shared resource allowance was insufficient.
    Refused(Refusal),
}

impl From<::intuit::Error> for Error {
    fn from(error: ::intuit::Error) -> Self {
        match error {
            ::intuit::Error::Rejected(rejection) => Self::Intuit(rejection),
            ::intuit::Error::Refused(refusal) => Self::Refused(refusal),
        }
    }
}

impl From<Refusal> for Error {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bridge(rejection) => write!(f, "invalid named interpretation: {rejection}"),
            Self::Intuit(rejection) => write!(f, "invalid finite interpretation: {rejection}"),
            Self::Refused(refusal) => refusal.fmt(f),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Refused(refusal) => Some(refusal),
            _ => None,
        }
    }
}

struct Budget {
    remaining: usize,
}

impl Budget {
    fn spend(&mut self) -> Result<(), Refusal> {
        if self.remaining == 0 {
            return Err(Refusal::Budget(LimitKind::Work));
        }
        self.remaining -= 1;
        Ok(())
    }
}

fn bound(actual: usize, maximum: usize, kind: LimitKind) -> Result<(), Refusal> {
    if actual > maximum {
        return Err(Refusal::Budget(kind));
    }
    Ok(())
}

/// A borrowed, unique ordered list of exact Belle atom spellings.
///
/// Positions give the named meanings of the model's valuation columns. No
/// normalization or Boolean equivalence identifies distinct spellings.
#[derive(Clone, Copy, Debug)]
pub struct Vocabulary<'a> {
    names: &'a [&'a str],
    work: usize,
}

impl<'a> Vocabulary<'a> {
    /// Validate the whole vocabulary before binding a model or source.
    ///
    /// Atoms match `[A-Za-z][A-Za-z0-9_]*`, with at most [`MAX_ATOM_BYTES`]
    /// bytes. Each entry, checked byte, and comparison with an earlier entry
    /// costs one work unit. `limits.atoms` bounds the complete list.
    pub fn new(names: &'a [&'a str], limits: Limits) -> Result<Self, Error> {
        bound(names.len(), limits.atoms, LimitKind::Atoms)?;
        let mut budget = Budget {
            remaining: limits.work,
        };
        for (position, name) in names.iter().enumerate() {
            budget.spend()?;
            let bytes = name.as_bytes();
            if bytes.is_empty() || bytes.len() > MAX_ATOM_BYTES {
                return Err(Error::Bridge(Rejection::Atom { position }));
            }
            for (index, byte) in bytes.iter().enumerate() {
                budget.spend()?;
                if !(byte.is_ascii_alphabetic()
                    || (index > 0 && (byte.is_ascii_digit() || *byte == b'_')))
                {
                    return Err(Error::Bridge(Rejection::Atom { position }));
                }
            }
            for (first, earlier) in names[..position].iter().enumerate() {
                budget.spend()?;
                if name == earlier {
                    return Err(Error::Bridge(Rejection::DuplicateAtom {
                        first,
                        second: position,
                    }));
                }
            }
        }
        Ok(Self {
            names,
            work: limits.work - budget.remaining,
        })
    }

    /// Exact names in valuation-column order.
    pub const fn names(self) -> &'a [&'a str] {
        self.names
    }

    /// Charged work used to validate this complete vocabulary.
    pub const fn work(self) -> usize {
        self.work
    }
}

/// An Intuit model retaining the explicit names of its valuation columns.
#[derive(Clone, Copy, Debug)]
pub struct Model<'a> {
    vocabulary: Vocabulary<'a>,
    model: ::intuit::Model<'a>,
}

impl<'a> Model<'a> {
    /// Validate a persistent valuation using Intuit's model checks and budget.
    ///
    /// `values` is row-major, with columns in `vocabulary` order. Frame
    /// validation is a separate operation with its own allowance.
    pub fn new(
        vocabulary: Vocabulary<'a>,
        frame: Frame<'a>,
        values: &'a [bool],
        limits: Limits,
    ) -> Result<Self, Error> {
        Ok(Self {
            vocabulary,
            model: ::intuit::Model::new(frame, vocabulary.names.len(), values, limits)?,
        })
    }

    /// The model's retained ordered atom names.
    pub const fn vocabulary(self) -> Vocabulary<'a> {
        self.vocabulary
    }

    /// The validated finite model; its raw positions still use this vocabulary.
    pub const fn finite(self) -> ::intuit::Model<'a> {
        self.model
    }
}

/// Immutable source syntax or an existing kernel theorem, without new authority.
#[derive(Clone, Copy, Debug)]
pub enum Subject<'a> {
    /// An admitted formula with no proof implied by its interpretation.
    Formula(&'a Formula),
    /// An existing theorem with every undischarged hypothesis retained.
    Theorem(&'a Theorem),
}

impl<'a> Subject<'a> {
    /// The exact source conclusion, independent of its model truth.
    pub fn conclusion(self) -> &'a Formula {
        match self {
            Self::Formula(formula) => formula,
            Self::Theorem(theorem) => theorem.conclusion(),
        }
    }

    /// Every retained hypothesis in its kernel order; empty for formula syntax.
    pub fn hypotheses(self) -> &'a [Formula] {
        match self {
            Self::Formula(_) => &[],
            Self::Theorem(theorem) => theorem.hypotheses(),
        }
    }

    /// Exact node storage for all expanded source formulas, without deduplication.
    pub fn required_nodes(self) -> usize {
        match self {
            Self::Formula(formula) => formula.node_count(),
            Self::Theorem(theorem) => {
                let hypotheses = theorem.hypotheses();
                let mut required = 0;
                let mut position = 0;
                while position < hypotheses.len() {
                    required += hypotheses[position].node_count();
                    position += 1;
                }
                required + theorem.conclusion().node_count()
            }
        }
    }

    /// Lower every hypothesis followed by the conclusion into caller storage.
    ///
    /// One work unit is charged per source node, per atom-name lookup comparison,
    /// and per emitted node validated by Intuit. `limits.nodes` bounds the total
    /// DAG, rather than each formula separately. The final root is the conclusion;
    /// all hypotheses remain evaluated earlier roots. No string is reparsed.
    ///
    /// Dimension and short-storage refusals leave storage untouched. A later
    /// error may leave a written prefix, but returns no partial interpretation.
    /// Excess storage is untouched on success and the returned prefix is borrowed
    /// immutably. The existing Belle bounds cap role-list allocations at 32.
    pub fn interpret(
        self,
        vocabulary: Vocabulary<'a>,
        storage: &'a mut [Node],
        limits: Limits,
    ) -> Result<Interpretation<'a>, Error> {
        bound(vocabulary.names.len(), limits.atoms, LimitKind::Atoms)?;
        let required = self.required_nodes();
        bound(required, limits.nodes, LimitKind::Nodes)?;
        if storage.len() < required {
            return Err(Refusal::Storage {
                required,
                available: storage.len(),
            }
            .into());
        }
        let output = &mut storage[..required];
        let mut compiler = Compiler {
            written: 0,
            budget: Budget {
                remaining: limits.work,
            },
        };
        let hypotheses = match self {
            Self::Formula(_) => 0,
            Self::Theorem(theorem) => theorem.hypotheses().len(),
        };
        let mut roots = Vec::with_capacity(hypotheses);
        let result = self.lower(vocabulary.names, output, &mut compiler, &mut roots);
        let remaining = compiler.budget.remaining;
        finish_lowering(result, self, vocabulary, output, roots, limits, remaining)
    }

    fn lower(
        self,
        names: &'a [&'a str],
        output: &mut [Node],
        compiler: &mut Compiler,
        roots: &mut Vec<usize>,
    ) -> Result<usize, Error> {
        match self {
            Self::Formula(formula) => formula.lower(names, output, compiler, Role::Conclusion),
            Self::Theorem(theorem) => {
                let hypotheses = theorem.hypotheses();
                if !hypotheses.is_empty() {
                    let result = lower_hypotheses(
                        hypotheses,
                        names,
                        output,
                        compiler,
                        roots,
                        0,
                        hypotheses.len(),
                    );
                    if lowering_failed(&result) {
                        return result;
                    }
                }
                theorem
                    .conclusion()
                    .lower(names, output, compiler, Role::Conclusion)
            }
        }
    }
}

// Callers supply nonempty intervals in at most 32 retained hypotheses.
// Left-first splitting preserves kernel order with at most six helper frames.
fn lower_hypotheses<'a>(
    hypotheses: &[Formula],
    names: &'a [&'a str],
    output: &mut [Node],
    compiler: &mut Compiler,
    roots: &mut Vec<usize>,
    start: usize,
    end: usize,
) -> Result<usize, Error> {
    let length = end - start;
    if length == 1 {
        let result = hypotheses[start].lower(names, output, compiler, Role::Hypothesis(start));
        return record_hypothesis(result, roots);
    }
    let middle = start + length / 2;
    let result = lower_hypotheses(hypotheses, names, output, compiler, roots, start, middle);
    if lowering_failed(&result) {
        return result;
    }
    lower_hypotheses(hypotheses, names, output, compiler, roots, middle, end)
}

fn record_hypothesis(result: Result<usize, Error>, roots: &mut Vec<usize>) -> Result<usize, Error> {
    let root = match result {
        Ok(root) => root,
        Err(_) => return result,
    };
    roots.push(root);
    Ok(root)
}

enum LoweringStatus {
    Complete,
    Failed,
}

fn lowering_status(result: &Result<usize, Error>) -> LoweringStatus {
    match result {
        Ok(_) => LoweringStatus::Complete,
        Err(_) => LoweringStatus::Failed,
    }
}

fn lowering_failed(result: &Result<usize, Error>) -> bool {
    matches!(lowering_status(result), LoweringStatus::Failed)
}

fn into_lowering_error(result: Result<usize, Error>) -> Error {
    result.err().unwrap()
}

fn finish_lowering<'a>(
    result: Result<usize, Error>,
    subject: Subject<'a>,
    vocabulary: Vocabulary<'a>,
    nodes: &'a [Node],
    roots: Vec<usize>,
    limits: Limits,
    remaining: usize,
) -> Result<Interpretation<'a>, Error> {
    if lowering_failed(&result) {
        // Consume the whole error-bearing result after the guarded test.
        return Err(into_lowering_error(result));
    }
    let formula = ::intuit::Formula::new(
        vocabulary.names.len(),
        nodes,
        Limits {
            work: remaining,
            ..limits
        },
    )?;
    Ok(Interpretation {
        subject,
        vocabulary,
        formula,
        roots,
        work: limits.work - remaining + nodes.len(),
    })
}

pub(crate) struct Compiler {
    written: usize,
    budget: Budget,
}

pub(crate) enum AtomLookup {
    Found(usize),
    Unknown,
    Refused,
}

fn atom_matches<'a>(names: &'a [&'a str], name: &str, position: usize) -> bool {
    str::eq(name, names[position])
}

fn atom_match_result(matched: bool, position: usize) -> AtomLookup {
    if matched {
        AtomLookup::Found(position)
    } else {
        AtomLookup::Unknown
    }
}

// Half-open intervals preserve ordered comparisons; only leaves spend work.
// Bounds stay within names.len(), with at most usize::BITS + 1 helper frames.
fn atom_position<'a>(
    names: &'a [&'a str],
    name: &str,
    start: usize,
    end: usize,
    remaining: usize,
) -> (AtomLookup, usize) {
    if start == end {
        return (AtomLookup::Unknown, remaining);
    }
    let length = end - start;
    if length == 1 {
        if remaining == 0 {
            return (AtomLookup::Refused, remaining);
        }
        let result = atom_match_result(atom_matches(names, name, start), start);
        return (result, remaining - 1);
    }
    let middle = start + length / 2;
    let (result, remaining) = atom_position(names, name, start, middle, remaining);
    match result {
        AtomLookup::Unknown => atom_position(names, name, middle, end, remaining),
        _ => (result, remaining),
    }
}

impl Compiler {
    pub(crate) fn spend(&mut self) -> Result<(), Refusal> {
        self.budget.spend()
    }

    pub(crate) fn atom<'a>(&mut self, names: &'a [&'a str], name: &str) -> AtomLookup {
        let length = names.len();
        let (result, remaining) = atom_position(names, name, 0, length, self.budget.remaining);
        self.budget.remaining = remaining;
        result
    }

    pub(crate) fn emit(&mut self, storage: &mut [Node], node: Node) -> usize {
        let position = self.written;
        storage[position] = node;
        self.written += 1;
        position
    }
}

pub(crate) fn unknown_atom(name: &str, role: Role) -> Error {
    Error::Bridge(Rejection::UnknownAtom {
        role,
        atom: String::from(name),
    })
}

/// A validated DAG retaining its exact named source and all hypothesis roots.
#[derive(Debug)]
pub struct Interpretation<'a> {
    subject: Subject<'a>,
    vocabulary: Vocabulary<'a>,
    formula: ::intuit::Formula<'a>,
    roots: Vec<usize>,
    work: usize,
}

impl<'a> Interpretation<'a> {
    /// The exact immutable source, including every open hypothesis.
    pub const fn subject(&self) -> Subject<'a> {
        self.subject
    }

    /// Exact names assigned to the lowered atom positions.
    pub const fn vocabulary(&self) -> Vocabulary<'a> {
        self.vocabulary
    }

    /// The validated complete DAG, whose final root is the source conclusion.
    pub const fn formula(&self) -> ::intuit::Formula<'a> {
        self.formula
    }

    /// Total charged lowering and Intuit-admission work across the whole subject.
    pub const fn work(&self) -> usize {
        self.work
    }

    /// Bind this exact subject to a compatible named model and selected world.
    ///
    /// `limits.atoms` bounds the vocabulary; each ordered name comparison costs
    /// one work unit. Intuit then checks the world and scratch-size arithmetic.
    /// Independently allocated equal ordered vocabularies are compatible.
    pub fn query<'s, 'm>(
        &'s self,
        model: Model<'m>,
        world: usize,
        limits: Limits,
    ) -> Result<Query<'s, 'm, 'a>, Error> {
        bound(self.vocabulary.names.len(), limits.atoms, LimitKind::Atoms)?;
        if self.vocabulary.names.len() != model.vocabulary.names.len() {
            return Err(Error::Bridge(Rejection::Vocabulary));
        }
        let mut budget = Budget {
            remaining: limits.work,
        };
        for (source, target) in self.vocabulary.names.iter().zip(model.vocabulary.names) {
            budget.spend()?;
            if source != target {
                return Err(Error::Bridge(Rejection::Vocabulary));
            }
        }
        Ok(Query {
            interpretation: self,
            model,
            query: model.model.query(self.formula, world)?,
            work: limits.work - budget.remaining,
        })
    }
}

/// A checked finite query retaining the exact Belle interpretation and named model.
#[derive(Clone, Copy, Debug)]
pub struct Query<'s, 'm, 'f> {
    interpretation: &'s Interpretation<'f>,
    model: Model<'m>,
    query: ::intuit::Query<'m, 'f>,
    work: usize,
}

impl<'s, 'm, 'f> Query<'s, 'm, 'f> {
    /// The retained source interpretation, with its immutable caller node prefix.
    pub const fn interpretation(self) -> &'s Interpretation<'f> {
        self.interpretation
    }

    /// The named model actually selected by this query.
    pub const fn model(self) -> Model<'m> {
        self.model
    }

    /// The selected finite world.
    pub const fn world(self) -> usize {
        self.query.world()
    }

    /// Exact evaluation storage for all hypotheses and the conclusion.
    pub const fn required_cells(self) -> usize {
        self.query.required_cells()
    }

    /// Work charged to match the complete ordered vocabulary in this query.
    pub const fn work(self) -> usize {
        self.work
    }

    /// Evaluate the complete subject under one shared allowance.
    ///
    /// Intuit evaluates every DAG node and classifies the conclusion. Each
    /// hypothesis then costs one inspection, plus one unit per world when it is
    /// unforced and its intuitionistic negation must be classified. No allowance
    /// is reset between hypotheses. Any refusal returns no partial judgement.
    /// Intuit's prefix/suffix scratch guarantees apply; scratch is not retained.
    pub fn evaluate(
        self,
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Judgement<'s, 'm, 'f>, Refusal> {
        let conclusion = self.query.evaluate(scratch, limits)?;
        let mut budget = Budget {
            remaining: limits.work - conclusion.work(),
        };
        let worlds = self.model.model.frame().worlds();
        let mut hypotheses = Vec::with_capacity(self.interpretation.roots.len());
        let mut premises = if self.interpretation.roots.is_empty() {
            Premises::Empty
        } else {
            Premises::Satisfied
        };
        for (position, root) in self.interpretation.roots.iter().copied().enumerate() {
            budget.spend()?;
            let truth = if scratch[root * worlds + self.world()] {
                Truth::Forced
            } else {
                premises = Premises::Unmet;
                let mut truth = Truth::NegationForced;
                for future in 0..worlds {
                    budget.spend()?;
                    if self.model.model.frame().accessible(self.world(), future) == Some(true)
                        && scratch[root * worlds + future]
                    {
                        truth = Truth::Neither;
                    }
                }
                truth
            };
            hypotheses.push(Hypothesis {
                position,
                formula: &self.interpretation.subject.hypotheses()[position],
                truth,
            });
        }
        Ok(Judgement {
            query: self,
            conclusion,
            hypotheses,
            premises,
            work: limits.work - budget.remaining,
        })
    }
}

/// Whether every retained hypothesis is forced at the selected world.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Premises {
    /// There are no hypotheses; this also describes an unproved formula subject.
    Empty,
    /// Every retained hypothesis is forced at this world.
    Satisfied,
    /// At least one hypothesis is not forced at this world.
    /// This does not say that the conclusion is refuted.
    Unmet,
}

/// One evaluated hypothesis, retaining its source and ordered role.
#[derive(Clone, Copy, Debug)]
pub struct Hypothesis<'a> {
    position: usize,
    formula: &'a Formula,
    truth: Truth,
}

impl<'a> Hypothesis<'a> {
    /// Position in the theorem's retained first-occurrence context.
    pub const fn position(self) -> usize {
        self.position
    }

    /// The exact immutable hypothesis from the source theorem.
    pub const fn formula(self) -> &'a Formula {
        self.formula
    }

    /// Formula/negation forcing relative to this judgement's model and world.
    pub const fn truth(self) -> Truth {
        self.truth
    }
}

/// A complete relative answer retaining the source, model, world and premise roles.
///
/// The conclusion is evaluated even when premises are unmet. This is not a
/// closed proof, a new theorem, or an assertion about unrepresented futures.
#[derive(Debug)]
pub struct Judgement<'s, 'm, 'f> {
    query: Query<'s, 'm, 'f>,
    conclusion: ::intuit::Judgement<'m, 'f>,
    hypotheses: Vec<Hypothesis<'f>>,
    premises: Premises,
    work: usize,
}

impl<'s, 'm, 'f> Judgement<'s, 'm, 'f> {
    /// The exact checked query to which the complete answer applies.
    pub const fn query(&self) -> Query<'s, 'm, 'f> {
        self.query
    }

    /// Intuit's answer for the exact conclusion root in the complete subject DAG.
    pub const fn conclusion(&self) -> ::intuit::Judgement<'m, 'f> {
        self.conclusion
    }

    /// The conclusion's relative formula/negation forcing classification.
    pub const fn truth(&self) -> Truth {
        self.conclusion.truth()
    }

    /// Every open hypothesis and its classification in retained source order.
    pub fn hypotheses(&self) -> &[Hypothesis<'f>] {
        &self.hypotheses
    }

    /// Whether the context is empty, satisfied, or unmet at this world.
    pub const fn premises(&self) -> Premises {
        self.premises
    }

    /// Total evaluation and premise-classification work under the shared allowance.
    pub const fn work(&self) -> usize {
        self.work
    }
}

impl fmt::Display for Role {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Hypothesis(position) => write!(f, "hypothesis {position}"),
            Self::Conclusion => f.write_str("the conclusion"),
        }
    }
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atom { position } => {
                write!(f, "vocabulary entry {position} is not a bounded atom")
            }
            Self::DuplicateAtom { first, second } => {
                write!(f, "vocabulary entries {first} and {second} repeat one atom")
            }
            Self::UnknownAtom { role, atom } => {
                write!(
                    f,
                    "{role} uses `{atom}`, which is absent from the vocabulary"
                )
            }
            Self::Vocabulary => f.write_str("the model and subject vocabularies differ"),
        }
    }
}
