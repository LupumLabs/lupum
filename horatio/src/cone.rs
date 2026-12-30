//! Identity of the function the compiler compiled: the closed, rooted LLBC cone.
//!
//! [`Llbc::parse`] decodes one bounded Charon document and judges nothing about
//! the program. [`Cone::canonicalize`] walks every declaration reachable from one
//! root function, and [`Cone::digest`] hashes the result. A [`ConeDigest`] exists
//! only for a closed cone: an item whose meaning the document does not contain,
//! or a static that code outside the cone could write, is a [`Refusal`], never a
//! node.
//!
//! # Semantics
//!
//! Equal digests mean equal behaviour up to the location and message of a panic,
//! within the limits below. Spans and attributes such as `#[track_caller]` are
//! erased, so a panic that moves keeps the digest, and Charon's LLBC holds no
//! panic message, so `assert!(x < 200)` and `assert!((x < 200))` digest alike.
//!
//! # What the digest covers
//!
//! It covers the structured body of every function the root reaches through calls,
//! function pointers, constants and trait implementations, the values of the
//! constants reached, and the types, traits and implementations named on the way:
//! local ones by definition, others by Charon path plus a type's definition or a
//! trait's item signatures. Each
//! trait method call follows the implementation Charon selected at its site, and
//! every reference keeps its generic arguments, so a different selection or
//! instantiation is a different cone.
//!
//! # What it deliberately does not cover
//!
//! A generic root is digested once, as a generic function: an instance chosen
//! downstream, and the implementations that instance selects, are outside the
//! digest. Host input read by a proc macro or a build script shows only as its
//! effect on this extraction, with nothing binding the shipping build to the same
//! bytes, and agreement between the nightly toolchain that produced the LLBC and
//! the stable compiler that ships the binary is a separate claim.
//!
//! # Canonical form
//!
//! Shared type and trait-reference nodes are resolved by content, so a capture
//! made with `--no-dedup-serialized-ast`, which writes each inline as
//! `Untagged`, digests like its deduplicated twin. The members
//! listed in `schema::ERASED` (spans, comments, attributes, item metadata, local
//! and generic parameter names, statement and block identifiers, declaration
//! slots and vtables, and the origin of every declaration but a type) are all
//! the digest ignores. Nodes are numbered by first visit
//! from the root, visiting object members in byte order of their keys and array
//! elements in order, so call edges keep their order. Local items are identified
//! by this structure, not by path (the root's path is placement and belongs beside
//! the digest); items from other crates also carry their Charon path. Recursion
//! and other cycles are canonical under first-visit numbering and are accepted.
//!
//! The digest is a syntax-graph identity. Field, field-initializer, `let`, bound,
//! generic parameter, variant and integer match-arm order change it with meaning
//! kept, as does trait-method order once the trait is in the cone; impl,
//! impl-method and enum match-arm order do not.
//!
//! # Closed world
//!
//! Inside a cone every object must have exactly the members of a known struct
//! shape and every externally tagged variant a known tag of `schema`, with
//! members of the admitted JSON forms, or the cone refuses; a Charon that adds an
//! id-bearing shape therefore refuses rather than digests. Shapes and tags are
//! matched by name, not by the type Charon expects at each position, and
//! unit-variant strings are not validated, so a document that digests need not
//! be one Charon could emit; its digest still encodes every member it keeps.
//! A shared node, deduplicated or inline `Untagged`, is admitted only where
//! real deduplicated output holds one (`schema::NODES`).
//! The tables are a claim about the exact pin [`CHARON_VERSION`] only, and
//! numeric ids are read by tag name (`Adt`, `Regular`, `Trait`) whichever enum
//! holds the tag, so a version bump means re-reading both.

mod schema;
mod walk;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

use crate::LlbcDocument;
use crate::proof_tooling::{self, JsonProfile};

/// The only Charon serialization dialect this module reads.
pub const CHARON_VERSION: &str = "0.1.232";

/// Upper bound on the canonical bytes produced for one cone, copies included.
pub const MAX_CONE_BYTES: usize = 64 * 1024 * 1024;

/// Upper bound on nesting within one node, counting every occurrence of a shared node.
pub const MAX_DEPTH: usize = 512;

const DOMAIN: &[u8] = b"horatio/cone/1\0charon/0.1.232\0";

/// One of Charon's five declaration tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ItemKind {
    /// `type_decls`.
    Type,
    /// `fun_decls`.
    Fun,
    /// `global_decls`.
    Global,
    /// `trait_decls`.
    TraitDecl,
    /// `trait_impls`.
    TraitImpl,
}

impl ItemKind {
    const ALL: [Self; 5] = [
        Self::Type,
        Self::Fun,
        Self::Global,
        Self::TraitDecl,
        Self::TraitImpl,
    ];

    const fn table(self) -> &'static str {
        match self {
            Self::Type => "type_decls",
            Self::Fun => "fun_decls",
            Self::Global => "global_decls",
            Self::TraitDecl => "trait_decls",
            Self::TraitImpl => "trait_impls",
        }
    }

    const fn tag(self) -> u8 {
        match self {
            Self::Type => b'T',
            Self::Fun => b'F',
            Self::Global => b'G',
            Self::TraitDecl => b'D',
            Self::TraitImpl => b'I',
        }
    }
}

/// Document text quoted in a diagnostic: at most 64 bytes, control characters escaped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Excerpt(String);

impl Excerpt {
    const LIMIT: usize = 64;

    fn of(text: &str) -> Self {
        const ELLIPSIS: &str = "...";
        let mut excerpt = String::new();
        // The longest whole prefix that leaves room for the ellipsis.
        let mut keep = 0;
        for character in text.chars() {
            if character.is_control() {
                excerpt.push_str(&character.escape_unicode().to_string());
            } else {
                excerpt.push(character);
            }
            if excerpt.len() > Self::LIMIT {
                excerpt.truncate(keep);
                excerpt.push_str(ELLIPSIS);
                break;
            }
            if excerpt.len() <= Self::LIMIT - ELLIPSIS.len() {
                keep = excerpt.len();
            }
        }
        Self(excerpt)
    }

    /// Returns the bounded, escaped text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for Excerpt {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

/// Why a document is not a well-formed Charon LLBC document.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ParseError {
    /// The bytes are not bounded closed JSON.
    Json {
        /// The decoder's refusal category.
        code: proof_tooling::ErrorCode,
        /// The decoder's explanation, which may quote the document.
        detail: Excerpt,
    },
    /// The document names a Charon version other than [`CHARON_VERSION`].
    Dialect(Excerpt),
    /// A required member is missing or has the wrong JSON type.
    Shape(&'static str),
    /// A declaration slot is neither empty nor a declaration for that slot.
    Slot {
        /// Table holding the slot.
        table: ItemKind,
        /// Zero-based slot index.
        slot: usize,
    },
    /// Shared-node definitions are malformed, duplicated or missing.
    Sharing(&'static str),
}

impl fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Json { code, detail } => write!(formatter, "LLBC JSON {code}: {detail}"),
            Self::Dialect(version) => write!(
                formatter,
                "Charon {version} output; this reader accepts {CHARON_VERSION}"
            ),
            Self::Shape(member) => {
                write!(formatter, "LLBC member {member} is missing or ill-typed")
            }
            Self::Slot { table, slot } => {
                write!(formatter, "{} slot {slot} is malformed", table.table())
            }
            Self::Sharing(detail) => write!(formatter, "shared nodes: {detail}"),
        }
    }
}

impl std::error::Error for ParseError {}

/// A decoded Charon LLBC document: declaration tables and shared-node payloads.
///
/// Decoding uses the bounded closed-JSON reader of [`proof_tooling`] and checks
/// structure only. Shared nodes are moved out of the tree, so every occurrence is
/// a reference into one pool; a node that non-deduplicated output writes inline
/// as `Untagged` joins the pool the same way.
pub struct Llbc {
    tables: [Vec<Option<Map<String, Value>>>; 5],
    pool: BTreeMap<u64, Value>,
    has_errors: bool,
}

impl Llbc {
    /// Decodes and checks one document.
    ///
    /// # Errors
    ///
    /// Returns a [`ParseError`] for undecodable or structurally malformed input.
    pub fn parse(input: LlbcDocument<'_>) -> Result<Self, ParseError> {
        let mut document =
            proof_tooling::decode_json(input.as_str().as_bytes(), JsonProfile::CausalMerge)
                .map_err(|error| ParseError::Json {
                    code: error.code,
                    detail: Excerpt::of(&error.detail),
                })?;
        let version = document
            .get("charon_version")
            .and_then(Value::as_str)
            .ok_or(ParseError::Shape("charon_version"))?;
        if version != CHARON_VERSION {
            return Err(ParseError::Dialect(Excerpt::of(version)));
        }
        let has_errors = document
            .get("has_errors")
            .and_then(Value::as_bool)
            .ok_or(ParseError::Shape("has_errors"))?;
        let mut pool = BTreeMap::new();
        let mut references = BTreeSet::new();
        unshare(&mut document, &mut pool, &mut references)?;
        if references.iter().any(|id| !pool.contains_key(id)) {
            return Err(ParseError::Sharing("reference to an undefined node"));
        }
        if cyclic(&pool) {
            return Err(ParseError::Sharing("cyclic definition"));
        }
        let translated = document
            .get_mut("translated")
            .and_then(Value::as_object_mut)
            .ok_or(ParseError::Shape("translated"))?;
        let mut tables = ItemKind::ALL.map(|_| Vec::new());
        for kind in ItemKind::ALL {
            let Some(Value::Array(rows)) = translated.get_mut(kind.table()).map(Value::take) else {
                return Err(ParseError::Shape(kind.table()));
            };
            for (slot, row) in rows.into_iter().enumerate() {
                let entry = match row {
                    Value::Null => None,
                    Value::Object(declaration)
                        if declaration.get("def_id").and_then(Value::as_u64)
                            == u64::try_from(slot).ok()
                            && name(&declaration).is_some()
                            && local(&declaration).is_some() =>
                    {
                        Some(declaration)
                    }
                    _ => return Err(ParseError::Slot { table: kind, slot }),
                };
                tables[kind as usize].push(entry);
            }
        }
        Ok(Self {
            tables,
            pool,
            has_errors,
        })
    }

    /// Checks that one declaration, and the shared nodes it reaches, use only
    /// known struct shapes and variant tags of the pinned dialect, without
    /// following its references. Shapes and tags are matched by name, not by
    /// the Charon type each position expects, and unit-variant strings are not
    /// validated: a declaration that passes need not be one Charon could emit.
    ///
    /// # Errors
    ///
    /// Returns a [`ShapeError`] for an empty slot or a shape outside the schema.
    pub fn check_shapes(&self, kind: ItemKind, slot: usize) -> Result<(), ShapeError> {
        self.check_shapes_with(kind, slot, &mut BTreeMap::new())
    }

    /// [`Llbc::check_shapes`], reusing the heights of shared nodes already
    /// checked in `seen`.
    pub(super) fn check_shapes_with(
        &self,
        kind: ItemKind,
        slot: usize,
        seen: &mut schema::Heights,
    ) -> Result<(), ShapeError> {
        let declaration = self
            .declaration(kind, slot)
            .ok_or(ShapeError::Construct("empty declaration slot"))?;
        let local = local(declaration).ok_or(ShapeError::Construct(
            "missing or malformed declaration member",
        ))?;
        schema::check_declaration(&self.pool, kind, declaration, local, seen)
    }

    fn declaration(&self, kind: ItemKind, slot: usize) -> Option<&Map<String, Value>> {
        self.tables[kind as usize].get(slot)?.as_ref()
    }
}

/// Why a declaration fails [`Llbc::check_shapes`]: an unknown or malformed
/// shape or tag by name, or excess nesting. A shape in the wrong position is
/// not an error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeError {
    /// A member, shape or variant the schema does not admit.
    Construct(&'static str),
    /// Nesting beyond [`MAX_DEPTH`].
    Depth,
}

impl fmt::Display for ShapeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Construct(construct) => write!(formatter, "outside the schema: {construct}"),
            Self::Depth => write!(formatter, "nesting exceeds {MAX_DEPTH}"),
        }
    }
}

impl std::error::Error for ShapeError {}

impl fmt::Debug for Llbc {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Llbc")
            .field("functions", &self.tables[ItemKind::Fun as usize].len())
            .field("shared", &self.pool.len())
            .finish_non_exhaustive()
    }
}

/// The first pool key of a node that non-deduplicated output wrote inline as
/// `Untagged`; document identifiers stay below it.
const UNTAGGED: u64 = 1 << 63;

fn back_reference(id: u64) -> Value {
    Value::Object(Map::from_iter([("Deduplicated".to_owned(), id.into())]))
}

/// Moves every `HashConsedValue` payload into `pool`, and every one-key
/// `Untagged` payload under a key from `UNTAGGED` up, leaving a reference
/// behind. Recursion follows the decoder's depth bound.
fn unshare(
    value: &mut Value,
    pool: &mut BTreeMap<u64, Value>,
    references: &mut BTreeSet<u64>,
) -> Result<(), ParseError> {
    match value {
        Value::Array(items) => items
            .iter_mut()
            .try_for_each(|item| unshare(item, pool, references)),
        Value::Object(map) => {
            if map.contains_key("HashConsedValue") {
                let id = define(map, pool, references)?;
                *value = back_reference(id);
                return Ok(());
            }
            if let (1, Some(payload)) = (map.len(), map.get_mut("Untagged")) {
                let mut payload = payload.take();
                unshare(&mut payload, pool, references)?;
                let id = pool
                    .range(UNTAGGED..)
                    .next_back()
                    .map_or(UNTAGGED, |(&id, _)| id + 1);
                pool.insert(id, payload);
                *value = back_reference(id);
                return Ok(());
            }
            if let Some(reference) = map.get("Deduplicated") {
                let (Some(id @ ..UNTAGGED), 1) = (reference.as_u64(), map.len()) else {
                    return Err(ParseError::Sharing("malformed reference"));
                };
                references.insert(id);
                return Ok(());
            }
            map.values_mut()
                .try_for_each(|member| unshare(member, pool, references))
        }
        _ => Ok(()),
    }
}

fn define(
    map: &mut Map<String, Value>,
    pool: &mut BTreeMap<u64, Value>,
    references: &mut BTreeSet<u64>,
) -> Result<u64, ParseError> {
    const MALFORMED: ParseError = ParseError::Sharing("malformed definition");
    if map.len() != 1 {
        return Err(MALFORMED);
    }
    let Some([id, payload]) = map
        .get_mut("HashConsedValue")
        .and_then(Value::as_array_mut)
        .map(Vec::as_mut_slice)
    else {
        return Err(MALFORMED);
    };
    let id = id.as_u64().filter(|&id| id < UNTAGGED).ok_or(MALFORMED)?;
    let mut payload = payload.take();
    unshare(&mut payload, pool, references)?;
    if pool.insert(id, payload).is_some() {
        return Err(ParseError::Sharing("duplicate definition"));
    }
    Ok(id)
}

/// Whether a shared definition reaches itself through references.
fn cyclic(pool: &BTreeMap<u64, Value>) -> bool {
    let edges = pool
        .iter()
        .map(|(&id, payload)| (id, shared_references(payload)))
        .collect::<BTreeMap<_, _>>();
    // `false` while a node is on the path, `true` once its references are done.
    let mut state = BTreeMap::new();
    for &start in pool.keys() {
        if state.contains_key(&start) {
            continue;
        }
        state.insert(start, false);
        let mut path = vec![(start, 0)];
        while let Some(&(node, next)) = path.last() {
            let Some(&child) = edges.get(&node).and_then(|children| children.get(next)) else {
                state.insert(node, true);
                path.pop();
                continue;
            };
            if let Some(top) = path.last_mut() {
                top.1 += 1;
            }
            match state.get(&child) {
                Some(false) => return true,
                Some(true) => {}
                None => {
                    state.insert(child, false);
                    path.push((child, 0));
                }
            }
        }
    }
    false
}

fn shared_references(value: &Value) -> Vec<u64> {
    let mut found = Vec::new();
    let mut stack = vec![value];
    while let Some(value) = stack.pop() {
        match value {
            Value::Array(items) => stack.extend(items),
            Value::Object(map) => match map.get("Deduplicated").and_then(Value::as_u64) {
                Some(id) => found.push(id),
                None => stack.extend(map.values()),
            },
            _ => {}
        }
    }
    found
}

fn name(declaration: &Map<String, Value>) -> Option<&Vec<Value>> {
    declaration.get("item_meta")?.get("name")?.as_array()
}

fn local(declaration: &Map<String, Value>) -> Option<bool> {
    declaration.get("item_meta")?.get("is_local")?.as_bool()
}

/// Validated text of a Rust item path: segments joined by `::`, none empty, no
/// control character, at most [`RustPath::LIMIT`] bytes.
///
/// [`TryFrom`] checks caller text and keeps it verbatim. A path names a
/// document's item only when written as Charon names it: `name#n` for a nonzero
/// disambiguator, `{impl Type}` or `{impl Trait<Args> for Type}` for an impl
/// block with type parameters by position (`_0`). The paths in a [`Refusal`]
/// are rendered from the document that way, with other or deeply nested types
/// as `_`, control characters escaped, and the text cut at the limit.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RustPath(String);

impl RustPath {
    /// Returns the rendered path.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl core::str::FromStr for RustPath {
    type Err = InvalidPath;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        if text.len() > Self::LIMIT {
            return Err(InvalidPath::TooLong);
        }
        if text.chars().any(char::is_control) {
            return Err(InvalidPath::ControlCharacter);
        }
        if text.split("::").any(str::is_empty) {
            return Err(InvalidPath::EmptySegment);
        }
        Ok(Self(text.to_owned()))
    }
}

impl TryFrom<&str> for RustPath {
    type Error = InvalidPath;

    fn try_from(text: &str) -> Result<Self, Self::Error> {
        text.parse()
    }
}

impl RustPath {
    /// The longest accepted path in bytes; renderings are capped at the same size.
    pub const LIMIT: usize = 1024;
}

impl fmt::Display for RustPath {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

/// Why text is not a [`RustPath`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidPath {
    /// Longer than [`RustPath::LIMIT`].
    TooLong,
    /// Contains a control character.
    ControlCharacter,
    /// Has an empty `::` segment.
    EmptySegment,
}

impl fmt::Display for InvalidPath {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::TooLong => "Rust path exceeds 1024 bytes",
            Self::ControlCharacter => "Rust path contains a control character",
            Self::EmptySegment => "Rust path has an empty segment",
        })
    }
}

impl std::error::Error for InvalidPath {}

/// Why no cone exists for a root. Each case names the item that caused it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Refusal {
    /// No function in the document has this path.
    RootNotFound(RustPath),
    /// Several functions render to this path.
    AmbiguousRoot(RustPath),
    /// A reached function or method-bearing implementation from another crate
    /// has no body in the document.
    Foreign(RustPath),
    /// A reached static or thread-local, local or from another crate, or any
    /// global not marked a constant. Code outside the cone can write a
    /// `static mut` or a static with interior mutability. An immutable static
    /// is refused only because the document records neither its mutability
    /// nor whether its type has interior mutability; admitting one needs a
    /// capture that carries the `mut` flag of each static and enough of its
    /// type (every field type, transitively, with no opaque or foreign
    /// definition left) to rule out `UnsafeCell`.
    Storage(RustPath),
    /// A reached item lacks its definition: a local function without a structured
    /// body, or an opaque type. An opaque constant names the item holding it.
    Opaque(RustPath),
    /// The named item calls through a function pointer or a `dyn` trait object.
    DynamicCall(RustPath),
    /// Charon recorded a translation error in the named item, or the document
    /// records errors and the path is the root.
    Untranslated(RustPath),
    /// The named item refers to a declaration slot the document does not hold.
    Dangling(RustPath),
    /// The named item uses a construct outside the supported subset of the
    /// pinned dialect.
    Unsupported {
        /// Item holding the construct.
        item: RustPath,
        /// What was found.
        construct: &'static str,
    },
    /// Canonicalizing the named item exceeded [`MAX_DEPTH`] or [`MAX_CONE_BYTES`].
    Bounds(RustPath),
}

impl fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RootNotFound(path) => write!(formatter, "no function {path}"),
            Self::AmbiguousRoot(path) => write!(formatter, "several functions render as {path}"),
            Self::Foreign(path) => {
                write!(formatter, "{path} is from another crate and has no body")
            }
            Self::Storage(path) => write!(formatter, "{path} is storage, not a constant"),
            Self::Opaque(path) => write!(formatter, "{path} has no definition in the document"),
            Self::DynamicCall(path) => write!(formatter, "{path} makes a dynamic call"),
            Self::Untranslated(path) => write!(formatter, "{path} carries a translation error"),
            Self::Dangling(path) => write!(formatter, "{path} refers to a missing declaration"),
            Self::Unsupported { item, construct } => {
                write!(
                    formatter,
                    "{item} uses an unsupported construct: {construct}"
                )
            }
            Self::Bounds(path) => write!(formatter, "{path} exceeds the canonicalization bounds"),
        }
    }
}

impl std::error::Error for Refusal {}

/// What a cone node declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeKind {
    /// A function and its structured body. Node 0 is the root.
    Function,
    /// A constant and its value; statics are refused.
    Global,
    /// A type definition.
    Type,
    /// A trait declaration; one from another crate keeps its path, generics,
    /// parent clauses, and its items' names and signatures, but no default bodies.
    Trait,
    /// A trait implementation; one from another crate is admitted only without
    /// methods, constants or types, and keeps path, trait reference and generics.
    Impl,
}

impl NodeKind {
    const fn tag(self) -> u8 {
        match self {
            Self::Function => b'f',
            Self::Global => b'g',
            Self::Type => b't',
            Self::Trait => b'd',
            Self::Impl => b'i',
        }
    }
}

/// One canonical declaration of a cone.
///
/// Only [`Cone::canonicalize`] builds nodes. A function node always holds a
/// structured body: functions, statics and method-bearing implementations
/// without one, and items without a definition, are refused before any node exists.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    kind: NodeKind,
    local: bool,
    canonical: Vec<u8>,
}

impl Node {
    /// What the node declares.
    pub const fn kind(&self) -> NodeKind {
        self.kind
    }

    /// Whether the item belongs to the extracted crate.
    pub const fn is_local(&self) -> bool {
        self.local
    }

    /// The canonical encoding the digest hashes.
    pub fn canonical(&self) -> &[u8] {
        &self.canonical
    }
}

/// The closed, rooted, canonical LLBC graph of one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cone {
    root: RustPath,
    nodes: Vec<Node>,
}

impl Cone {
    /// Canonicalizes the cone of the function at `root`.
    ///
    /// Work is linear in the document plus the canonical output, which
    /// [`MAX_CONE_BYTES`] and [`MAX_DEPTH`] bound. A function whose path renders
    /// inexactly, cut at 1 KiB or with a part printed as `_`, cannot be a root.
    ///
    /// # Errors
    ///
    /// Returns a [`Refusal`] when the root is not unique or the cone is not closed.
    pub fn canonicalize(document: &Llbc, root: &RustPath) -> Result<Self, Refusal> {
        let mut found = (0..document.tables[ItemKind::Fun as usize].len()).filter(|&slot| {
            document.declaration(ItemKind::Fun, slot).is_some()
                && walk::render_whole(document, ItemKind::Fun, slot).as_ref() == Some(root)
        });
        let slot = match (found.next(), found.next()) {
            (Some(slot), None) => slot,
            (None, _) => return Err(Refusal::RootNotFound(root.clone())),
            (Some(_), Some(_)) => return Err(Refusal::AmbiguousRoot(root.clone())),
        };
        if document.has_errors {
            return Err(Refusal::Untranslated(root.clone()));
        }
        Ok(Self {
            root: root.clone(),
            nodes: walk::Walker::run(document, slot)?.nodes,
        })
    }

    /// The root function's path.
    pub fn root(&self) -> &RustPath {
        &self.root
    }

    /// Nodes in first-visit order.
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// SHA-256 over the dialect and the nodes, excluding the root's path.
    ///
    /// The document's `options` and `target_information` and the tool binaries
    /// are not hashed; they belong beside the digest in a receipt.
    pub fn digest(&self) -> ConeDigest {
        let mut hasher = Sha256::new();
        hasher.update(DOMAIN);
        hasher.update(length(self.nodes.len()));
        for node in &self.nodes {
            hasher.update([node.kind.tag(), u8::from(node.local)]);
            hasher.update(length(node.canonical.len()));
            hasher.update(&node.canonical);
        }
        ConeDigest(hasher.finalize().into())
    }
}

fn length(count: usize) -> [u8; 8] {
    // usize is at most 64 bits on every supported target.
    (count as u64).to_le_bytes()
}

/// The digest of a closed cone. Only [`Cone::digest`] produces one.
///
/// Within the limits of the [module documentation](self), equal digests mean
/// equal behaviour up to the location and message of a panic: spans and
/// attributes such as `#[track_caller]` are erased, and Charon's LLBC holds no
/// panic messages.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConeDigest([u8; 32]);

impl ConeDigest {
    /// The raw digest bytes.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for ConeDigest {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0
            .iter()
            .try_for_each(|byte| write!(formatter, "{byte:02x}"))
    }
}

impl fmt::Debug for ConeDigest {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "ConeDigest({self})")
    }
}
