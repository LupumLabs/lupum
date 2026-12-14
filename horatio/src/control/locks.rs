//! Straight-line acquisition skeletons of local static `std::sync::Mutex` items.
//!
//! Reads the normal path of each entry function and reports every `lock` call
//! and every guard release on it, in order, with its source site. The reader
//! models no blocking, re-acquire, poisoning, panic, or unwind. Its output is a
//! reading of compiler output, not a proof; a consumer states the premises.

use std::collections::BTreeMap;
use std::fmt;

use serde::Serialize;
use serde_json::{Value, json};

use super::Control;
use crate::{LlbcDocument, Refusal, parse_exact};

/// Wire format name of a serialized [`Skeleton`].
pub const FORMAT: &str = "minerva-lock-skeleton";
/// Wire format version of a serialized [`Skeleton`].
pub const VERSION: u64 = 1;
/// Admitted source profile.
pub const PROFILE: &str = "static-mutex-straight-line-v1";
/// Premises of the reading, in the order a consumer must state them.
pub const ASSUMPTIONS: [&str; 5] = [
    "pinned_charon_keeps_calls_drops_and_borrows",
    "one_normal_path_per_entry",
    "no_thread_panics",
    "locks_are_local_static_std_mutexes",
    "entries_are_the_only_threads",
];

const MAX_THREADS: usize = 64;
const MAX_LOCKS: usize = 4096;
const MAX_OPERATIONS: usize = 4096;
const MAX_DEPTH: usize = 64;

// Library identities. The guard lane keeps its own table; a test holds the
// shared entries equal.
const MUTEX: &[&str] = &["std", "sync", "poison", "mutex", "Mutex"];
const GUARD: &[&str] = &["std", "sync", "poison", "mutex", "MutexGuard"];
const RESULT: &[&str] = &["core", "result", "Result"];
const DESTRUCT: &[&str] = &["core", "marker", "Destruct"];
const MEM_DROP: (&[&str], &str) = (&["core", "mem", "drop"], "mem_drop");
const MEM_FORGET: (&[&str], &str) = (&["core", "mem", "forget"], "mem_forget");

/// Why a local holds no static lock identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Origin {
    /// An entry argument.
    Parameter,
    /// A borrow of a local value, such as a `const` item copied to a temporary.
    Temporary,
    /// A field, index, or other projection below a static.
    Projection,
    /// A reference loaded through another reference.
    Load,
    /// A borrowed global that is not a `static` item.
    NotStatic,
    /// Any other write.
    Unknown,
}

/// Refusal category. A refused entry yields no skeleton at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The document or the entry's control view is outside the pinned encoding.
    Control,
    /// An entry is generic, takes parameters, or is not a unique local function.
    Entry,
    /// The normal path branches.
    Branch,
    /// The normal path revisits a block.
    Loop,
    /// The normal path aborts or resumes unwinding.
    Abort,
    /// A call is not one of the modeled library operations.
    Callee,
    /// A drop, storage death, or forget does not release exactly one guard.
    Drop,
    /// A value or place does not have the shape the modeled operation needs.
    Carrier,
    /// A guard or lock result leaves the locals that the reader tracks.
    Escape,
    /// A `lock` receiver has no static lock identity.
    Unidentified(Origin),
    /// A `lock` receiver is a static of another crate.
    ForeignStatic,
    /// A thread, lock, or operation bound is exceeded.
    Limit,
}

/// Location of a refusal in the unchanged compiler output.
#[derive(Debug)]
pub struct Error {
    reason: Reason,
    entry: Option<usize>,
    block: Option<usize>,
    statement: Option<usize>,
    source: Option<Refusal>,
}

impl Error {
    /// Stable refusal category.
    pub const fn reason(&self) -> Reason {
        self.reason
    }

    /// Index of the refused entry in the requested entry list.
    pub const fn entry(&self) -> Option<usize> {
        self.entry
    }

    /// Original block index, when the walk reached a block.
    pub const fn block(&self) -> Option<usize> {
        self.block
    }

    /// Original statement index; absent for terminators.
    pub const fn statement(&self) -> Option<usize> {
        self.statement
    }
}

impl From<Reason> for Error {
    fn from(reason: Reason) -> Self {
        Self {
            reason,
            entry: None,
            block: None,
            statement: None,
            source: None,
        }
    }
}

impl From<Refusal> for Error {
    fn from(source: Refusal) -> Self {
        Self {
            source: Some(source),
            ..Reason::Control.into()
        }
    }
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Parameter => "an entry parameter",
            Self::Temporary => "a borrowed temporary",
            Self::Projection => "a projection below a static",
            Self::Load => "a load through a reference",
            Self::NotStatic => "a global that is not a static",
            Self::Unknown => "an unknown write",
        })
    }
}

impl fmt::Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Control => f.write_str("outside the pinned control encoding"),
            Self::Entry => f.write_str("the entry is not a parameterless local function"),
            Self::Branch => f.write_str("the normal path branches"),
            Self::Loop => f.write_str("the normal path revisits a block"),
            Self::Abort => f.write_str("the normal path aborts"),
            Self::Callee => f.write_str("a call outside the modeled library"),
            Self::Drop => f.write_str("a drop that does not release exactly one guard"),
            Self::Carrier => f.write_str("a value outside the modeled shapes"),
            Self::Escape => f.write_str("a guard leaves the tracked locals"),
            Self::Unidentified(origin) => write!(f, "a lock receiver from {origin}"),
            Self::ForeignStatic => f.write_str("a lock receiver from another crate"),
            Self::Limit => f.write_str("a bound is exceeded"),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lock skeleton: {}", self.reason)?;
        if let Some(entry) = self.entry {
            write!(f, " in entry {entry}")?;
        }
        if let Some(block) = self.block {
            write!(f, " at block {block}")?;
        }
        if let Some(statement) = self.statement {
            write!(f, ", statement {statement}")?;
        }
        if let Some(source) = &self.source {
            write!(f, ": {source}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Reason>;

/// Whether an operation takes or gives back its lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// A `Mutex::lock` call on a static.
    Acquire,
    /// A precise guard drop or a `mem::drop` of a guard.
    Release,
}

/// Source position of an operation. Line and column count from 1.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Site {
    block: usize,
    file: String,
    line: u32,
    column: u32,
}

impl Site {
    /// Block index of the call or drop in its function body.
    pub const fn block(&self) -> usize {
        self.block
    }

    /// Source file name as the compiler recorded it.
    pub fn file(&self) -> &str {
        &self.file
    }

    /// Line of the call or drop.
    pub const fn line(&self) -> u32 {
        self.line
    }

    /// Column of the call or drop.
    pub const fn column(&self) -> u32 {
        self.column
    }
}

/// One operation of one thread.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Operation {
    op: Kind,
    lock: u16,
    site: Site,
}

impl Operation {
    /// Acquire or release.
    pub const fn kind(&self) -> Kind {
        self.op
    }

    /// Index into [`Skeleton::locks`].
    pub const fn lock(&self) -> u16 {
        self.lock
    }

    /// Source position.
    pub const fn site(&self) -> &Site {
        &self.site
    }
}

/// A lock: one local `static` item of type `std::sync::Mutex<T>`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StaticLock {
    global: u64,
    path: Vec<String>,
}

impl StaticLock {
    /// Global declaration slot in the unchanged document.
    pub const fn global(&self) -> u64 {
        self.global
    }

    /// Item path of the static.
    pub fn path(&self) -> &[String] {
        &self.path
    }
}

/// The operations read from one entry function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Thread {
    entry: Vec<String>,
    function: u64,
    operations: Vec<Operation>,
}

impl Thread {
    /// Requested entry path.
    pub fn entry(&self) -> &[String] {
        &self.entry
    }

    /// Function declaration slot in the unchanged document.
    pub const fn function(&self) -> u64 {
        self.function
    }

    /// Operations in normal-path order.
    pub fn operations(&self) -> &[Operation] {
        &self.operations
    }
}

/// The acquisition skeleton of a set of entry functions.
///
/// Serialization is the versioned wire format. Lock indices number the locks in
/// the order of their first acquire. The skeleton records what the reader read,
/// including a re-acquire by the holder; it does not model blocking.
#[derive(Debug, Serialize)]
pub struct Skeleton<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    format: &'static str,
    version: u64,
    profile: &'static str,
    assumptions: [&'static str; 5],
    locks: Vec<StaticLock>,
    threads: Vec<Thread>,
}

impl<'a> Skeleton<'a> {
    /// Exact bytes supplying every declaration slot in the skeleton.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Lock table.
    pub fn locks(&self) -> &[StaticLock] {
        &self.locks
    }

    /// One thread per requested entry, in request order.
    pub fn threads(&self) -> &[Thread] {
        &self.threads
    }
}

/// A modeled library operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Library {
    Lock,
    Unwrap,
    Expect,
    Drop,
    Forget,
    GuardGlue,
}

/// What a local holds on the normal path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Static(u64),
    Foreign,
    Unidentified(Origin),
    Result(u16),
    Guard(u16),
}

impl Slot {
    const fn owns(self) -> bool {
        matches!(self, Self::Result(_) | Self::Guard(_))
    }
}

fn array(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or(Reason::Carrier)
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(Reason::Carrier)
}

fn tagged(value: &Value) -> Result<(&str, &Value)> {
    let map = value
        .as_object()
        .filter(|map| map.len() == 1)
        .ok_or(Reason::Carrier)?;
    let (key, value) = map.iter().next().ok_or(Reason::Carrier)?;
    Ok((key.as_str(), value))
}

fn name(parts: &[&str]) -> Value {
    json!(
        parts
            .iter()
            .map(|part| json!({"Ident":[part,0]}))
            .collect::<Vec<_>>()
    )
}

fn is_path(parts: &[Value], path: &[&str]) -> bool {
    parts.len() == path.len()
        && parts
            .iter()
            .zip(path)
            .all(|(part, ident)| *part == json!({"Ident":[ident,0]}))
}

/// Declarations and shared type nodes of one document.
struct Model<'a> {
    document: &'a Value,
    nodes: BTreeMap<u64, &'a Value>,
}

impl<'a> Model<'a> {
    fn new(document: &'a Value) -> Result<Self> {
        let mut nodes = BTreeMap::new();
        let mut pending = vec![document];
        let mut visits = 0usize;
        while let Some(value) = pending.pop() {
            visits += 1;
            if visits > 4_000_000 {
                return Err(Reason::Limit);
            }
            match value {
                Value::Object(map) => {
                    if let Some(value) = map.get("HashConsedValue") {
                        let [id, body] = array(value)? else {
                            return Err(Reason::Control);
                        };
                        let id = id.as_u64().ok_or(Reason::Control)?;
                        if nodes.insert(id, body).is_some() {
                            return Err(Reason::Control);
                        }
                    }
                    pending.extend(map.values());
                }
                Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
        Ok(Self { document, nodes })
    }

    fn resolve(&self, mut value: &'a Value) -> Result<&'a Value> {
        for _ in 0..MAX_DEPTH {
            if let Some(parts) = value.get("HashConsedValue") {
                let [_, body] = array(parts)? else {
                    return Err(Reason::Carrier);
                };
                value = body;
            } else if let Some(id) = value.get("Deduplicated") {
                value = self
                    .nodes
                    .get(&id.as_u64().ok_or(Reason::Carrier)?)
                    .ok_or(Reason::Carrier)?;
            } else {
                return Ok(value);
            }
        }
        Err(Reason::Limit)
    }

    fn table(&self, key: &str, id: u64) -> Option<&'a Value> {
        let slot = usize::try_from(id).ok()?;
        self.document["translated"][key]
            .get(slot)
            .filter(|item| item["def_id"] == id)
    }

    /// Whether `ty` is an instance of the foreign nominal type `path`.
    fn is_adt(&self, ty: &'a Value, path: &[&str]) -> Result<Option<u64>> {
        let Some(owner) = self.resolve(ty)?["Adt"]["id"]["Adt"].as_u64() else {
            return Ok(None);
        };
        Ok(self.named(owner, path).then_some(owner))
    }

    fn named(&self, declaration: u64, path: &[&str]) -> bool {
        self.table("type_decls", declaration).is_some_and(|d| {
            d["item_meta"]["is_local"] == false && d["item_meta"]["name"] == name(path)
        })
    }

    /// Classifies a direct callee by its declaration identity.
    fn library(&self, id: u64) -> Result<Option<Library>> {
        let Some(function) = self
            .table("fun_decls", id)
            .filter(|f| f["item_meta"]["is_local"] == false)
        else {
            return Ok(None);
        };
        let meta = &function["item_meta"];
        for (entry, library) in [(MEM_DROP, Library::Drop), (MEM_FORGET, Library::Forget)] {
            if meta["name"] == name(entry.0) && meta["diagnostic_item"] == entry.1 {
                return Ok(Some(library));
            }
        }
        let parts = array(&meta["name"])?;
        let [prefix @ .., implementation, method] = parts else {
            return Ok(None);
        };
        let is = |s: &str| *method == json!({"Ident":[s,0]});
        if let Some(ty) = implementation.pointer("/Impl/Ty/skip_binder") {
            for (path, methods) in [
                (MUTEX, &[("lock", Library::Lock)][..]),
                (
                    RESULT,
                    &[("unwrap", Library::Unwrap), ("expect", Library::Expect)][..],
                ),
            ] {
                if self.is_adt(ty, path)?.is_some()
                    && is_path(prefix, &path[..path.len() - 1])
                    && let Some((_, library)) = methods.iter().find(|(m, _)| is(m))
                {
                    return Ok(Some(*library));
                }
            }
            return Ok(None);
        }
        let Some(slot) = implementation
            .pointer("/Impl/Trait")
            .and_then(Value::as_u64)
        else {
            return Ok(None);
        };
        let Some(implementation) = self
            .table("trait_impls", slot)
            .filter(|i| i["item_meta"]["is_local"] == false)
        else {
            return Ok(None);
        };
        let declaration = &implementation["impl_trait"];
        let Some(trait_) = declaration["id"]
            .as_u64()
            .and_then(|id| self.table("trait_decls", id))
            .filter(|t| t["item_meta"]["is_local"] == false)
        else {
            return Ok(None);
        };
        let [self_type] = array(&declaration["generics"]["types"])? else {
            return Ok(None);
        };
        if trait_["item_meta"]["name"] == name(DESTRUCT)
            && is("drop_glue")
            && self.is_adt(self_type, GUARD)?.is_some()
            && is_path(prefix, GUARD)
        {
            return Ok(Some(Library::GuardGlue));
        }
        Ok(None)
    }

    /// The source site of a terminator.
    fn site(&self, block: usize, terminator: &Value) -> Result<Site> {
        let span = &terminator["span"]["data"];
        let id = span["file_id"].as_u64().ok_or(Reason::Carrier)?;
        let file = usize::try_from(id)
            .ok()
            .and_then(|slot| self.document["translated"]["files"].get(slot))
            .filter(|file| file["id"] == id)
            .ok_or(Reason::Carrier)?;
        let file = match tagged(&file["name"])? {
            ("Local" | "Virtual", Value::String(path)) => path.clone(),
            _ => return Err(Reason::Carrier),
        };
        let line = span["beg"]["line"].as_u64().ok_or(Reason::Carrier)?;
        let column = span["beg"]["col"].as_u64().ok_or(Reason::Carrier)?;
        Ok(Site {
            block,
            file,
            line: u32::try_from(line).map_err(|_| Reason::Carrier)?,
            column: u32::try_from(column)
                .ok()
                .and_then(|column| column.checked_add(1))
                .ok_or(Reason::Carrier)?,
        })
    }
}

/// One entry function's walk state.
struct Walk<'m, 'a> {
    model: &'m Model<'a>,
    slots: Vec<Slot>,
    operations: Vec<Operation>,
}

/// Interns static locks in first-acquire order across all threads.
struct Locks<'m, 'a> {
    model: &'m Model<'a>,
    table: Vec<StaticLock>,
    indices: BTreeMap<u64, u16>,
}

impl Locks<'_, '_> {
    fn intern(&mut self, global: u64) -> Result<u16> {
        if let Some(index) = self.indices.get(&global) {
            return Ok(*index);
        }
        let declaration = self
            .model
            .table("global_decls", global)
            .ok_or(Reason::Carrier)?;
        if self.model.is_adt(&declaration["ty"], MUTEX)?.is_none() {
            return Err(Reason::Carrier);
        }
        let path = array(&declaration["item_meta"]["name"])?
            .iter()
            .map(|part| part["Ident"][0].as_str().map(str::to_owned))
            .collect::<Option<Vec<_>>>()
            .ok_or(Reason::Carrier)?;
        if self.table.len() >= MAX_LOCKS {
            return Err(Reason::Limit);
        }
        let index = u16::try_from(self.table.len()).map_err(|_| Reason::Limit)?;
        self.table.push(StaticLock { global, path });
        self.indices.insert(global, index);
        Ok(index)
    }
}

/// The local a place names, when it is a plain local.
fn plain(place: &Value) -> Option<usize> {
    place["kind"]["Local"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
}

/// The local under a place's projections.
fn base(place: &Value) -> Result<usize> {
    let mut place = place;
    for _ in 0..MAX_DEPTH {
        let (kind, argument) = tagged(&place["kind"])?;
        match kind {
            "Local" => return index(argument),
            "Projection" => {
                let [inner, _] = array(argument)? else {
                    return Err(Reason::Carrier);
                };
                place = inner;
            }
            _ => return Err(Reason::Carrier),
        }
    }
    Err(Reason::Limit)
}

impl Walk<'_, '_> {
    fn slot(&self, local: usize) -> Result<Slot> {
        self.slots.get(local).copied().ok_or(Reason::Carrier)
    }

    /// Takes the value of an operand that consumes a whole local.
    fn take(&mut self, operand: &Value) -> Result<Slot> {
        let (kind, place) = tagged(operand)?;
        let local = plain(place).ok_or(Reason::Carrier)?;
        let slot = self.slot(local)?;
        match kind {
            "Move" => {
                self.slots[local] = Slot::Unidentified(Origin::Unknown);
                Ok(slot)
            }
            "Copy" if !slot.owns() => Ok(slot),
            "Copy" => Err(Reason::Escape),
            _ => Err(Reason::Carrier),
        }
    }

    /// Refuses any `Move` or `Copy` of an owning local inside `value`.
    fn consumes_nothing(&self, value: &Value, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit);
        }
        match value {
            Value::Object(map) => {
                for (key, child) in map {
                    if matches!(key.as_str(), "Move" | "Copy") && child.get("kind").is_some() {
                        if self.slot(base(child)?)?.owns() {
                            return Err(Reason::Escape);
                        }
                    } else {
                        self.consumes_nothing(child, depth + 1)?;
                    }
                }
            }
            Value::Array(values) => {
                for child in values {
                    self.consumes_nothing(child, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn borrow(&self, value: &Value) -> Result<Slot> {
        let place = &value["place"];
        if value["kind"] != "Shared" {
            return Ok(Slot::Unidentified(Origin::Unknown));
        }
        let (kind, argument) = tagged(&place["kind"])?;
        match kind {
            "Global" => {
                let id = argument["id"].as_u64().ok_or(Reason::Carrier)?;
                let generics = &argument["generics"];
                let empty = ["regions", "types", "const_generics", "trait_refs"]
                    .iter()
                    .all(|key| generics[*key].as_array().is_some_and(Vec::is_empty));
                let global = self
                    .model
                    .table("global_decls", id)
                    .ok_or(Reason::Carrier)?;
                if !empty || global["global_kind"] != "Static" {
                    Ok(Slot::Unidentified(Origin::NotStatic))
                } else if global["item_meta"]["is_local"] == true {
                    Ok(Slot::Static(id))
                } else {
                    Ok(Slot::Foreign)
                }
            }
            "Local" => Ok(Slot::Unidentified(Origin::Temporary)),
            "Projection" => {
                let [inner, projection] = array(argument)? else {
                    return Err(Reason::Carrier);
                };
                match (plain(inner), projection.as_str()) {
                    (Some(local), Some("Deref")) => match self.slot(local)? {
                        slot @ (Slot::Static(_) | Slot::Foreign | Slot::Unidentified(_)) => {
                            Ok(slot)
                        }
                        Slot::Result(_) | Slot::Guard(_) => Err(Reason::Carrier),
                    },
                    _ => Ok(Slot::Unidentified(Origin::Projection)),
                }
            }
            _ => Err(Reason::Carrier),
        }
    }

    fn statement(&mut self, statement: &Value) -> Result<()> {
        let kind = &statement["kind"];
        if kind == "Nop" {
            return Ok(());
        }
        let (kind, value) = tagged(kind)?;
        match kind {
            "StorageLive" => {
                self.slot(index(value)?)?;
                Ok(())
            }
            // Storage death is not a release.
            "StorageDead" if self.slot(index(value)?)?.owns() => Err(Reason::Drop),
            "StorageDead" => Ok(()),
            "Assign" => {
                let [destination, rvalue] = array(value)? else {
                    return Err(Reason::Carrier);
                };
                let target = plain(destination).ok_or(Reason::Carrier)?;
                if self.slot(target)?.owns() {
                    return Err(Reason::Escape);
                }
                let slot = self.rvalue(rvalue)?;
                if target == 0 && slot.owns() {
                    return Err(Reason::Escape);
                }
                self.slots[target] = slot;
                Ok(())
            }
            _ => Err(Reason::Carrier),
        }
    }

    fn rvalue(&mut self, rvalue: &Value) -> Result<Slot> {
        let (kind, value) = tagged(rvalue)?;
        match kind {
            "Use" => {
                let [operand, _] = array(value)? else {
                    return Err(Reason::Carrier);
                };
                let (kind, place) = tagged(operand)?;
                if kind == "Const" {
                    return Ok(Slot::Unidentified(Origin::Unknown));
                }
                match tagged(&place["kind"])?.0 {
                    "Local" => self.take(operand),
                    "Global" => Ok(Slot::Unidentified(Origin::Temporary)),
                    "Projection" => {
                        if self.slot(base(place)?)?.owns() {
                            return Err(Reason::Escape);
                        }
                        let [_, projection] = array(&place["kind"]["Projection"])? else {
                            return Err(Reason::Carrier);
                        };
                        Ok(Slot::Unidentified(if projection == "Deref" {
                            Origin::Load
                        } else {
                            Origin::Projection
                        }))
                    }
                    _ => Err(Reason::Carrier),
                }
            }
            "Ref" => self.borrow(value),
            "Discriminant" => Ok(Slot::Unidentified(Origin::Unknown)),
            _ => {
                self.consumes_nothing(value, 0)?;
                Ok(Slot::Unidentified(Origin::Unknown))
            }
        }
    }

    fn call(
        &mut self,
        library: Library,
        call: &Value,
        site: Site,
        locks: &mut Locks,
    ) -> Result<()> {
        let arguments = array(&call["args"])?;
        let destination = plain(&call["dest"]).ok_or(Reason::Carrier)?;
        if self.slot(destination)?.owns() {
            return Err(Reason::Escape);
        }
        let result = match (library, arguments) {
            (Library::Lock, [receiver]) => {
                let lock = match self.take(receiver)? {
                    Slot::Static(global) => locks.intern(global)?,
                    Slot::Foreign => return Err(Reason::ForeignStatic),
                    Slot::Unidentified(origin) => return Err(Reason::Unidentified(origin)),
                    Slot::Result(_) | Slot::Guard(_) => return Err(Reason::Carrier),
                };
                self.push(Kind::Acquire, lock, site)?;
                Slot::Result(lock)
            }
            (Library::Unwrap, [result]) | (Library::Expect, [result, _]) => {
                if let [_, message] = arguments {
                    self.consumes_nothing(message, 0)?;
                }
                match self.take(result)? {
                    Slot::Result(lock) => Slot::Guard(lock),
                    _ => return Err(Reason::Carrier),
                }
            }
            (Library::Drop | Library::Forget, [guard]) => {
                let Slot::Guard(lock) = self.take(guard)? else {
                    return Err(Reason::Drop);
                };
                if library == Library::Drop {
                    self.push(Kind::Release, lock, site)?;
                }
                Slot::Unidentified(Origin::Unknown)
            }
            _ => return Err(Reason::Carrier),
        };
        if destination == 0 && result.owns() {
            return Err(Reason::Escape);
        }
        self.slots[destination] = result;
        Ok(())
    }

    fn push(&mut self, op: Kind, lock: u16, site: Site) -> Result<()> {
        if self.operations.len() >= MAX_OPERATIONS {
            return Err(Reason::Limit);
        }
        self.operations.push(Operation { op, lock, site });
        Ok(())
    }
}

fn read(
    model: &Model,
    control: &Control,
    locks: &mut Locks,
) -> std::result::Result<Vec<Operation>, Error> {
    let function = model
        .table("fun_decls", control.subject().get())
        .ok_or(Reason::Control)?;
    let generics = &function["generics"];
    let generic = ["regions", "types", "const_generics", "trait_clauses"]
        .iter()
        .any(|key| {
            generics[*key]
                .as_array()
                .is_none_or(|items| !items.is_empty())
        });
    let body = &function["body"]["Unstructured"]["locals"];
    let count = array(&body["locals"])?.len();
    let arguments = index(&body["arg_count"])?;
    if generic || arguments != 0 || count == 0 {
        return Err(Reason::Entry.into());
    }
    let mut walk = Walk {
        model,
        slots: (0..count)
            .map(|i| {
                Slot::Unidentified(if (1..=arguments).contains(&i) {
                    Origin::Parameter
                } else {
                    Origin::Unknown
                })
            })
            .collect(),
        operations: Vec::new(),
    };
    let blocks = control.blocks();
    let mut visited = vec![false; blocks.len()];
    let mut current = 0;
    loop {
        let at = |reason: Reason, statement| Error {
            block: Some(current),
            statement,
            ..reason.into()
        };
        if std::mem::replace(&mut visited[current], true) {
            return Err(at(Reason::Loop, None));
        }
        let block = &blocks[current];
        for (i, statement) in array(&block.source()["statements"])?.iter().enumerate() {
            walk.statement(statement)
                .map_err(|reason| at(reason, Some(i)))?;
        }
        let terminator = &block.source()["terminator"];
        let next = (|| -> Result<Option<usize>> {
            let kind = &terminator["kind"];
            match kind.as_str() {
                Some("Return") => return Ok(None),
                Some(_) => return Err(Reason::Abort),
                None => {}
            }
            let (kind, value) = tagged(kind)?;
            match kind {
                "Goto" => Ok(Some(index(&value["target"])?)),
                "Switch" => Err(Reason::Branch),
                "Abort" => Err(Reason::Abort),
                // A failed assertion panics, which the premises exclude.
                "Assert" => {
                    walk.consumes_nothing(&value["assert"], 0)?;
                    Ok(Some(index(&value["target"])?))
                }
                "Call" => {
                    let callee = block.callee().ok_or(Reason::Carrier)?.get();
                    let library = model.library(callee)?.ok_or(Reason::Callee)?;
                    if library == Library::GuardGlue {
                        return Err(Reason::Callee);
                    }
                    let site = model.site(current, terminator)?;
                    walk.call(library, &value["call"], site, locks)?;
                    Ok(Some(index(&value["target"])?))
                }
                "Drop" => {
                    let callee = block.callee().ok_or(Reason::Carrier)?.get();
                    let local = plain(&value["place"]).ok_or(Reason::Drop)?;
                    let (Some(Library::GuardGlue), Slot::Guard(lock)) =
                        (model.library(callee)?, walk.slot(local)?)
                    else {
                        return Err(Reason::Drop);
                    };
                    walk.slots[local] = Slot::Unidentified(Origin::Unknown);
                    walk.push(Kind::Release, lock, model.site(current, terminator)?)?;
                    Ok(Some(index(&value["target"])?))
                }
                _ => Err(Reason::Control),
            }
        })()
        .map_err(|reason| at(reason, None))?;
        match next {
            Some(target) => current = target,
            None => break,
        }
    }
    // Every guard must be released or forgotten on the path it was taken.
    if walk.slots.iter().any(|slot| slot.owns()) {
        return Err(Error {
            block: Some(current),
            ..Reason::Drop.into()
        });
    }
    Ok(walk.operations)
}

/// Reads the acquisition skeleton of each entry function, one thread per entry.
///
/// An entry must be a local, non-generic function without parameters. Its normal
/// path from block 0 must reach `Return` without a branch, a revisited block, or an
/// abort. Unwind successors must exist and are not followed; a failed assertion is
/// treated as a panic, which the premises exclude. Each call must be `Mutex::lock`,
/// `Result::unwrap`, `Result::expect`, `mem::drop`, or `mem::forget`, and every
/// destructor a precise `MutexGuard` drop. A `lock` receiver must be a shared borrow
/// of a local `static` of type `std::sync::Mutex<T>`, passed on only by reborrow or
/// move. A guard leaves only through a release or `mem::forget`.
///
/// # Errors
/// Refuses the whole read at the first entry outside this profile. A refusal never
/// yields a partial skeleton, and an unidentified lock never becomes another lock.
pub fn skeleton<'a>(
    input: LlbcDocument<'a>,
    entries: &[&[&str]],
) -> std::result::Result<Skeleton<'a>, Error> {
    if entries.is_empty() {
        return Err(Reason::Entry.into());
    }
    if entries.len() > MAX_THREADS {
        return Err(Reason::Limit.into());
    }
    let document = parse_exact(input.as_str())?;
    let model = Model::new(&document)?;
    let mut locks = Locks {
        model: &model,
        table: Vec::new(),
        indices: BTreeMap::new(),
    };
    let mut threads = Vec::with_capacity(entries.len());
    for (position, path) in entries.iter().enumerate() {
        let located = |error: Error| Error {
            entry: Some(position),
            ..error
        };
        let control = super::inspect(input, path).map_err(|source| located(source.into()))?;
        let operations = read(&model, &control, &mut locks).map_err(located)?;
        threads.push(Thread {
            entry: path.iter().map(|part| (*part).to_owned()).collect(),
            function: control.subject().get(),
            operations,
        });
    }
    Ok(Skeleton {
        input,
        format: FORMAT,
        version: VERSION,
        profile: PROFILE,
        assumptions: ASSUMPTIONS,
        locks: locks.table,
        threads,
    })
}

#[cfg(test)]
mod tests;
