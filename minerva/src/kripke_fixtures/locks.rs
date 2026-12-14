//! Lowers a horatio lock skeleton to lock programs and maps each verdict back
//! to source sites.
//!
//! The skeleton arrives as JSON text. [`lower`] validates it once, at the parse
//! boundary: the size, the closed key set of every object, the exact format,
//! version, profile, and premises, unique locks, and lock indices inside the
//! table. [`Programs::new`] then checks the programs. No input makes it panic.
//! Duplicate keys in one object keep the last value, as `serde_json` reads them.
//!
//! Horatio reads and this adapter models. A non-reentrant mutex does not return
//! from an acquire by its holder, so the adapter ends a thread at its first such
//! acquire and records a [`Cut`]. The standard library can also panic there;
//! the model does not distinguish the two.
//!
//! A verdict is a theorem about the lock model. [`PREMISES`] names what must be
//! true for it to apply to the Rust program.

extern crate alloc;

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use serde_json::{Map, Value};

use crate::deadlock::{
    self, Diagnosis, LockId, LockState, Malformed, Op, OrderRefusal, ProgramError, Programs,
    ThreadId,
};
use crate::kripke::{Limits, Outcome, Stop, TraceStep};

const FORMAT: &str = "minerva-lock-skeleton";
const VERSION: u64 = 1;
const PROFILE: &str = "static-mutex-straight-line-v1";
/// The premises of the profile, in the order horatio writes them.
const ASSUMPTIONS: [&str; 5] = [
    "pinned_charon_keeps_calls_drops_and_borrows",
    "one_normal_path_per_entry",
    "no_thread_panics",
    "locks_are_local_static_std_mutexes",
    "entries_are_the_only_threads",
];
/// The largest accepted input, in bytes.
const MAX_INPUT: usize = 1 << 20;

/// What must be true for a verdict about the model to apply to the program.
const PREMISES: &str = "Horatio reads the skeleton correctly from the ULLBC, \
and no proof supports this reading. Charon keeps the calls, drops and borrows that horatio \
reads. Each entry function has one path, and no thread panics, so no mutex becomes \
poisoned. Each lock is a local `static` `std::sync::Mutex`. The entry functions are the \
only threads, and no other code holds these locks.";
/// The claim of a free verdict. [`PREMISES`] follows it.
const FREE: &str = "The lock model of the skeleton is deadlock free. This is a \
theorem about the model, not about the Rust program. It applies to the program only when \
these premises are true.";
/// The model half of a stuck verdict with a cycle.
const CYCLE: &str = "The model reaches a state where the named threads wait in a \
cycle at the named `lock` calls.";
/// The model half of a stuck verdict with a leak.
const LEAK: &str = "The model reaches a state where the named thread waits at \
the named `lock` call for a lock that a finished thread still holds.";
/// Introduces [`PREMISES`] in a stuck verdict.
const STUCK_PREMISES: &str = "This is a theorem about the model, not about the \
Rust program. It applies to the program only when these premises are true.";
/// The program half of a stuck verdict with a cycle.
const CYCLE_PROGRAM: &str = "Under the same premises, the program can reach a \
state where these calls do not return. At a re-acquire, the standard library can also panic.";
/// The program half of a stuck verdict with a leak.
const LEAK_PROGRAM: &str = "Under the same premises, the program can reach a \
state where this call does not return.";

/// Why a skeleton was refused.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
enum WireError {
    #[error("the skeleton is larger than {MAX_INPUT} bytes")]
    TooLarge,
    #[error("the skeleton is not JSON")]
    Json,
    /// The named value has the wrong type or the wrong key set.
    #[error("{0} does not have the skeleton shape")]
    Shape(&'static str),
    #[error("the format is not {FORMAT}")]
    Format,
    #[error("version {0} is not version {VERSION}")]
    Version(u64),
    /// The profile or its premises differ from [`PROFILE`] and [`ASSUMPTIONS`].
    #[error("the profile is not {PROFILE} with its premises")]
    Profile,
    /// The lock at this index repeats the global or the path of an earlier lock.
    #[error("lock {0} repeats an earlier lock")]
    DuplicateLock(usize),
    #[error("thread {thread} at position {position} names a lock outside the table")]
    LockIndex { thread: usize, position: usize },
    /// The named number is not in its range.
    #[error("{0} is out of range")]
    Number(&'static str),
    /// The rank table misses, repeats, or does not know this lock.
    #[error("no single rank for lock {0}")]
    Rank(String),
    #[error(transparent)]
    Program(ProgramError),
}

/// A source position as horatio records it. Lines and columns count from one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SourceSite {
    file: String,
    line: u32,
    column: u32,
}

/// One operation as read, with its source site.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SourceOp {
    op: Op,
    site: SourceSite,
}

/// A thread ended at its first acquire of a lock that it already holds. The
/// model keeps that acquire, which never returns, and drops what follows.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cut {
    thread: usize,
    position: usize,
    lock: LockId,
    site: SourceSite,
    dropped: usize,
}

/// A skeleton lowered to programs. `sites[thread]` holds every operation as
/// read; the program of that thread is a prefix of it, shorter only at a cut.
/// Outside this module and its tests, every value comes from [`lower`].
#[derive(Clone, Debug)]
struct Lowered {
    programs: Programs,
    locks: Vec<String>,
    entries: Vec<String>,
    sites: Vec<Vec<SourceOp>>,
    cuts: Vec<Cut>,
}

/// A thread that waits at an acquire.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SourceWait {
    thread: usize,
    entry: String,
    lock: String,
    site: SourceSite,
}

/// A diagnosis of a stuck state, mapped to source sites.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SourceDiagnosis {
    /// Each thread waits for a lock that the next one holds, the last for a
    /// lock of the first.
    Cycle(Vec<SourceWait>),
    /// `waiter` waits for a lock that the finished thread `holder` acquired at
    /// `acquired` and did not release.
    Leak {
        waiter: SourceWait,
        holder: usize,
        entry: String,
        acquired: SourceSite,
    },
}

/// Why the lock order law does not apply.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Unordered {
    /// The thread ends holding the lock in the model.
    Unbalanced {
        thread: usize,
        entry: String,
        lock: String,
    },
    /// The acquire of `requested` at `site` comes while the thread holds
    /// `held`, which is not ranked below it.
    OutOfOrder {
        thread: usize,
        entry: String,
        site: SourceSite,
        held: String,
        requested: String,
    },
}

/// One step of the path to a stuck state.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SourceStep {
    thread: usize,
    op: Op,
    site: SourceSite,
}

/// Why a verdict is open.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Unsettled {
    /// The explorer stopped before it visited every reachable state.
    Stop(Stop<Malformed>),
    /// A model position has no source site, or a stuck state has no diagnosis.
    /// The lowering invariants and the diagnosis theorems exclude both.
    Unmapped,
}

/// The verdict for a lowered skeleton.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SourceVerdict {
    /// The ranks order every acquire: the model is deadlock free by the lock
    /// order law, without exploration.
    Ordered,
    /// The law does not apply, and exploration found no stuck state.
    Free { order: Unordered },
    /// The law does not apply, and exploration reached a stuck state.
    Stuck {
        order: Unordered,
        diagnosis: SourceDiagnosis,
        trace: Vec<SourceStep>,
    },
    /// No verdict.
    Incomplete(Unsettled),
}

type Object = Map<String, Value>;

/// `value` as an object with exactly the keys `keys`.
fn object<'a>(
    value: &'a Value,
    keys: &[&str],
    name: &'static str,
) -> Result<&'a Object, WireError> {
    match value {
        Value::Object(map)
            if map.len() == keys.len() && keys.iter().all(|key| map.contains_key(*key)) =>
        {
            Ok(map)
        }
        _ => Err(WireError::Shape(name)),
    }
}

fn get<'a>(map: &'a Object, key: &str, name: &'static str) -> Result<&'a Value, WireError> {
    map.get(key).ok_or(WireError::Shape(name))
}

fn string<'a>(value: &'a Value, name: &'static str) -> Result<&'a str, WireError> {
    value.as_str().ok_or(WireError::Shape(name))
}

fn array<'a>(value: &'a Value, name: &'static str) -> Result<&'a [Value], WireError> {
    match value {
        Value::Array(items) => Ok(items),
        _ => Err(WireError::Shape(name)),
    }
}

fn number(value: &Value, name: &'static str) -> Result<u64, WireError> {
    match value {
        Value::Number(number) => number.as_u64().ok_or(WireError::Number(name)),
        _ => Err(WireError::Shape(name)),
    }
}

/// A line or a column: at least one, at most `u32::MAX`.
fn position(value: &Value, name: &'static str) -> Result<u32, WireError> {
    match u32::try_from(number(value, name)?) {
        Ok(position) if position > 0 => Ok(position),
        _ => Err(WireError::Number(name)),
    }
}

/// A nonempty path of names, joined with `::`.
fn path(value: &Value, name: &'static str) -> Result<String, WireError> {
    let parts = array(value, name)?;
    if parts.is_empty() {
        return Err(WireError::Shape(name));
    }
    let mut joined = String::new();
    for (index, part) in parts.iter().enumerate() {
        if index > 0 {
            joined.push_str("::");
        }
        joined.push_str(string(part, name)?);
    }
    Ok(joined)
}

fn lock_table(value: &Value) -> Result<Vec<String>, WireError> {
    let items = array(value, "locks")?;
    let mut names = Vec::with_capacity(items.len());
    let mut seen_names = BTreeSet::new();
    let mut seen_globals = BTreeSet::new();
    for (index, item) in items.iter().enumerate() {
        let lock = object(item, &["global", "path"], "lock")?;
        let global = number(get(lock, "global", "lock")?, "lock global")?;
        let name = path(get(lock, "path", "lock")?, "lock path")?;
        if !seen_globals.insert(global) || !seen_names.insert(name.clone()) {
            return Err(WireError::DuplicateLock(index));
        }
        names.push(name);
    }
    Ok(names)
}

fn site(value: &Value) -> Result<SourceSite, WireError> {
    let site = object(value, &["block", "file", "line", "column"], "site")?;
    // The block names a ULLBC block, not a source position; only its type is checked.
    let _ = number(get(site, "block", "site")?, "site block")?;
    Ok(SourceSite {
        file: string(get(site, "file", "site")?, "site file")?.to_owned(),
        line: position(get(site, "line", "site")?, "site line")?,
        column: position(get(site, "column", "site")?, "site column")?,
    })
}

fn operation(value: &Value, locks: usize, thread: usize, at: usize) -> Result<SourceOp, WireError> {
    let operation = object(value, &["op", "lock", "site"], "operation")?;
    let index = number(get(operation, "lock", "operation")?, "operation lock")?;
    let lock = match u16::try_from(index) {
        Ok(lock) if usize::from(lock) < locks => LockId::new(lock),
        _ => {
            return Err(WireError::LockIndex {
                thread,
                position: at,
            });
        }
    };
    let op = match string(get(operation, "op", "operation")?, "operation op")? {
        "acquire" => Op::Acquire(lock),
        "release" => Op::Release(lock),
        _ => return Err(WireError::Shape("operation op")),
    };
    Ok(SourceOp {
        op,
        site: site(get(operation, "site", "operation")?)?,
    })
}

fn thread_table(
    value: &Value,
    locks: usize,
) -> Result<(Vec<String>, Vec<Vec<SourceOp>>), WireError> {
    let items = array(value, "threads")?;
    let mut entries = Vec::with_capacity(items.len());
    let mut sites = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let thread = object(item, &["entry", "function", "operations"], "thread")?;
        entries.push(path(get(thread, "entry", "thread")?, "thread entry")?);
        // The function names a ULLBC declaration; only its type is checked.
        let _ = number(get(thread, "function", "thread")?, "thread function")?;
        let operations = array(get(thread, "operations", "thread")?, "thread operations")?;
        let mut row = Vec::with_capacity(operations.len());
        for (at, value) in operations.iter().enumerate() {
            row.push(operation(value, locks, index, at)?);
        }
        sites.push(row);
    }
    Ok((entries, sites))
}

/// The program of each thread: its operations up to and including the first
/// acquire of a lock that it holds, with the cut there, if any.
fn cut(sites: &[Vec<SourceOp>], locks: usize) -> (Vec<Vec<Op>>, Vec<Cut>) {
    let mut programs = Vec::with_capacity(sites.len());
    let mut cuts = Vec::new();
    for (thread, row) in sites.iter().enumerate() {
        let mut held = alloc::vec![false; locks];
        let mut program = Vec::with_capacity(row.len());
        for (position, entry) in row.iter().enumerate() {
            program.push(entry.op);
            let (lock, now) = match entry.op {
                Op::Acquire(lock) => (lock, true),
                Op::Release(lock) => (lock, false),
            };
            let Some(slot) = held.get_mut(lock.index()) else {
                continue;
            };
            if now && *slot {
                cuts.push(Cut {
                    thread,
                    position,
                    lock,
                    site: entry.site.clone(),
                    dropped: row.len() - position - 1,
                });
                break;
            }
            *slot = now;
        }
        programs.push(program);
    }
    (programs, cuts)
}

/// Parse and validate a skeleton, cut each thread at its first re-acquire,
/// and build the programs.
///
/// # Errors
/// Returns the first refusal: size, JSON, shape, format, version, profile,
/// lock table, lock index, number range, or [`Programs::new`].
fn lower(text: &str) -> Result<Lowered, WireError> {
    if text.len() > MAX_INPUT {
        return Err(WireError::TooLarge);
    }
    let value: Value = serde_json::from_str(text).map_err(|_| WireError::Json)?;
    let top = object(
        &value,
        &[
            "format",
            "version",
            "profile",
            "assumptions",
            "locks",
            "threads",
        ],
        "skeleton",
    )?;
    if string(get(top, "format", "skeleton")?, "format")? != FORMAT {
        return Err(WireError::Format);
    }
    let version = number(get(top, "version", "skeleton")?, "version")?;
    if version != VERSION {
        return Err(WireError::Version(version));
    }
    if string(get(top, "profile", "skeleton")?, "profile")? != PROFILE {
        return Err(WireError::Profile);
    }
    let assumptions = array(get(top, "assumptions", "skeleton")?, "assumptions")?;
    let mut premises = Vec::with_capacity(assumptions.len());
    for assumption in assumptions {
        premises.push(string(assumption, "assumption")?);
    }
    if premises != ASSUMPTIONS {
        return Err(WireError::Profile);
    }
    let locks = lock_table(get(top, "locks", "skeleton")?)?;
    let (entries, sites) = thread_table(get(top, "threads", "skeleton")?, locks.len())?;
    let (threads, cuts) = cut(&sites, locks.len());
    let programs = Programs::new(locks.len(), threads).map_err(WireError::Program)?;
    Ok(Lowered {
        programs,
        locks,
        entries,
        sites,
        cuts,
    })
}

/// One rank per lock, in lock order, from `(lock path, rank)` pairs.
fn rank_table(locks: &[String], ranks: &[(&str, u32)]) -> Result<Vec<u32>, WireError> {
    let mut table: Vec<Option<u32>> = alloc::vec![None; locks.len()];
    for (name, rank) in ranks {
        let slot = locks
            .iter()
            .position(|lock| lock == name)
            .and_then(|index| table.get_mut(index));
        match slot {
            Some(slot) if slot.is_none() => *slot = Some(*rank),
            _ => return Err(WireError::Rank((*name).to_owned())),
        }
    }
    let mut ranks = Vec::with_capacity(locks.len());
    for (lock, rank) in locks.iter().zip(table) {
        ranks.push(rank.ok_or_else(|| WireError::Rank(lock.clone()))?);
    }
    Ok(ranks)
}

impl Lowered {
    const fn programs(&self) -> &Programs {
        &self.programs
    }

    fn cuts(&self) -> &[Cut] {
        &self.cuts
    }

    fn entry(&self, thread: usize) -> Option<&str> {
        self.entries.get(thread).map(String::as_str)
    }

    fn lock(&self, lock: LockId) -> Option<&str> {
        self.locks.get(lock.index()).map(String::as_str)
    }

    fn op(&self, thread: usize, position: usize) -> Option<&SourceOp> {
        self.sites.get(thread)?.get(position)
    }

    fn unordered(&self, refusal: OrderRefusal) -> Option<Unordered> {
        match refusal {
            // `verdict` passes one rank per lock.
            OrderRefusal::RankCount { .. } => None,
            OrderRefusal::Unbalanced { thread, lock } => Some(Unordered::Unbalanced {
                thread: thread.index(),
                entry: self.entry(thread.index())?.to_owned(),
                lock: self.lock(lock)?.to_owned(),
            }),
            OrderRefusal::OutOfOrder {
                site,
                held,
                requested,
            } => {
                let thread = site.thread.index();
                Some(Unordered::OutOfOrder {
                    thread,
                    entry: self.entry(thread)?.to_owned(),
                    site: self.op(thread, usize::from(site.position))?.site.clone(),
                    held: self.lock(held)?.to_owned(),
                    requested: self.lock(requested)?.to_owned(),
                })
            }
        }
    }

    /// `thread` at its next operation, an acquire of `lock`, in `state`.
    fn wait(&self, state: &LockState, thread: ThreadId, lock: LockId) -> Option<SourceWait> {
        let index = thread.index();
        let position = usize::from(state.position(thread)?);
        Some(SourceWait {
            thread: index,
            entry: self.entry(index)?.to_owned(),
            lock: self.lock(lock)?.to_owned(),
            site: self.op(index, position)?.site.clone(),
        })
    }

    fn diagnosis(&self, state: &LockState) -> Option<SourceDiagnosis> {
        match deadlock::diagnose(&self.programs, state)? {
            Diagnosis::Cycle(cycle) => {
                let mut waits = Vec::with_capacity(cycle.edges().len());
                for edge in cycle.edges() {
                    waits.push(self.wait(state, edge.waiter, edge.lock)?);
                }
                Some(SourceDiagnosis::Cycle(waits))
            }
            Diagnosis::Leak {
                waiter,
                lock,
                holder,
            } => {
                let index = holder.index();
                // The holder is finished, so its position is its program length.
                let length = usize::from(state.position(holder)?);
                let row = self.sites.get(index)?.get(..length)?;
                let acquired = row
                    .iter()
                    .rposition(|entry| entry.op == Op::Acquire(lock))?;
                Some(SourceDiagnosis::Leak {
                    waiter: self.wait(state, waiter, lock)?,
                    holder: index,
                    entry: self.entry(index)?.to_owned(),
                    acquired: row.get(acquired)?.site.clone(),
                })
            }
        }
    }

    fn trace(&self, steps: &[TraceStep<LockState, ThreadId>]) -> Option<Vec<SourceStep>> {
        let mut trace = Vec::with_capacity(steps.len());
        for step in steps {
            let thread = step.action.index();
            let position = usize::from(step.state.position(step.action)?.checked_sub(1)?);
            let entry = self.op(thread, position)?;
            trace.push(SourceStep {
                thread,
                op: entry.op,
                site: entry.site.clone(),
            });
        }
        Some(trace)
    }

    fn settle(&self, refusal: OrderRefusal, limits: Limits) -> Option<SourceVerdict> {
        let order = self.unordered(refusal)?;
        Some(match deadlock::check_locks(&self.programs, limits) {
            Outcome::Complete(_) => SourceVerdict::Free { order },
            Outcome::Violation { violation, .. } => match violation {},
            Outcome::Stuck { trace, .. } => SourceVerdict::Stuck {
                order,
                diagnosis: self.diagnosis(trace.last())?,
                trace: self.trace(trace.steps())?,
            },
            Outcome::Incomplete { reason, .. } => {
                SourceVerdict::Incomplete(Unsettled::Stop(reason))
            }
        })
    }
}

/// Decide the lowered model: the lock order law for `ranks` first, then
/// exploration within `limits` when the law does not apply.
///
/// # Errors
/// Returns [`WireError::Rank`] for a lock with no rank, two ranks, or no such lock.
fn verdict(
    lowered: &Lowered,
    ranks: &[(&str, u32)],
    limits: Limits,
) -> Result<SourceVerdict, WireError> {
    let table = rank_table(&lowered.locks, ranks)?;
    Ok(match deadlock::check_order(&lowered.programs, &table) {
        Ok(()) => SourceVerdict::Ordered,
        Err(refusal) => lowered
            .settle(refusal, limits)
            .unwrap_or(SourceVerdict::Incomplete(Unsettled::Unmapped)),
    })
}

fn at(site: &SourceSite) -> String {
    format!("{}:{}:{}", site.file, site.line, site.column)
}

fn named(lowered: &Lowered, lock: LockId) -> &str {
    lowered.lock(lock).unwrap_or("an unknown lock")
}

fn thread_name(lowered: &Lowered, thread: usize) -> String {
    format!(
        "`{}` (thread {thread})",
        lowered.entry(thread).unwrap_or("?")
    )
}

fn wait_line(wait: &SourceWait) -> String {
    format!(
        "`{}` (thread {}) waits at the `lock` call on `{}` at {}.",
        wait.entry,
        wait.thread,
        wait.lock,
        at(&wait.site)
    )
}

fn order_line(order: &Unordered) -> String {
    match order {
        Unordered::Unbalanced {
            thread,
            entry,
            lock,
        } => format!(
            "The lock order law does not apply: `{entry}` (thread {thread}) ends holding `{lock}` in the model."
        ),
        Unordered::OutOfOrder {
            thread,
            entry,
            site,
            held,
            requested,
        } => format!(
            "The lock order law does not apply: `{entry}` (thread {thread}) acquires `{requested}` at {} while it holds `{held}`, which is not ranked below it.",
            at(site)
        ),
    }
}

/// The verdict as text: the cuts, the finding with its source sites, and the
/// claim with its premises.
fn report(lowered: &Lowered, verdict: &SourceVerdict) -> String {
    let mut lines = Vec::new();
    for cut in &lowered.cuts {
        lines.push(format!(
            "{} acquires `{}` again at {} while it holds it. A non-reentrant mutex does not return from this call, so the model ends the thread there and drops the {} operations after it.",
            thread_name(lowered, cut.thread),
            named(lowered, cut.lock),
            at(&cut.site),
            cut.dropped
        ));
    }
    match verdict {
        SourceVerdict::Ordered => {
            lines.push("The ranks order every acquire, so the lock order law applies.".to_owned());
            lines.push(format!("{FREE} {PREMISES}"));
        }
        SourceVerdict::Free { order } => {
            lines.push(order_line(order));
            lines
                .push("Exploration visited every reachable state and found none stuck.".to_owned());
            lines.push(format!("{FREE} {PREMISES}"));
        }
        SourceVerdict::Stuck {
            order,
            diagnosis,
            trace,
        } => {
            lines.push(order_line(order));
            let mut path = String::from("Path to the stuck state:");
            for step in trace {
                let (verb, lock) = match step.op {
                    Op::Acquire(lock) => ("acquires", lock),
                    Op::Release(lock) => ("releases", lock),
                };
                let _ = write!(
                    path,
                    " {} {verb} `{}` at {};",
                    thread_name(lowered, step.thread),
                    named(lowered, lock),
                    at(&step.site)
                );
            }
            lines.push(path);
            match diagnosis {
                SourceDiagnosis::Cycle(waits) => {
                    lines.extend(waits.iter().map(wait_line));
                    lines.push(format!(
                        "{CYCLE} {STUCK_PREMISES} {PREMISES} {CYCLE_PROGRAM}"
                    ));
                }
                SourceDiagnosis::Leak {
                    waiter,
                    holder,
                    entry,
                    acquired,
                } => {
                    lines.push(wait_line(waiter));
                    lines.push(format!(
                        "`{entry}` (thread {holder}) acquired `{}` at {} and finished without a release.",
                        waiter.lock,
                        at(acquired)
                    ));
                    lines.push(format!("{LEAK} {STUCK_PREMISES} {PREMISES} {LEAK_PROGRAM}"));
                }
            }
        }
        SourceVerdict::Incomplete(Unsettled::Stop(stop)) => {
            lines.push(format!(
                "No verdict: the explorer stopped before it visited every reachable state ({stop})."
            ));
        }
        SourceVerdict::Incomplete(Unsettled::Unmapped) => {
            lines.push("No verdict: a model position has no source site.".to_owned());
        }
    }
    lines.join("\n")
}

#[cfg(test)]
mod tests;
