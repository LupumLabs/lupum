use super::*;

use alloc::string::ToString;
use alloc::vec;
use proptest::prelude::*;
use serde_json::json;

use crate::kripke::Resource;

/// The packaged skeleton, kept byte-identical to Horatio's pinned capture
/// by the repository package-fixture gate.
const GOLDEN: &str = include_str!("../../../tests/fixtures/static_locks.skeleton.json");
const FILE: &str = "horatio/tests/fixtures/static_locks.rs";
const RANKS: [(&str, u32); 3] = [
    ("static_locks::A", 0),
    ("static_locks::B", 1),
    ("static_locks::C", 2),
];
const ROOM: Limits = Limits {
    states: 256,
    edges: 1024,
    work: 100_000,
    trace_links: 255,
};
const A: LockId = LockId::new(0);
const B: LockId = LockId::new(1);
const C: LockId = LockId::new(2);

fn golden() -> Value {
    serde_json::from_str(GOLDEN).unwrap()
}

/// The golden skeleton with the threads of `entries`, in this order.
fn scenario(entries: &[&str]) -> String {
    let mut value = golden();
    let threads = value["threads"].as_array().unwrap().clone();
    let chosen = entries
        .iter()
        .map(|entry| {
            threads
                .iter()
                .find(|thread| thread["entry"][1] == *entry)
                .unwrap()
                .clone()
        })
        .collect();
    value["threads"] = Value::Array(chosen);
    value.to_string()
}

fn site(line: u32, column: u32) -> SourceSite {
    SourceSite {
        file: FILE.to_owned(),
        line,
        column,
    }
}

fn wait(thread: usize, entry: &str, lock: &str, line: u32, column: u32) -> SourceWait {
    SourceWait {
        thread,
        entry: format!("static_locks::{entry}"),
        lock: format!("static_locks::{lock}"),
        site: site(line, column),
    }
}

fn step(thread: usize, op: Op, line: u32, column: u32) -> SourceStep {
    SourceStep {
        thread,
        op,
        site: site(line, column),
    }
}

fn out_of_order(
    thread: usize,
    entry: &str,
    at: (u32, u32),
    held: &str,
    requested: &str,
) -> Unordered {
    Unordered::OutOfOrder {
        thread,
        entry: format!("static_locks::{entry}"),
        site: site(at.0, at.1),
        held: format!("static_locks::{held}"),
        requested: format!("static_locks::{requested}"),
    }
}

fn unbalanced(thread: usize, entry: &str, lock: &str) -> Unordered {
    Unordered::Unbalanced {
        thread,
        entry: format!("static_locks::{entry}"),
        lock: format!("static_locks::{lock}"),
    }
}

fn op(op: Op, line: u32, column: u32) -> SourceOp {
    SourceOp {
        op,
        site: site(line, column),
    }
}

#[test]
fn the_golden_skeleton_lowers_with_one_cut() {
    let lowered = lower(GOLDEN).unwrap();
    assert_eq!(
        lowered.locks,
        ["static_locks::A", "static_locks::B", "static_locks::C"]
    );
    assert_eq!(
        lowered.entries,
        [
            "static_locks::ab",
            "static_locks::ba",
            "static_locks::c_only",
            "static_locks::reenter",
            "static_locks::forget_a",
            "static_locks::early",
            "static_locks::through_local",
            "static_locks::moved",
        ]
    );
    assert_eq!(
        lowered.sites[0],
        [
            op(Op::Acquire(A), 11, 14),
            op(Op::Acquire(B), 12, 14),
            op(Op::Release(B), 13, 1),
            op(Op::Release(A), 13, 1),
        ]
    );
    assert_eq!(
        lowered.sites[1],
        [
            op(Op::Acquire(B), 16, 13),
            op(Op::Acquire(A), 17, 13),
            op(Op::Release(A), 18, 5),
            op(Op::Release(B), 19, 5),
        ]
    );
    assert_eq!(
        lowered.sites[2],
        [op(Op::Acquire(C), 23, 13), op(Op::Release(C), 24, 5)]
    );
    // The reading keeps both acquires and both releases; the model keeps the
    // operations up to the second acquire.
    assert_eq!(
        lowered.sites[3],
        [
            op(Op::Acquire(A), 28, 17),
            op(Op::Acquire(A), 29, 18),
            op(Op::Release(A), 30, 5),
            op(Op::Release(A), 31, 5),
        ]
    );
    assert_eq!(
        lowered.cuts(),
        [Cut {
            thread: 3,
            position: 1,
            lock: A,
            site: site(29, 18),
            dropped: 2,
        }]
    );
}

#[test]
fn ab_ba_is_out_of_order_and_waits_in_a_cycle() {
    let lowered = lower(&scenario(&["ab", "ba"])).unwrap();
    assert_eq!(lowered.cuts(), &[] as &[Cut]);
    assert_eq!(
        verdict(&lowered, &RANKS, ROOM),
        Ok(SourceVerdict::Stuck {
            order: out_of_order(1, "ba", (17, 13), "B", "A"),
            diagnosis: SourceDiagnosis::Cycle(vec![
                wait(0, "ab", "B", 12, 14),
                wait(1, "ba", "A", 17, 13),
            ]),
            trace: vec![
                step(0, Op::Acquire(A), 11, 14),
                step(1, Op::Acquire(B), 16, 13),
            ],
        })
    );
}

#[test]
fn ab_ab_is_ordered_and_explores_complete() {
    let lowered = lower(&scenario(&["ab", "ab"])).unwrap();
    assert_eq!(verdict(&lowered, &RANKS, ROOM), Ok(SourceVerdict::Ordered));
    // The law and the explorer agree.
    assert!(matches!(
        deadlock::check_locks(lowered.programs(), ROOM),
        Outcome::Complete(_)
    ));
}

#[test]
fn a_re_acquire_is_cut_and_waits_on_itself() {
    let lowered = lower(&scenario(&["reenter"])).unwrap();
    assert_eq!(
        lowered.cuts(),
        [Cut {
            thread: 0,
            position: 1,
            lock: A,
            site: site(29, 18),
            dropped: 2,
        }]
    );
    assert_eq!(
        lowered.programs(),
        &Programs::new(3, vec![vec![Op::Acquire(A), Op::Acquire(A)]]).unwrap()
    );
    let found = verdict(&lowered, &RANKS, ROOM).unwrap();
    assert_eq!(
        found,
        SourceVerdict::Stuck {
            order: unbalanced(0, "reenter", "A"),
            diagnosis: SourceDiagnosis::Cycle(vec![wait(0, "reenter", "A", 29, 18)]),
            trace: vec![step(0, Op::Acquire(A), 28, 17)],
        }
    );
    let text = report(&lowered, &found);
    assert!(text.contains(
        "`static_locks::reenter` (thread 0) acquires `static_locks::A` again at \
         horatio/tests/fixtures/static_locks.rs:29:18 while it holds it."
    ));
    assert!(text.contains("drops the 2 operations after it"));
    assert!(text.contains(CYCLE));
    assert!(text.contains(PREMISES));
    assert!(text.contains(CYCLE_PROGRAM));
}

#[test]
fn a_forgotten_guard_leaves_a_later_thread_waiting() {
    let lowered = lower(&scenario(&["forget_a", "early"])).unwrap();
    let found = verdict(&lowered, &RANKS, ROOM).unwrap();
    assert_eq!(
        found,
        SourceVerdict::Stuck {
            order: unbalanced(0, "forget_a", "A"),
            diagnosis: SourceDiagnosis::Leak {
                waiter: wait(1, "early", "A", 40, 13),
                holder: 0,
                entry: "static_locks::forget_a".to_owned(),
                acquired: site(35, 13),
            },
            trace: vec![step(0, Op::Acquire(A), 35, 13)],
        }
    );
    let text = report(&lowered, &found);
    assert!(text.contains(
        "`static_locks::forget_a` (thread 0) acquired `static_locks::A` at \
         horatio/tests/fixtures/static_locks.rs:35:13 and finished without a release."
    ));
    assert!(text.contains(LEAK));
    assert!(text.contains(LEAK_PROGRAM));
    assert!(!text.contains(CYCLE));
}

#[test]
fn a_bystander_finishes_before_the_cycle() {
    let lowered = lower(&scenario(&["ab", "ba", "c_only"])).unwrap();
    let Ok(SourceVerdict::Stuck {
        order,
        diagnosis,
        trace,
    }) = verdict(&lowered, &RANKS, ROOM)
    else {
        panic!("the bystander does not change the verdict kind");
    };
    assert_eq!(order, out_of_order(1, "ba", (17, 13), "B", "A"));
    assert_eq!(
        diagnosis,
        SourceDiagnosis::Cycle(vec![wait(0, "ab", "B", 12, 14), wait(1, "ba", "A", 17, 13),])
    );
    // A stuck state has no enabled thread, so the bystander has finished.
    let bystander: Vec<_> = trace.iter().filter(|step| step.thread == 2).collect();
    assert_eq!(
        bystander,
        [
            &step(2, Op::Acquire(C), 23, 13),
            &step(2, Op::Release(C), 24, 5)
        ]
    );
    assert_eq!(trace.len(), 4);
}

#[test]
fn an_unordered_model_can_explore_free() {
    let lowered = lower(&scenario(&["ab", "c_only"])).unwrap();
    let ranks = [
        ("static_locks::A", 1),
        ("static_locks::B", 0),
        ("static_locks::C", 2),
    ];
    let found = verdict(&lowered, &ranks, ROOM).unwrap();
    assert_eq!(
        found,
        SourceVerdict::Free {
            order: out_of_order(0, "ab", (12, 14), "A", "B"),
        }
    );
    let text = report(&lowered, &found);
    assert!(text.contains(FREE));
    assert!(text.contains(PREMISES));
}

#[test]
fn an_ordered_report_states_the_premises() {
    let lowered = lower(&scenario(&["ab", "c_only"])).unwrap();
    let text = report(&lowered, &SourceVerdict::Ordered);
    assert!(text.contains("the lock order law applies"));
    assert!(text.contains(&format!("{FREE} {PREMISES}")));
}

#[test]
fn a_small_budget_leaves_the_verdict_open() {
    let lowered = lower(&scenario(&["ab", "ba"])).unwrap();
    let limits = Limits { states: 2, ..ROOM };
    let found = verdict(&lowered, &RANKS, limits).unwrap();
    assert_eq!(
        found,
        SourceVerdict::Incomplete(Unsettled::Stop(Stop::Budget(Resource::States)))
    );
    assert!(report(&lowered, &found).starts_with("No verdict"));
}

#[test]
fn each_lock_needs_one_rank() {
    let lowered = lower(&scenario(&["ab", "ba"])).unwrap();
    let rank = |name: &str| Err(WireError::Rank(name.to_owned()));
    assert_eq!(
        verdict(&lowered, &RANKS[..2], ROOM),
        rank("static_locks::C")
    );
    let mut unknown = RANKS.to_vec();
    unknown.push(("static_locks::D", 3));
    assert_eq!(verdict(&lowered, &unknown, ROOM), rank("static_locks::D"));
    let mut twice = RANKS.to_vec();
    twice.push(("static_locks::A", 3));
    assert_eq!(verdict(&lowered, &twice, ROOM), rank("static_locks::A"));
}

/// The golden skeleton after `edit`, lowered.
fn edited(edit: impl FnOnce(&mut Value)) -> Result<Lowered, WireError> {
    let mut value = golden();
    edit(&mut value);
    lower(&value.to_string())
}

/// The site of the first operation of the first thread.
fn site_of(v: &mut Value) -> &mut Value {
    &mut v["threads"][0]["operations"][0]["site"]
}

#[test]
fn the_parse_boundary_refuses_each_malformed_skeleton() {
    let refused = |edit: fn(&mut Value)| edited(edit).unwrap_err();
    assert_eq!(
        refused(|v| v["extra"] = json!(0)),
        WireError::Shape("skeleton")
    );
    assert_eq!(refused(|v| v["format"] = json!("x")), WireError::Format);
    assert_eq!(refused(|v| v["version"] = json!(2)), WireError::Version(2));
    assert_eq!(
        refused(|v| v["version"] = json!(-1)),
        WireError::Number("version")
    );
    assert_eq!(refused(|v| v["profile"] = json!("x")), WireError::Profile);
    assert_eq!(
        refused(|v| {
            let _ = v["assumptions"].as_array_mut().unwrap().pop();
        }),
        WireError::Profile
    );
    assert_eq!(
        refused(|v| v["locks"][1]["path"] = v["locks"][0]["path"].clone()),
        WireError::DuplicateLock(1)
    );
    assert_eq!(
        refused(|v| v["locks"][2]["global"] = json!(0)),
        WireError::DuplicateLock(2)
    );
    assert_eq!(
        refused(|v| v["locks"][0]["path"] = json!([])),
        WireError::Shape("lock path")
    );
    assert_eq!(
        refused(|v| v["threads"][1]["operations"][0]["lock"] = json!(3)),
        WireError::LockIndex {
            thread: 1,
            position: 0
        }
    );
    assert_eq!(
        refused(|v| v["threads"][1]["operations"][0]["lock"] = json!(65_536)),
        WireError::LockIndex {
            thread: 1,
            position: 0
        }
    );
    assert_eq!(
        refused(|v| v["threads"][0]["operations"][0]["op"] = json!("wait")),
        WireError::Shape("operation op")
    );
    assert_eq!(
        refused(|v| site_of(v)["line"] = json!(0)),
        WireError::Number("site line")
    );
    assert_eq!(
        refused(|v| site_of(v)["line"] = json!(1.5)),
        WireError::Number("site line")
    );
    assert_eq!(
        refused(|v| site_of(v)["column"] = json!(1_u64 << 32)),
        WireError::Number("site column")
    );
    assert_eq!(
        refused(|v| site_of(v)["block"] = json!(-1)),
        WireError::Number("site block")
    );
    // Without its first acquire, `ab` releases `A` unheld.
    assert!(matches!(
        refused(|v| {
            let _ = v["threads"][0]["operations"]
                .as_array_mut()
                .unwrap()
                .remove(0);
        }),
        WireError::Program(ProgramError::UnheldRelease { .. })
    ));
    assert_eq!(
        refused(|v| v["threads"] = Value::Array(vec![v["threads"][0].clone(); 65])),
        WireError::Program(ProgramError::TooManyThreads { count: 65 })
    );
}

#[test]
fn the_size_bound_is_exact() {
    let mut text = String::from(GOLDEN);
    text.push_str(&" ".repeat(MAX_INPUT - text.len()));
    assert!(lower(&text).is_ok());
    text.push(' ');
    assert_eq!(lower(&text).unwrap_err(), WireError::TooLarge);
    assert_eq!(lower("{").unwrap_err(), WireError::Json);
}

/// Every value in `value`, by JSON pointer.
fn pointers(value: &Value, at: &str, out: &mut Vec<String>) {
    out.push(at.to_owned());
    match value {
        Value::Array(items) => {
            for (index, item) in items.iter().enumerate() {
                pointers(item, &format!("{at}/{index}"), out);
            }
        }
        Value::Object(map) => {
            for (key, item) in map {
                pointers(item, &format!("{at}/{key}"), out);
            }
        }
        _ => {}
    }
}

/// One value of each JSON type.
fn kinds() -> [Value; 6] {
    [
        Value::Null,
        json!(true),
        json!(0),
        json!(""),
        json!([]),
        json!({}),
    ]
}

fn same_kind(left: &Value, right: &Value) -> bool {
    core::mem::discriminant(left) == core::mem::discriminant(right)
}

#[test]
fn every_type_change_in_the_golden_skeleton_is_refused() {
    let value = golden();
    let mut all = Vec::new();
    pointers(&value, "", &mut all);
    for pointer in &all {
        for kind in kinds() {
            if same_kind(value.pointer(pointer).unwrap(), &kind) {
                continue;
            }
            let mut mutated = value.clone();
            *mutated.pointer_mut(pointer).unwrap() = kind.clone();
            assert!(
                lower(&mutated.to_string()).is_err(),
                "{pointer} as {kind} was accepted"
            );
        }
    }
}

/// A random well-formed table: each thread releases only locks that it holds
/// under the set reading, and may acquire a held lock again.
fn arb_table() -> impl Strategy<Value = (usize, Vec<Vec<SourceOp>>)> {
    let step = (any::<bool>(), 0..64_usize, 1..=u32::MAX, 1..=u32::MAX);
    (
        1..=4_usize,
        prop::collection::vec(prop::collection::vec(step, 0..8), 0..4),
    )
        .prop_map(|(locks, threads)| {
            let rows = threads
                .into_iter()
                .map(|steps| {
                    let mut held = BTreeSet::new();
                    steps
                        .into_iter()
                        .map(|(release, pick, line, column)| {
                            let holding: Vec<usize> = held.iter().copied().collect();
                            let op = if release && !holding.is_empty() {
                                let lock = holding[pick % holding.len()];
                                let _ = held.remove(&lock);
                                Op::Release(LockId::new(u16::try_from(lock).unwrap()))
                            } else {
                                let lock = pick % locks;
                                let _ = held.insert(lock);
                                Op::Acquire(LockId::new(u16::try_from(lock).unwrap()))
                            };
                            SourceOp {
                                op,
                                site: SourceSite {
                                    file: format!("f{pick}.rs"),
                                    line,
                                    column,
                                },
                            }
                        })
                        .collect()
                })
                .collect();
            (locks, rows)
        })
}

fn encode(locks: usize, rows: &[Vec<SourceOp>]) -> Value {
    let locks: Vec<Value> = (0..locks)
        .map(|index| json!({"global": index * 7, "path": ["crate", format!("L{index}")]}))
        .collect();
    let threads: Vec<Value> = rows
        .iter()
        .enumerate()
        .map(|(index, row)| {
            let operations: Vec<Value> = row
                .iter()
                .map(|entry| {
                    let (kind, lock) = match entry.op {
                        Op::Acquire(lock) => ("acquire", lock),
                        Op::Release(lock) => ("release", lock),
                    };
                    json!({
                        "op": kind,
                        "lock": lock.index(),
                        "site": {
                            "block": 0,
                            "file": entry.site.file,
                            "line": entry.site.line,
                            "column": entry.site.column,
                        },
                    })
                })
                .collect();
            json!({
                "entry": ["crate", format!("t{index}")],
                "function": index,
                "operations": operations,
            })
        })
        .collect();
    json!({
        "format": FORMAT,
        "version": VERSION,
        "profile": PROFILE,
        "assumptions": ASSUMPTIONS,
        "locks": locks,
        "threads": threads,
    })
}

/// The first acquire of a held lock in `row`, as a reference for [`cut`].
fn first_re_acquire(row: &[SourceOp]) -> Option<usize> {
    let mut held = BTreeSet::new();
    for (position, entry) in row.iter().enumerate() {
        match entry.op {
            Op::Acquire(lock) if !held.insert(lock.index()) => return Some(position),
            Op::Acquire(_) => {}
            Op::Release(lock) => {
                let _ = held.remove(&lock.index());
            }
        }
    }
    None
}

/// The program and the cut of one row, by [`first_re_acquire`].
fn reference(thread: usize, row: &[SourceOp]) -> (Vec<Op>, Option<Cut>) {
    let ops = |row: &[SourceOp]| row.iter().map(|entry| entry.op).collect();
    let Some(position) = first_re_acquire(row) else {
        return (ops(row), None);
    };
    let Op::Acquire(lock) = row[position].op else {
        unreachable!("a re-acquire is an acquire")
    };
    let cut = Cut {
        thread,
        position,
        lock,
        site: row[position].site.clone(),
        dropped: row.len() - position - 1,
    };
    (ops(&row[..=position]), Some(cut))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Encoding a table and lowering it gives the table back, with the cuts
    /// at the first re-acquire of each thread.
    #[test]
    fn the_wire_format_round_trips((locks, rows) in arb_table()) {
        let lowered = lower(&encode(locks, &rows).to_string()).unwrap();
        prop_assert_eq!(&lowered.sites, &rows);
        let names: Vec<String> = (0..locks).map(|index| format!("crate::L{index}")).collect();
        prop_assert_eq!(&lowered.locks, &names);
        let mut programs = Vec::new();
        let mut cuts = Vec::new();
        for (thread, row) in rows.iter().enumerate() {
            let (program, cut) = reference(thread, row);
            programs.push(program);
            cuts.extend(cut);
        }
        prop_assert_eq!(lowered.cuts(), &cuts[..]);
        prop_assert_eq!(lowered.programs(), &Programs::new(locks, programs).unwrap());
    }

    /// A type change, a removed key, or an added key anywhere in a valid
    /// skeleton is refused, never a panic.
    #[test]
    fn a_key_or_type_mutation_is_refused(
        (locks, rows) in arb_table(),
        target in any::<prop::sample::Index>(),
        kind in 0..6_usize,
        mutation in 0..3_u8,
    ) {
        let value = encode(locks, &rows);
        let mut all = Vec::new();
        pointers(&value, "", &mut all);
        let mut mutated = value.clone();
        let slot = mutated.pointer_mut(&all[target.index(all.len())]).unwrap();
        match (mutation, &mut *slot) {
            (1, Value::Object(map)) => {
                let _ = map.insert("extra".to_owned(), Value::Null);
            }
            (2, Value::Object(map)) if !map.is_empty() => {
                let key = map.keys().nth(kind % map.len()).unwrap().clone();
                let _ = map.remove(&key);
            }
            _ => {
                let others: Vec<Value> =
                    kinds().into_iter().filter(|other| !same_kind(other, slot)).collect();
                *slot = others[kind % others.len()].clone();
            }
        }
        prop_assert!(lower(&mutated.to_string()).is_err());
    }

    /// Corrupted text lowers or is refused, never a panic.
    #[test]
    fn corrupted_text_never_panics(
        target in any::<prop::sample::Index>(),
        byte in any::<u8>(),
    ) {
        let mut bytes = GOLDEN.as_bytes().to_vec();
        let index = target.index(bytes.len());
        bytes[index] = byte;
        if let Ok(text) = core::str::from_utf8(&bytes) {
            let _ = lower(text);
        }
    }
}
