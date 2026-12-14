//! Native controls for `Minerva.Verification.DotMapRekey`. Every input is
//! covered and internally disjoint. Some pairs deliberately disagree about
//! one dot's owner or value, outside the immutable-write discipline.

use std::collections::{BTreeMap, BTreeSet};

use minerva::metis::{Dot, DotFun, DotMap, DotSet, Dotted};

type Frame = Dotted<DotMap<u8, DotFun<u8>>>;
type Rebind = fn(Dot, u8, u8) -> (u8, u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Unseen,
    Removed,
    Live(u8, u8),
}

const CELLS: [Cell; 6] = [
    Cell::Unseen,
    Cell::Removed,
    Cell::Live(0, 0),
    Cell::Live(0, 1),
    Cell::Live(1, 0),
    Cell::Live(1, 1),
];

fn dots<const N: usize>() -> [Dot; N] {
    std::array::from_fn(|i| Dot::from_parts(0, 2 * u64::try_from(i).unwrap() + 1).unwrap())
}

fn frame<const N: usize>(cells: [Cell; N]) -> Frame {
    let mut children = BTreeMap::<u8, DotFun<u8>>::new();
    let mut context = DotSet::new();
    for (dot, cell) in dots::<N>().into_iter().zip(cells) {
        if cell != Cell::Unseen {
            assert!(context.insert(dot));
        }
        if let Cell::Live(key, value) = cell {
            assert!(children.entry(key).or_default().insert(dot, value));
        }
    }
    Frame::try_new(DotMap::from_disjoint(children).unwrap(), context).unwrap()
}

fn project(s: &Frame, bind: Rebind) -> Frame {
    let mut children = BTreeMap::<u8, DotFun<u8>>::new();
    // Repeated keys in from_disjoint replace whole children. Group the
    // bindings first to preserve distinct dots under one new key.
    for (&key, child) in s.store() {
        for (dot, &value) in child.iter() {
            let (key, value) = bind(dot, key, value);
            assert!(children.entry(key).or_default().insert(dot, value));
        }
    }
    Frame::try_new(
        DotMap::from_disjoint(children).unwrap(),
        s.context().clone(),
    )
    .unwrap()
}

fn both_merges(left: &Frame, right: &Frame) -> Frame {
    let mut received = left.clone();
    received.merge_from(right);
    assert_eq!(received, left.merge(right));
    received
}

fn same_key_tests(dot: Dot, a: Cell, b: Cell, bind: Rebind) -> bool {
    match (a, b) {
        (Cell::Live(k, x), Cell::Live(l, y)) => {
            (k == l) == (bind(dot, k, x).0 == bind(dot, l, y).0)
        }
        _ => true,
    }
}

fn join(a: Cell, b: Cell) -> Cell {
    match (a, b) {
        (Cell::Unseen, cell) | (cell, Cell::Unseen) => cell,
        (Cell::Live(k, _), Cell::Live(l, _)) if k == l => a,
        _ => Cell::Removed,
    }
}

fn collapse(_: Dot, _: u8, value: u8) -> (u8, u8) {
    (0, value)
}

fn split(_: Dot, _: u8, value: u8) -> (u8, u8) {
    (value, value)
}

#[test]
fn exact_pair_criterion_on_all_two_dot_frames() {
    let states = CELLS.map(|a| CELLS.map(|b| [a, b])).concat();
    let bindings: [Rebind; 3] = [
        collapse,
        split,
        // Injective at each dot, with a deliberately lossy payload.
        |dot, key, _| (key ^ u8::from(dot.counter() == 1), 0),
    ];
    for &a in &states {
        let left = frame(a);
        for &b in &states {
            let right = frame(b);
            let received = both_merges(&left, &right);
            assert_eq!(received, frame([join(a[0], b[0]), join(a[1], b[1])]));
            for bind in bindings {
                let target = both_merges(&project(&left, bind), &project(&right, bind));
                let expected = dots::<2>()
                    .into_iter()
                    .enumerate()
                    .all(|(i, d)| same_key_tests(d, a[i], b[i], bind));
                assert_eq!(target == project(&received, bind), expected, "{a:?} {b:?}");
            }
        }
    }
}

#[test]
fn cross_key_conflict_is_hidden_by_collapsing_keys() {
    let a = frame([Cell::Live(0, 0), Cell::Unseen]);
    let b = frame([Cell::Live(1, 0), Cell::Unseen]);
    let removed = frame([Cell::Removed, Cell::Unseen]);
    assert_eq!(both_merges(&a, &b), removed);
    assert_eq!(
        both_merges(&project(&a, collapse), &project(&b, collapse)),
        a
    );
    assert_ne!(project(&removed, collapse), a);
}

#[test]
fn splitting_a_key_by_value_erases_an_ordered_winner() {
    let a = frame([Cell::Live(0, 0), Cell::Unseen]);
    let b = frame([Cell::Live(0, 1), Cell::Unseen]);
    assert_eq!(both_merges(&a, &b), a);
    assert_eq!(both_merges(&b, &a), b);
    assert_eq!(
        both_merges(&project(&a, split), &project(&b, split)),
        frame([Cell::Removed, Cell::Unseen])
    );
}

#[test]
fn distinct_writes_share_a_key_but_keep_independent_lifetimes() {
    let a = frame([Cell::Live(0, 0), Cell::Unseen]);
    let b = frame([Cell::Unseen, Cell::Live(1, 1)]);
    let remove_a = Frame::from_context(a.context().clone());
    let mut source = a.clone();
    let mut target = project(&a, collapse);
    for message in [&b, &remove_a, &a, &b] {
        source.merge_from(message);
        target.merge_from(&project(message, collapse));
        assert_eq!(target, project(&source, collapse));
    }
    assert_eq!(target, frame([Cell::Removed, Cell::Live(0, 1)]));
}

#[test]
fn one_key_display_separates_exactly_with_the_four_required_probes() {
    let cells = [Cell::Unseen, Cell::Removed, Cell::Live(0, 0)];
    let states = cells.map(|a| cells.map(|b| [a, b])).concat();
    let frames: Vec<_> = states.iter().copied().map(frame).collect();
    // Each row records presence of key zero under all nine cumulative messages.
    let mut rows = Vec::new();
    for start in &frames {
        let mut row = 0u16;
        for (i, query) in frames.iter().enumerate() {
            if both_merges(start, query).store().get(&0).is_some() {
                row |= 1 << i;
            }
        }
        rows.push(row);
    }

    let mut required = 0u16;
    for (i, [a, b]) in states.into_iter().enumerate() {
        if (a == Cell::Removed) != (b == Cell::Removed) {
            required |= 1 << i;
        }
    }
    assert_eq!(required.count_ones(), 4);
    for family in 0..(1u16 << frames.len()) {
        let answers: BTreeSet<_> = rows.iter().map(|row| row & family).collect();
        assert_eq!(
            answers.len() == 9,
            family & required == required,
            "{family:09b}"
        );
    }
}

const HELD: Cell = Cell::Live(0, 0);

// One independent copy, updated after each read. A sweep never inspects
// the context, payload or number of live dots.
fn sweep<const N: usize>(start: &Frame, order: &[usize]) -> Vec<[bool; 2]> {
    let mut receiver = start.clone();
    let mut replies = Vec::new();
    for (i, &dot) in order.iter().enumerate() {
        let mut message = [Cell::Removed; N];
        for &remaining in &order[i..] {
            message[remaining] = Cell::Unseen;
        }
        replies.push([Cell::Unseen, HELD].map(|treatment| {
            message[dot] = treatment;
            receiver = both_merges(&receiver, &frame(message));
            receiver.store().get(&0).is_some()
        }));
    }
    replies
}

fn sparse<const N: usize>() -> impl Iterator<Item = [Cell; N]> {
    (0..3usize.pow(N.try_into().unwrap()))
        .map(|mut word| {
            std::array::from_fn(|_| {
                let cell = [Cell::Unseen, Cell::Removed, HELD][word % 3];
                word /= 3;
                cell
            })
        })
        .filter(|cells| cells.iter().filter(|&&c| c == HELD).count() <= 2)
}

#[test]
fn three_adaptive_copies_recover_all_five_dot_states_with_at_most_two_live() {
    let mut checked = 0;
    for cells in sparse::<5>() {
        let start = frame(cells);
        let mut todo: Vec<_> = (0..5).collect();
        let mut guess = [HELD; 5];
        for _ in 0..3 {
            let row = sweep::<5>(&start, &todo);
            if let Some(i) = row.iter().rposition(|[visible, _]| *visible) {
                // The last suffix with a visible key starts at a live dot.
                todo.remove(i);
            } else {
                for (dot, [_, offered]) in todo.iter().copied().zip(row) {
                    guess[dot] = if offered { Cell::Unseen } else { Cell::Removed };
                }
                break;
            }
        }
        assert_eq!(guess, cells);
        checked += 1;
    }
    assert_eq!(checked, 192);
}

#[test]
fn three_fixed_sweeps_suffice_on_four_dots_with_at_most_two_live() {
    let orders = [[1, 2, 3, 0], [2, 0, 3, 1], [0, 1, 3, 2]];
    let mut answers = BTreeSet::new();
    for cells in sparse::<4>() {
        let start = frame(cells);
        assert!(answers.insert(orders.map(|order| sweep::<4>(&start, &order))));
    }
    assert_eq!(answers.len(), 72);
}

// Each bit asks whether the sweep detects unseen versus removed at one
// dot, with two *other* dots live. There are 10 pairs and 3 targets per pair.
fn distinctions(order: &[usize; 5]) -> u32 {
    let mut mask = 0;
    for x in 0..5 {
        for y in x + 1..5 {
            let mut base = [Cell::Removed; 5];
            base[x] = HELD;
            base[y] = HELD;
            let removed = sweep::<5>(&frame(base), order);
            for d in (0..5).filter(|&d| d != x && d != y) {
                let mut other = base;
                other[d] = Cell::Unseen;
                let unseen = sweep::<5>(&frame(other), order);
                mask = (mask << 1) | u32::from(unseen != removed);
            }
        }
    }
    mask
}

#[test]
fn every_triple_of_fixed_five_dot_sweeps_misses_a_masked_difference() {
    let orders: BTreeSet<_> = (0..120)
        .map(|mut n| {
            let mut rest = vec![0, 1, 2, 3, 4];
            std::array::from_fn(|_| {
                let i = n % rest.len();
                n /= rest.len();
                rest.remove(i)
            })
        })
        .collect();
    assert_eq!(orders.len(), 120);
    let masks: Vec<_> = orders.iter().map(distinctions).collect();
    for &a in &masks {
        // Each order exposes exactly the last member of each triple.
        assert_eq!(a.count_ones(), 10);
        for &b in &masks {
            for &c in &masks {
                assert_ne!(a | b | c, (1 << 30) - 1);
            }
        }
    }
}
