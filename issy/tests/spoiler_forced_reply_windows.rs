//! Native reply storage with every reachable challenge forced.

use issy::bisimulation::{
    Challenge, Spoiler, SpoilerBudget, SpoilerQuery, SpoilerRefusal, SpoilerResource, Steps,
    Verdict,
};

mod spoiler_moves;

use spoiler_moves::{check_forced_moves, targets};

const LEAVES: usize = 22;
const MIDDLE: usize = LEAVES - 6;
const SECOND_COPY: usize = MIDDLE + 3;
const SOURCE_ROOT: usize = LEAVES + 2 * MIDDLE + 9;
const BAD_LEAF: usize = 0;
const DEAD: usize = 1;
const PARENT: usize = 2;
const BACKUP: usize = 3;
const ROOT: usize = 4;
const MARKER: usize = 0;
const CHILD_LABEL: usize = 1;
const ROOT_LABEL: usize = 2;

fn image(state: usize) -> usize {
    match state.cmp(&SECOND_COPY) {
        core::cmp::Ordering::Equal => 2,
        core::cmp::Ordering::Greater => state - 1,
        core::cmp::Ordering::Less => state,
    }
}

fn sparse_windows() -> Vec<(usize, usize)> {
    let end = SECOND_COPY + 1;
    let mut windows: Vec<_> = (1..=MIDDLE).map(|i| (2, 3 + i)).collect();
    windows.extend((3..SECOND_COPY).map(|start| (start, end)));
    windows.extend([
        (3, SECOND_COPY),
        (0, end),
        (1, end + 1),
        (2, LEAVES),
        (0, LEAVES),
        (0, 2),
        (end, LEAVES),
        (1, 3),
        (SECOND_COPY, end + 1),
    ]);
    windows
}

fn steps(states: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Steps {
    let mut steps = Steps::empty(states).unwrap();
    for (p, q) in edges {
        assert!(steps.connect(p, q));
    }
    steps
}

fn systems(windows: &[(usize, usize)]) -> ([Steps; 3], [Steps; 3]) {
    let left = [
        steps(5, [(BAD_LEAF, DEAD)]),
        steps(5, [(PARENT, BAD_LEAF), (PARENT, DEAD), (BACKUP, DEAD)]),
        steps(5, [(ROOT, PARENT), (ROOT, BACKUP)]),
    ];
    let right = [
        steps(SOURCE_ROOT + 1, []),
        steps(
            SOURCE_ROOT + 1,
            windows
                .iter()
                .enumerate()
                .flat_map(|(i, &(lo, hi))| (lo..hi).map(move |leaf| (LEAVES + i, leaf))),
        ),
        steps(
            SOURCE_ROOT + 1,
            (LEAVES..SOURCE_ROOT).map(|parent| (SOURCE_ROOT, parent)),
        ),
    ];
    (left, right)
}

fn quotient(source: &[Steps; 3]) -> [Steps; 3] {
    source.map(|old| {
        let new = steps(
            old.states() - 1,
            (0..old.states())
                .flat_map(|s| targets(&old, s).map(move |target| (image(s), image(target)))),
        );
        for state in 0..old.states() {
            let expected = targets(&old, state).fold(0u64, |mask, t| mask | (1 << image(t)));
            assert_eq!(expected, new.targets(image(state)));
        }
        new
    })
}

fn challenge(
    left: usize,
    right: usize,
    label: usize,
    target: usize,
    start: usize,
    len: usize,
    depth: usize,
) -> Challenge {
    Challenge {
        left,
        right,
        from_left: true,
        label,
        target,
        replies_start: start,
        replies_len: len,
        depth,
    }
}

fn wire(
    leaves: usize,
    leaf_word: &[usize],
    windows: &[(usize, usize)],
    mapped: bool,
) -> (Vec<Challenge>, Vec<usize>) {
    let mut records: Vec<_> = (0..leaves)
        .map(|leaf| challenge(BAD_LEAF, leaf, MARKER, DEAD, 0, 0, 1))
        .collect();
    for (i, &(lo, hi)) in windows.iter().enumerate() {
        let mut set: Vec<_> = (lo..hi)
            .map(|j| if mapped { image(j) } else { j })
            .collect();
        set.sort_unstable();
        set.dedup();
        let start = leaf_word
            .windows(set.len())
            .position(|window| {
                let mut sorted = window.to_vec();
                sorted.sort_unstable();
                sorted == set
            })
            .expect("the exact set occurs in the leaf word");
        records.push(challenge(
            PARENT,
            leaves + i,
            CHILD_LABEL,
            BAD_LEAF,
            start,
            set.len(),
            2,
        ));
    }
    records.push(challenge(
        ROOT,
        leaves + windows.len(),
        ROOT_LABEL,
        PARENT,
        leaf_word.len(),
        windows.len(),
        3,
    ));
    let mut replies = leaf_word.to_vec();
    replies.extend(leaves..leaves + windows.len());
    (records, replies)
}

fn check(
    left: &[Steps],
    right: &[Steps],
    records: &[Challenge],
    replies: &[usize],
    cap: usize,
) -> Result<Verdict, SpoilerRefusal> {
    Spoiler {
        challenges: records,
        replies,
        root: records.len() - 1,
    }
    .check_with_budget(
        left,
        right,
        SpoilerQuery {
            left: ROOT,
            right: right[0].states() - 1,
        },
        SpoilerBudget {
            labels: 3,
            records: SOURCE_ROOT + 1,
            replies: cap,
            depth: 3,
        },
    )
}

#[test]
fn a_single_merge_preserves_forced_challenges_with_a_larger_buffer() {
    let windows = sparse_windows();
    assert_eq!(windows.len(), 41);
    let (left, source) = systems(&windows);
    let target = quotient(&source);
    assert_eq!((source[0].states(), target[0].states()), (64, 63));
    let leaf_source: Vec<_> = (0..LEAVES).collect();
    let leaf_target: Vec<_> = (0..SECOND_COPY)
        .chain(SECOND_COPY + 1..LEAVES)
        .chain([SECOND_COPY + 1, 2])
        .chain((4..SECOND_COPY).rev())
        .map(image)
        .collect();
    assert_eq!(leaf_target.len(), 38);
    let (source_records, old) = wire(LEAVES, &leaf_source, &windows, false);
    let (target_records, new) = wire(LEAVES - 1, &leaf_target, &windows, true);
    assert_eq!((old.len(), new.len()), (63, 79));
    assert_eq!((source_records.len(), target_records.len()), (64, 63));
    assert_eq!(
        check(&left, &source, &source_records, &old, 63),
        Ok(Verdict::Apart { depth: 3 })
    );
    assert_eq!(
        check(&left, &target, &target_records, &new, 79),
        Ok(Verdict::Apart { depth: 3 })
    );
    assert_eq!(
        check(&left, &target, &target_records, &new, 78),
        Err(SpoilerRefusal::Resource {
            resource: SpoilerResource::Replies,
            supplied: 79,
            limit: 78
        })
    );
    check_forced_moves(&left, &source, &source_records);
    check_forced_moves(&left, &target, &target_records);
}
