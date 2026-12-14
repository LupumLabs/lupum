//! Native reply-buffer limits across exact quotient maps.

use issy::bisimulation::{
    Challenge, Fault, Spoiler, SpoilerBudget, SpoilerQuery, SpoilerRefusal, SpoilerResource, Steps,
    Verdict,
};

mod spoiler_moves;

use spoiler_moves::check_forced_moves;

const SOURCE_WINDOWS: [(usize, usize); 6] = [(1, 2), (3, 2), (2, 2), (0, 4), (2, 4), (0, 6)];
const QUOTIENT_WINDOWS: [(usize, usize); 6] = [(1, 2), (3, 2), (2, 2), (0, 4), (2, 4), (2, 5)];
const STATE_IMAGE: [usize; 13] = [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11];
const LEAF_WORD: [usize; 7] = [0, 1, 2, 3, 1, 4, 0];

fn step_table(states: usize, edges: &[(usize, usize)]) -> Steps {
    let mut steps = Steps::empty(states).unwrap();
    for &(from, to) in edges {
        assert!(steps.connect(from, to));
    }
    steps
}

fn right_edges() -> Vec<(usize, usize)> {
    let mut edges = Vec::new();
    for (parent, (start, count)) in SOURCE_WINDOWS.into_iter().enumerate() {
        edges.extend((start..start + count).map(|leaf| (6 + parent, leaf)));
        edges.push((12, 6 + parent));
    }
    edges
}

fn challenge(
    left: usize,
    right: usize,
    label: usize,
    target: usize,
    window: (usize, usize),
    depth: usize,
) -> Challenge {
    Challenge {
        left,
        right,
        label,
        from_left: true,
        target,
        replies_start: window.0,
        replies_len: window.1,
        depth,
    }
}

fn records(leaves: usize, prefix_len: usize, windows: [(usize, usize); 6]) -> Vec<Challenge> {
    let mut records: Vec<_> = (0..leaves)
        .map(|right| challenge(2, right, 1, 3, (0, 0), 1))
        .collect();
    records.extend(
        windows
            .into_iter()
            .enumerate()
            .map(|(p, window)| challenge(1, leaves + p, 0, 2, window, 2)),
    );
    records.push(challenge(0, leaves + 6, 0, 1, (prefix_len, 6), 3));
    records
}

fn contents(word: &[usize]) -> u64 {
    word.iter().fold(0, |mask, &key| mask | (1 << key))
}

fn window_fits(buffer: &[usize], set: u64) -> bool {
    buffer
        .windows(set.count_ones() as usize)
        .any(|window| contents(window) == set)
}

#[test]
fn preserving_source_steps_can_add_a_defender_reply() {
    let left = [step_table(2, &[(0, 1)])];
    let right = [step_table(2, &[])];
    let challenges = [challenge(0, 0, 0, 1, (0, 0), 1)];
    let witness = Spoiler {
        challenges: &challenges,
        replies: &[],
        root: 0,
    };
    assert_eq!(witness.check(&left, &right), Verdict::Apart { depth: 1 });
    assert_eq!(
        witness.check(&left, &left),
        Verdict::Invalid {
            record: 0,
            fault: Fault::Omitted
        }
    );
}

#[test]
fn quotient_can_require_more_reply_storage() {
    // The backup left states bisimulate the right sinks and their predecessors.
    // They defeat right challenges at the root and parents.
    let left = [
        step_table(5, &[(0, 1), (0, 4), (1, 2), (1, 3), (4, 3)]),
        step_table(5, &[(2, 3)]),
    ];
    let edges = right_edges();
    let right = [step_table(13, &edges), step_table(13, &[])];
    let new_edges: Vec<_> = edges
        .iter()
        .map(|&(from, to)| (STATE_IMAGE[from], STATE_IMAGE[to]))
        .collect();
    let new_right = [step_table(12, &new_edges), step_table(12, &[])];
    for (old, new) in right.iter().zip(&new_right) {
        for (state, &image) in STATE_IMAGE.iter().enumerate() {
            let targets = (0..old.states())
                .filter(|&next| old.steps(state, next))
                .map(|next| STATE_IMAGE[next])
                .fold(0, |mask, key| mask | (1 << key));
            assert_eq!(targets, new.targets(image));
        }
    }

    let source_records = records(6, 6, SOURCE_WINDOWS);
    let source_buffer: Vec<_> = (0..12).collect();
    let source = Spoiler {
        challenges: &source_records,
        replies: &source_buffer,
        root: 12,
    };
    let target_records = records(5, 7, QUOTIENT_WINDOWS);
    let mut target_buffer = LEAF_WORD.to_vec();
    target_buffer.extend(5..11);
    let target = Spoiler {
        challenges: &target_records,
        replies: &target_buffer,
        root: 11,
    };
    // Each root and parent record is the only winning move at its pair.
    check_forced_moves(&left, &right, &source_records);
    check_forced_moves(&left, &new_right, &target_records);
    let budget = SpoilerBudget {
        labels: 2,
        records: 13,
        replies: 12,
        depth: 3,
    };
    let query = SpoilerQuery { left: 0, right: 12 };
    let mapped_query = SpoilerQuery { left: 0, right: 11 };
    assert_eq!(
        source.check_with_budget(&left, &right, query, budget),
        Ok(Verdict::Apart { depth: 3 })
    );
    assert_eq!(
        target.check_with_budget(&left, &new_right, mapped_query, budget),
        Err(SpoilerRefusal::Resource {
            resource: SpoilerResource::Replies,
            supplied: 13,
            limit: 12
        })
    );
    assert_eq!(
        target.check_with_budget(
            &left,
            &new_right,
            mapped_query,
            SpoilerBudget {
                replies: 13,
                ..budget
            }
        ),
        Ok(Verdict::Apart { depth: 3 })
    );

    let required: Vec<_> = (5..11).map(|parent| new_right[0].targets(parent)).collect();
    assert!(required.iter().all(|&set| window_fits(&LEAF_WORD, set)));
    for mut code in 0..5_usize.pow(6) {
        let word = core::array::from_fn::<_, 6, _>(|_| {
            let letter = code % 5;
            code /= 5;
            letter
        });
        assert!(required.iter().any(|&set| !window_fits(&word, set)));
    }
}
