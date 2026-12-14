//! Independent winning moves for the native spoiler tests.

use issy::bisimulation::{Challenge, Steps};

pub fn targets(table: &Steps, origin: usize) -> impl Iterator<Item = usize> {
    (0..table.states()).filter(move |&target| table.steps(origin, target))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Move {
    from_left: bool,
    label: usize,
    target: usize,
}

fn winning_moves(
    left: &[Steps],
    right: &[Steps],
    won: &[Vec<bool>],
    p: usize,
    q: usize,
) -> Vec<Move> {
    let mut choices = Vec::new();
    for (label, (l, r)) in left.iter().zip(right).enumerate() {
        for target in targets(l, p) {
            if targets(r, q).all(|answer| won[target][answer]) {
                choices.push(Move {
                    from_left: true,
                    label,
                    target,
                });
            }
        }
        for target in targets(r, q) {
            if targets(l, p).all(|answer| won[answer][target]) {
                choices.push(Move {
                    from_left: false,
                    label,
                    target,
                });
            }
        }
    }
    choices
}

pub fn check_forced_moves(left: &[Steps], right: &[Steps], records: &[Challenge]) {
    let mut won = vec![vec![false; right[0].states()]; left[0].states()];
    let mut stable = false;
    for _ in 0..=left[0].states() * right[0].states() {
        let next: Vec<Vec<_>> = (0..left[0].states())
            .map(|p| {
                (0..right[0].states())
                    .map(|q| !winning_moves(left, right, &won, p, q).is_empty())
                    .collect()
            })
            .collect();
        if next == won {
            stable = true;
            break;
        }
        won = next;
    }
    assert!(stable, "finite winning relation stabilizes");
    for rec in records {
        assert_eq!(
            winning_moves(left, right, &won, rec.left, rec.right),
            [Move {
                from_left: true,
                label: rec.label,
                target: rec.target
            }]
        );
    }
}
