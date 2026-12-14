//! Closed, stateful Rust contact proof experiment.

#![allow(dead_code)]

struct State {
    occupied: Vec<bool>,
    attempts: u8,
}

struct Full {
    capacity: usize,
    attempt: u8,
}

fn reserve_first(state: &mut State) -> Result<usize, Full> {
    state.attempts = match state.attempts.checked_add(1) {
        Some(attempt) => attempt,
        None => panic!(),
    };
    let mut index = 0;
    while index < state.occupied.len() {
        if !state.occupied[index] {
            state.occupied[index] = true;
            return Ok(index);
        }
        index += 1;
    }
    Err(Full {
        capacity: state.occupied.len(),
        attempt: state.attempts,
    })
}

fn reserve_owned(mut state: State) -> (Result<usize, Full>, State) {
    let result = reserve_first(&mut state);
    (result, state)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_returns_preserve_the_reservation_contract() {
        for length in 0..=8 {
            for mask in 0..1usize << length {
                let before: Vec<_> = (0..length).map(|i| mask & (1 << i) != 0).collect();
                for attempts in [0, 254] {
                    let (result, after) = reserve_owned(State {
                        occupied: before.clone(),
                        attempts,
                    });
                    assert_eq!(after.attempts, attempts + 1);
                    assert_eq!(after.occupied.len(), before.len());
                    match result {
                        Ok(index) => {
                            assert!(!before[index]);
                            assert!(before[..index].iter().all(|occupied| *occupied));
                            for (position, occupied) in after.occupied.iter().enumerate() {
                                assert_eq!(*occupied, position == index || before[position]);
                            }
                        }
                        Err(full) => {
                            assert!(before.iter().all(|occupied| *occupied));
                            assert_eq!(after.occupied, before);
                            assert_eq!(full.capacity, before.len());
                            assert_eq!(full.attempt, after.attempts);
                        }
                    }
                }
            }
        }
    }

    #[test]
    #[should_panic]
    fn overflow_remains_a_panic_with_optimizations() {
        let _ = reserve_owned(State {
            occupied: vec![false],
            attempts: 255,
        });
    }
}
