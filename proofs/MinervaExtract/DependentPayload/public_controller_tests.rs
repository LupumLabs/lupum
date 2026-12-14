use super::*;

// An independent list/array oracle deliberately does not mirror the enum matches.
fn parts(store: Store) -> (Vec<usize>, [bool; 2]) {
    match store {
        Store::Empty => (vec![], [false, false]),
        Store::Only0 { open0 } => (vec![0], [open0, false]),
        Store::Only1 { open1 } => (vec![1], [false, open1]),
        Store::Both01 { open0, open1 } => (vec![0, 1], [open0, open1]),
        Store::Both10 { open0, open1 } => (vec![1, 0], [open0, open1]),
    }
}

fn assemble(fifo: &[usize], open: [bool; 2]) -> Store {
    match fifo {
        [] => Store::Empty,
        [0] => Store::Only0 { open0: open[0] },
        [1] => Store::Only1 { open1: open[1] },
        [0, 1] => Store::Both01 {
            open0: open[0],
            open1: open[1],
        },
        [1, 0] => Store::Both10 {
            open0: open[0],
            open1: open[1],
        },
        _ => panic!("invalid oracle FIFO"),
    }
}

fn stores() -> Vec<Store> {
    let mut result = vec![Store::Empty];
    for bit in [false, true] {
        result.push(Store::Only0 { open0: bit });
        result.push(Store::Only1 { open1: bit });
        for other in [false, true] {
            result.push(Store::Both01 {
                open0: bit,
                open1: other,
            });
            result.push(Store::Both10 {
                open0: bit,
                open1: other,
            });
        }
    }
    result
}

fn requests() -> [Request; 7] {
    [
        Request::Return,
        Request::Maintain,
        Request::RetireOldest,
        Request::Use {
            equal0: false,
            equal1: false,
        },
        Request::Use {
            equal0: true,
            equal1: false,
        },
        Request::Use {
            equal0: false,
            equal1: true,
        },
        Request::Use {
            equal0: true,
            equal1: true,
        },
    ]
}

fn oracle(store: Store, input: Request) -> Option<(ReplyCode, Vec<usize>, [bool; 2])> {
    let (mut fifo, mut open) = parts(store);
    let code = match input {
        Request::Return => {
            let free = (0..2).find(|i| !fifo.contains(i))?;
            fifo.push(free);
            open[free] = true;
            if free == 0 {
                ReplyCode::Keep0
            } else {
                ReplyCode::Keep1
            }
        }
        Request::Maintain => ReplyCode::Tick,
        Request::RetireOldest => {
            let head = *fifo.first()?;
            fifo.remove(0);
            open[head] = false;
            if head == 0 {
                ReplyCode::Drop0
            } else {
                ReplyCode::Drop1
            }
        }
        Request::Use { equal0, equal1 } => {
            let equal = [equal0, equal1];
            if equal.iter().filter(|bit| **bit).count() > 1
                || (0..2).any(|i| equal[i] && !fifo.contains(&i))
            {
                return None;
            }
            match (0..2).find(|i| equal[*i] && open[*i]) {
                Some(i) => {
                    open[i] = false;
                    if i == 0 {
                        ReplyCode::Enter0
                    } else {
                        ReplyCode::Enter1
                    }
                }
                None => ReplyCode::Unavailable,
            }
        }
    };
    Some((code, fifo, open))
}

#[test]
fn exhaustive_environment_domains_codes_and_success_predictions() {
    let mut counts = [0; 4];
    let mut descriptors = Vec::new();
    assert_eq!(stores().len(), 13);
    for store in stores() {
        for input in requests() {
            match (observe(store, input), oracle(store, input)) {
                (None, None) => (),
                (Some(boundary), Some((expected, fifo, open))) => {
                    assert_eq!(choose(boundary), expected, "{store:?} {input:?}");
                    assert_eq!(next_control(boundary), control(assemble(&fifo, open)));
                    assert_eq!(before(boundary), control(store));
                    assert_eq!(request(boundary), input);
                    if !descriptors.contains(&boundary) {
                        descriptors.push(boundary);
                    }
                    let kind = match input {
                        Request::Return => 0,
                        Request::Maintain => 1,
                        Request::RetireOldest => 2,
                        Request::Use { .. } => 3,
                    };
                    counts[kind] += 1;
                }
                pair => panic!("observer domain differs for {store:?} {input:?}: {pair:?}"),
            }
        }
    }
    assert_eq!(counts, [5, 13, 12, 33]);
    assert_eq!(descriptors.len(), 45);
}

#[test]
fn repeated_fill_enter_retire_preserves_chronological_order() {
    let mut store = Store::Empty;
    let mut apply = |input: Request, code: ReplyCode| {
        let boundary = observe(store, input).expect("admitted trace event");
        assert_eq!(choose(boundary), code);
        // The external oracle models completed packet/permission effects;
        // the actual controller predicts only FIFO/occupancy bookkeeping.
        let (_, fifo, open) = oracle(store, input).unwrap();
        store = assemble(&fifo, open);
        assert_eq!(next_control(boundary), control(store));
    };
    apply(Request::Return, ReplyCode::Keep0);
    apply(Request::Return, ReplyCode::Keep1);
    for _ in 0..128 {
        apply(
            Request::Use {
                equal0: true,
                equal1: false,
            },
            ReplyCode::Enter0,
        );
        apply(
            Request::Use {
                equal0: true,
                equal1: false,
            },
            ReplyCode::Unavailable,
        );
        apply(Request::RetireOldest, ReplyCode::Drop0);
        apply(Request::Return, ReplyCode::Keep0);
        apply(Request::RetireOldest, ReplyCode::Drop1);
        apply(Request::Return, ReplyCode::Keep1);
    }
    assert_eq!(
        store,
        Store::Both01 {
            open0: true,
            open1: true
        }
    );
}

#[test]
fn equality_and_current_permission_are_independently_necessary() {
    let both_open = Store::Both01 {
        open0: true,
        open1: true,
    };
    let query0 = Request::Use {
        equal0: true,
        equal1: false,
    };
    let query1 = Request::Use {
        equal0: false,
        equal1: true,
    };
    assert_eq!(
        choose(observe(both_open, query0).unwrap()),
        ReplyCode::Enter0
    );
    assert_eq!(
        choose(observe(both_open, query1).unwrap()),
        ReplyCode::Enter1
    );
    let revoked0 = Store::Both01 {
        open0: false,
        open1: true,
    };
    assert_eq!(
        choose(observe(revoked0, query0).unwrap()),
        ReplyCode::Unavailable
    );
}

#[test]
fn non_use_observations_do_not_disclose_hidden_permissions() {
    for first in stores() {
        for second in stores() {
            if control(first) == control(second) {
                for input in [Request::Return, Request::Maintain, Request::RetireOldest] {
                    assert_eq!(observe(first, input), observe(second, input));
                }
            }
        }
    }
}

#[test]
fn malformed_observation_is_not_a_protocol_unavailability() {
    assert_eq!(observe(Store::Empty, Request::RetireOldest), None);
    assert_eq!(
        observe(
            Store::Both10 {
                open0: false,
                open1: false
            },
            Request::Return
        ),
        None
    );
    assert_eq!(
        observe(
            Store::Empty,
            Request::Use {
                equal0: true,
                equal1: false
            }
        ),
        None
    );
    assert_eq!(
        observe(
            Store::Both01 {
                open0: true,
                open1: true
            },
            Request::Use {
                equal0: true,
                equal1: true
            }
        ),
        None
    );
    assert_eq!(
        observe(
            Store::Empty,
            Request::Use {
                equal0: false,
                equal1: false
            }
        ),
        Some(Boundary::Using(UseView::Empty))
    );
}
