//! Actual callers of admitted Boolean expressions.

#![allow(dead_code, unused_variables)]

include!("subject.rs");

pub fn scoped_second(first: bool, second: bool) -> bool {
    issy::issy! { term if first then second else second }
}

issy::issy! {
    assert definition implication_reflexive (first :: bool) (second :: bool) where
        if first then if second then first else True else True
}

fn selected(enabled: bool, requested: bool, previous: bool) -> bool {
    issy::issy! { term if enabled then requested else previous }
}

pub fn replace_selected<F>(enabled: bool, requested: bool, target: &mut (bool, F)) -> (bool, bool) {
    let value = selected(enabled, requested, target.0);
    let replaced = vave::cell::replace(vav::cell::Replace::new(value), &mut target.0);
    (*replaced.previous(), *replaced.current())
}

pub fn replace_twice<F>(
    first_enabled: bool,
    requested: bool,
    second_enabled: bool,
    target: &mut (bool, F),
) -> ((bool, bool), (bool, bool)) {
    let first = replace_selected(first_enabled, requested, target);
    let second = replace_selected(second_enabled, first.0, target);
    (first, second)
}

#[derive(Debug, PartialEq, Eq)]
pub enum SelectionError {
    Rejected,
}

pub fn try_replace_selected<F>(
    enabled: bool,
    requested: bool,
    reject: bool,
    target: &mut (bool, F),
) -> Result<(bool, bool), SelectionError> {
    let returned = replace_selected(enabled, requested, target);
    if reject {
        Err(SelectionError::Rejected)
    } else {
        Ok(returned)
    }
}

#[test]
fn sequential_replacements_use_the_returned_value_and_updated_state() {
    for first_enabled in [false, true] {
        for requested in [false, true] {
            for second_enabled in [false, true] {
                for previous in [false, true] {
                    let frame = String::from("untouched");
                    let address = frame.as_ptr();
                    let mut target = (previous, frame);
                    let middle = if first_enabled { requested } else { previous };
                    let final_value = if second_enabled { previous } else { middle };
                    assert_eq!(
                        replace_twice(first_enabled, requested, second_enabled, &mut target),
                        ((previous, middle), (middle, final_value))
                    );
                    assert_eq!(target.0, final_value);
                    assert_eq!(target.1, "untouched");
                    assert_eq!(target.1.as_ptr(), address);
                }
            }
        }
    }
}

#[test]
fn typed_rejection_retains_the_mutation_and_frame() {
    for enabled in [false, true] {
        for requested in [false, true] {
            for reject in [false, true] {
                for previous in [false, true] {
                    let frame = String::from("untouched");
                    let address = frame.as_ptr();
                    let mut target = (previous, frame);
                    let selected = if enabled { requested } else { previous };
                    let expected = if reject {
                        Err(SelectionError::Rejected)
                    } else {
                        Ok((previous, selected))
                    };
                    assert_eq!(
                        try_replace_selected(enabled, requested, reject, &mut target),
                        expected
                    );
                    assert_eq!(target.0, selected);
                    assert_eq!(target.1, "untouched");
                    assert_eq!(target.1.as_ptr(), address);
                }
            }
        }
    }
}

#[test]
fn replaces_the_selected_cell_and_preserves_its_frame() {
    for enabled in [false, true] {
        for requested in [false, true] {
            for previous in [false, true] {
                let frame = String::from("untouched");
                let address = frame.as_ptr();
                let mut target = (previous, frame);
                let selected = if enabled { requested } else { previous };
                assert_eq!(
                    replace_selected(enabled, requested, &mut target),
                    (previous, selected)
                );
                assert_eq!(target.0, selected);
                assert_eq!(target.1, "untouched");
                assert_eq!(target.1.as_ptr(), address);
            }
        }
    }
}

#[test]
fn selects_the_second_input() {
    for first in [false, true] {
        for value in [false, true] {
            assert_eq!(second(first, value), value);
            assert_eq!(scoped_second(first, value), value);
        }
    }
}
