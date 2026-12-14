//! Native execution of the public macro and lexical capture boundary.

use issy::issy;

issy! {
    definition choose (condition :: bool) (value :: bool) where
        if condition then value else False
}

issy! { definition invert (value :: bool) where if value then False else True }

issy! { definition r#match (r#type :: bool) where r#type }
issy! { definition café (café :: bool) where café }
issy! { definition term (term :: bool) where term }
issy! { definition assert (assert :: bool) where assert }

#[test]
fn definitions_and_terms_agree_on_all_inputs() {
    for condition in [false, true] {
        for value in [false, true] {
            let result = issy! { term if condition then value else False };
            assert_eq!(result, condition && value);
            assert_eq!(result, choose(condition, value));
            assert_eq!(
                issy! { term if condition then condition else value },
                condition || value
            );
        }
        assert_eq!(r#match(condition), condition);
        assert_eq!(café(condition), condition);
        assert_eq!(term(condition), condition);
        assert_eq!(assert(condition), condition);
        assert_eq!(invert(condition), !condition);
        assert_eq!(issy! { term if condition then False else True }, !condition);
    }
    let constant = issy! { term False };
    assert!(!constant);
}

#[test]
fn terms_keep_lexical_bindings_and_primitive_types() {
    #[allow(non_camel_case_types, dead_code)]
    type bool = u8;
    let r#type = true;
    let café = false;
    let __issy_capture_0 = false;
    assert!(!issy! { term if r#type then café else True });
    assert!(!issy! { term if r#type then __issy_capture_0 else True });
    let r#type = false;
    assert!(issy! { term if r#type then café else True });
}

#[test]
fn same_spelling_from_distinct_macro_contexts_stays_distinct() {
    macro_rules! combine {
        ($outer:ident) => {{
            let flag = false;
            issy! { term if $outer then flag else True }
        }};
    }
    let flag = true;
    assert!(!combine!(flag));
    let flag = false;
    assert!(combine!(flag));
}

#[test]
fn terms_read_the_current_boolean_without_moving_its_owner() {
    let mut flag = true;
    assert!(issy! { term flag });
    flag = false;
    assert!(!issy! { term flag });
    assert!(!flag);
}

#[test]
fn eight_occurrences_preserve_branch_selection() {
    for bits in 0_u16..256 {
        let [a, b, c, d, e, f, g, h] = core::array::from_fn(|i| bits & (1 << i) != 0);
        let actual = issy! {
            term if a then b else if c then d else if e then f else if g then h else False
        };
        let expected = [(a, b), (c, d), (e, f), (g, h)]
            .into_iter()
            .find_map(|(condition, value)| condition.then_some(value))
            .unwrap_or(false);
        assert_eq!(actual, expected, "input {bits}");
    }
}

issy! {
    assert definition implication_reflexive (first :: bool) (second :: bool) where
        if first then if second then first else True else True
}
issy! { assert definition closed_truth where True }
issy! { assert definition r#const (r#type :: bool) where if r#type then r#type else True }
issy! { assert definition unicode (café :: bool) where if café then café else True }
issy! {
    assert definition excluded_middle (value :: bool) where
        if value then True else if value then False else True
}

#[test]
fn asserted_definitions_remain_callable_constant_functions() {
    const VALUE: bool = implication_reflexive(true, false);
    assert_eq!(implication_reflexive(false, true), VALUE);
    assert!(closed_truth());
    for value in [false, true] {
        assert!(r#const(value));
        assert!(unicode(value));
        assert!(excluded_middle(value));
    }
}

#[allow(clippy::too_many_arguments)]
mod maximum_arity {
    use super::*;

    issy! {
        assert definition eight (a :: bool) (b :: bool) (c :: bool) (d :: bool)
            (e :: bool) (f :: bool) (g :: bool) (h :: bool) where
            if a then a else if b then b else if c then c else if d then d else
            if e then e else if f then f else if g then g else if h then h else True
    }

    #[test]
    fn all_inputs_of_an_asserted_eight_parameter_definition() {
        for bits in 0_u16..256 {
            let [a, b, c, d, e, f, g, h] = core::array::from_fn(|i| bits & (1 << i) != 0);
            assert!(eight(a, b, c, d, e, f, g, h));
        }
    }
}

#[issy::post(|returned|
    returned == old(target) && target == if enabled { requested } else { old(target) }
)]
fn annotated_replace(enabled: bool, requested: bool, target: &mut bool) -> bool {
    let previous = *target;
    if enabled {
        *target = requested;
    }
    previous
}

#[test]
fn postcondition_preserves_native_execution_without_checks() {
    for enabled in [false, true] {
        for requested in [false, true] {
            for before in [false, true] {
                let mut target = before;
                assert_eq!(annotated_replace(enabled, requested, &mut target), before);
                assert_eq!(target, if enabled { requested } else { before });
            }
        }
    }
    // Declaring a false property does not make normal compilation a proof.
    #[issy::post(|returned| false)]
    fn unchecked(target: &mut bool) -> bool {
        *target = true;
        false
    }
    let mut target = false;
    assert!(!unchecked(&mut target));
    assert!(target);
}

#[issy::post(|outcome| match outcome {
    Ok(value) => value == old(cell) && !reject && cell == requested,
    Err(error) => error == old(cell) && reject && cell == requested,
})]
fn checked_update(reject: bool, requested: bool, cell: &mut bool) -> Result<bool, bool> {
    let before = *cell;
    *cell = requested;
    if reject { Err(before) } else { Ok(before) }
}

#[test]
fn post_retains_the_error_payload_and_mutated_state() {
    for reject in [false, true] {
        for requested in [false, true] {
            for previous in [false, true] {
                let mut cell = previous;
                assert_eq!(
                    checked_update(reject, requested, &mut cell),
                    if reject { Err(previous) } else { Ok(previous) }
                );
                assert_eq!(cell, requested);
            }
        }
    }
}

#[issy::post(
    r#"lemma replace: \<open>
returned = entry_cell \<and> final_cell = entry_requested
\<close>"#
)]
fn isar_replace(requested: bool, cell: &mut bool) -> bool {
    let before = *cell;
    *cell = requested;
    before
}

#[test]
fn isar_bool_post_preserves_native_execution_without_runtime_checks() {
    for requested in [false, true] {
        for before in [false, true] {
            let mut cell = before;
            assert_eq!(isar_replace(requested, &mut cell), before);
            assert_eq!(cell, requested);
        }
    }

    // A false Isar proposition is still only an annotation in native builds.
    #[issy::post(r#"lemma false_claim: "False""#)]
    fn unchecked(target: &mut bool) -> bool {
        *target = true;
        false
    }
    let mut target = false;
    assert!(!unchecked(&mut target));
    assert!(target);
}

#[issy::post(
    r#"theorem update: \<open>
returned = (if entry_reject then Inr entry_cell else Inl entry_cell)
\<and> final_cell = entry_requested
\<close>"#
)]
fn isar_update(reject: bool, requested: bool, cell: &mut bool) -> Result<bool, bool> {
    let before = *cell;
    *cell = requested;
    if reject { Err(before) } else { Ok(before) }
}

#[test]
fn isar_result_post_retains_payload_and_mutated_state() {
    for reject in [false, true] {
        for requested in [false, true] {
            for previous in [false, true] {
                let mut cell = previous;
                assert_eq!(
                    isar_update(reject, requested, &mut cell),
                    if reject { Err(previous) } else { Ok(previous) }
                );
                assert_eq!(cell, requested);
            }
        }
    }
}

#[issy::post(
    r#"lemma replace: "returned = entry_cell \<and> final_cell = entry_requested"
proof -
  from execution have previous: "returned = entry_cell" by auto
  from execution have changed: "final_cell = entry_requested" by auto
  from previous changed show ?thesis by simp
qed"#
)]
fn isar_proved_replace(cell: &mut bool, requested: bool) -> bool {
    let previous = *cell;
    *cell = requested;
    previous
}

#[test]
fn structured_isar_post_preserves_native_execution() {
    for previous in [false, true] {
        for requested in [false, true] {
            let mut cell = previous;
            assert_eq!(isar_proved_replace(&mut cell, requested), previous);
            assert_eq!(cell, requested);
        }
    }
}

#[path = "../../proofs/Issy/contract/try_replace.rs"]
mod symbolic_replacement;

#[path = "../../proofs/Issy/contract/try_replace_helper.rs"]
mod symbolic_helper_replacement;

#[path = "../../proofs/Issy/contract/try_replace_twice.rs"]
mod symbolic_two_replacements;

#[test]
fn second_refusal_retains_the_first_replacement() {
    for initial in [false, true] {
        for first in [false, true] {
            for second in [false, true] {
                for first_allowed in [false, true] {
                    for second_allowed in [false, true] {
                        let mut target = initial;
                        let returned = symbolic_two_replacements::replace_twice(
                            &mut target,
                            first,
                            second,
                            first_allowed,
                            second_allowed,
                        );
                        let expected = if first_allowed {
                            if second_allowed {
                                (Ok(first), second)
                            } else {
                                (Err(first), first)
                            }
                        } else {
                            (Err(initial), initial)
                        };
                        assert_eq!((returned, target), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn symbolic_replacement_annotation_preserves_native_behavior() {
    for previous in [false, true] {
        for requested in [false, true] {
            for allowed in [false, true] {
                let mut target = previous;
                assert_eq!(
                    symbolic_replacement::try_replace(&mut target, requested, allowed),
                    if allowed { Ok(previous) } else { Err(previous) }
                );
                assert_eq!(target, if allowed { requested } else { previous });
                let mut composed = previous;
                assert_eq!(
                    symbolic_helper_replacement::try_replace(&mut composed, requested, allowed),
                    if allowed { Ok(previous) } else { Err(previous) }
                );
                assert_eq!(composed, target);
            }
        }
    }
}

#[path = "../../proofs/Issy/contract/try_replace_twice_u32.rs"]
mod word_caller;
#[path = "../../proofs/Issy/contract/try_replace_u32.rs"]
mod word_replacement;

#[test]
fn word_replacement_and_refusal_preserve_native_behavior() {
    for initial in [0, 1, u32::MAX] {
        for first in [0, 17, u32::MAX] {
            for second in [0, 31, u32::MAX] {
                for first_allowed in [false, true] {
                    for second_allowed in [false, true] {
                        let mut cell = initial;
                        let result = word_caller::replace_twice(
                            &mut cell,
                            first,
                            second,
                            first_allowed,
                            second_allowed,
                        );
                        let expected = if first_allowed {
                            if second_allowed {
                                (Ok(first), second)
                            } else {
                                (Err(first), first)
                            }
                        } else {
                            (Err(initial), initial)
                        };
                        assert_eq!((result, cell), expected);
                        let mut cell = initial;
                        let result = word_replacement::try_replace(&mut cell, first, first_allowed);
                        assert_eq!(
                            (result, cell),
                            if first_allowed {
                                (Ok(initial), first)
                            } else {
                                (Err(initial), initial)
                            }
                        );
                    }
                }
            }
        }
    }
}

#[path = "../../proofs/Issy/contract/rollback_contracts.rs"]
mod rollback_contracts;

#[test]
fn annotated_rollback_helpers_preserve_native_behavior() {
    for initial in [0, 5, u32::MAX] {
        for candidate in [0, 7, u32::MAX] {
            for policy in 0..16u8 {
                let [authorized, maintenance, valid, cancelled] =
                    [0, 1, 2, 3].map(|bit| policy & (1 << bit) != 0);
                let mut target = initial;
                let returned = rollback_contracts::update(
                    &mut target,
                    candidate,
                    authorized,
                    maintenance,
                    valid,
                    cancelled,
                );
                let accepted = authorized && !maintenance && valid && !cancelled;
                let expected = if accepted {
                    (Ok(initial), candidate)
                } else {
                    (Err(initial), initial)
                };
                assert_eq!((returned, target), expected);
            }
        }
    }
}

mod lifecycle_outcome {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Slot {
        Free(u32),
        Active(u32),
        Retiring(u32),
        Exhausted,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Decision {
        Stale,
        NeedsOwner,
        Ready,
    }

    #[issy::post(r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active entry_notification then (if entry_owner = Some entry_notification then Decision.Ready else Decision.NeedsOwner) else Decision.Stale)""#)]
    pub fn dispatch(slot: Slot, notification: u32, owner: Option<u32>) -> Decision {
        match slot {
            Slot::Active(current) if current == notification => match owner {
                Some(present) if present == current => Decision::Ready,
                _ => Decision::NeedsOwner,
            },
            _ => Decision::Stale,
        }
    }
}

#[test]
fn outcome_annotation_preserves_native_dispatch() {
    use lifecycle_outcome::{Decision, Slot, dispatch};
    for incarnation in [0, 1, u32::MAX] {
        for slot in [
            Slot::Free(incarnation),
            Slot::Active(incarnation),
            Slot::Retiring(incarnation),
            Slot::Exhausted,
        ] {
            for notification in [0, 1, u32::MAX] {
                for owner in [None, Some(0), Some(1), Some(u32::MAX)] {
                    let expected = if slot == Slot::Active(notification) {
                        if owner == Some(notification) {
                            Decision::Ready
                        } else {
                            Decision::NeedsOwner
                        }
                    } else {
                        Decision::Stale
                    };
                    assert_eq!(dispatch(slot, notification, owner), expected);
                }
            }
        }
    }
}
