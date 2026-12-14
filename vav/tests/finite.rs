//! Public finite-code boundaries, ordinal orientation and representation changes.

use proptest::prelude::*;
use vav::finite::{Budget, Code, Error, Resource, Value};

fn fin(width: usize) -> Code {
    Code::fin(width, Budget::MAX).unwrap()
}

fn pair(first: usize, second: usize) -> Value {
    Value::Pair(
        Box::new(Value::Index(first)),
        Box::new(Value::Index(second)),
    )
}

fn zero_tree(leaves: usize) -> Code {
    if leaves == 1 {
        fin(0)
    } else {
        Code::sum(
            zero_tree(leaves / 2),
            zero_tree(leaves - leaves / 2),
            Budget::MAX,
        )
        .unwrap()
    }
}

fn chain(depth: usize) -> Code {
    let mut code = fin(0);
    for _ in 1..depth {
        code = Code::sum(code, fin(0), Budget::MAX).unwrap();
    }
    code
}

#[test]
fn budgets_admit_lower_caps_and_zero_deny_all() {
    assert_eq!(Budget::new(193, 32), Ok(Budget::MAX));
    assert_eq!(Budget::new(194, 32), Err(Error::Limit(Resource::Nodes)));
    assert_eq!(Budget::new(193, 33), Err(Error::Limit(Resource::Depth)));
    assert_eq!(Budget::new(194, 33), Err(Error::Limit(Resource::Nodes)));
    for width in [0, 1, usize::MAX] {
        assert!(matches!(
            Code::fin(width, Budget::new(0, 32).unwrap()),
            Err(Error::Limit(Resource::Nodes))
        ));
        assert!(matches!(
            Code::fin(width, Budget::new(193, 0).unwrap()),
            Err(Error::Limit(Resource::Depth))
        ));
        assert!(matches!(
            Code::fin(width, Budget::new(0, 0).unwrap()),
            Err(Error::Limit(Resource::Nodes))
        ));
    }
}

#[test]
fn constructor_budgets_are_not_stored_in_operands() {
    let leaf = Budget::new(1, 1).unwrap();
    let left = Code::fin(2, leaf).unwrap();
    let right = Code::fin(3, leaf).unwrap();
    let sum = Code::sum(left, right, Budget::new(3, 2).unwrap()).unwrap();
    assert_eq!((sum.width(), sum.nodes(), sum.depth()), (5, 3, 2));
    let joined = Code::product(sum, fin(2), Budget::MAX).unwrap();
    assert_eq!((joined.width(), joined.nodes(), joined.depth()), (10, 5, 3));
}

#[test]
fn empty_and_singleton_fibres_have_exact_index_boundaries() {
    let empty = fin(0);
    assert_eq!(empty.index(0), Err(Error::Index));
    assert_eq!(empty.normalize(&Value::Index(0)), Err(Error::Index));
    let one = fin(1);
    let zero = one.index(0).unwrap();
    let copied = zero;
    assert_eq!(zero, copied);
    assert_eq!((zero.width(), zero.rank()), (1, 0));
    assert_eq!(one.index(1), Err(Error::Index));
    assert_eq!(one.decode(&zero), Ok(Value::Index(0)));
    assert_eq!(empty.decode(&zero), Err(Error::WidthMismatch));
}

#[test]
fn sums_preserve_injection_order_and_zero_summands() {
    let sum = Code::sum(fin(2), fin(3), Budget::MAX).unwrap();
    for (value, rank) in [
        (Value::Left(Box::new(Value::Index(0))), 0),
        (Value::Left(Box::new(Value::Index(1))), 1),
        (Value::Right(Box::new(Value::Index(0))), 2),
        (Value::Right(Box::new(Value::Index(2))), 4),
    ] {
        assert_eq!(sum.normalize(&value).unwrap().rank(), rank);
        assert_eq!(sum.decode(&sum.index(rank).unwrap()), Ok(value));
    }
    let left_empty = Code::sum(fin(0), fin(3), Budget::MAX).unwrap();
    let right_empty = Code::sum(fin(3), fin(0), Budget::MAX).unwrap();
    assert_eq!(
        left_empty.decode(&left_empty.index(2).unwrap()),
        Ok(Value::Right(Box::new(Value::Index(2))))
    );
    assert_eq!(
        right_empty.decode(&right_empty.index(2).unwrap()),
        Ok(Value::Left(Box::new(Value::Index(2))))
    );
    assert_eq!(
        left_empty.normalize(&Value::Left(Box::new(Value::Index(0)))),
        Err(Error::Index)
    );
    assert_eq!(
        right_empty.normalize(&Value::Right(Box::new(Value::Index(0)))),
        Err(Error::Index)
    );
}

#[test]
fn product_rank_is_left_major_and_division_uses_right_width() {
    let product = Code::product(fin(2), fin(3), Budget::MAX).unwrap();
    for (first, second, rank) in [(0, 1, 1), (1, 0, 3), (1, 2, 5)] {
        let value = pair(first, second);
        assert_eq!(product.normalize(&value).unwrap().rank(), rank);
        assert_eq!(product.decode(&product.index(rank).unwrap()), Ok(value));
    }
}

#[test]
fn equal_widths_allow_representation_changes_and_other_widths_refuse() {
    let ordinal = fin(6);
    let product = Code::product(fin(2), fin(3), Budget::MAX).unwrap();
    let sum = Code::sum(fin(2), fin(4), Budget::MAX).unwrap();
    let normal = ordinal.index(5).unwrap();
    let tuple = product.decode(&normal).unwrap();
    assert_eq!(tuple, pair(1, 2));
    assert_eq!(product.normalize(&tuple), Ok(normal));
    assert_eq!(
        sum.decode(&normal),
        Ok(Value::Right(Box::new(Value::Index(3))))
    );
    assert_eq!(fin(5).decode(&normal), Err(Error::WidthMismatch));
    assert_eq!(fin(7).decode(&normal), Err(Error::WidthMismatch));
}

#[test]
fn shape_and_index_refusals_leave_borrowed_data_intact() {
    let value = Value::Left(Box::new(Value::Index(1)));
    assert_eq!(fin(2).normalize(&value), Err(Error::Shape));
    assert_eq!(value, Value::Left(Box::new(Value::Index(1))));
    let sum = Code::sum(fin(2), fin(3), Budget::MAX).unwrap();
    assert_eq!(sum.normalize(&Value::Index(0)), Err(Error::Shape));
    assert_eq!(sum.normalize(&pair(0, 0)), Err(Error::Shape));
    let product = Code::product(fin(2), fin(3), Budget::MAX).unwrap();
    assert_eq!(product.normalize(&value), Err(Error::Shape));
    assert_eq!(product.normalize(&pair(2, 0)), Err(Error::Index));
    assert_eq!(product.normalize(&pair(0, 3)), Err(Error::Index));
    assert_eq!(fin(2).normalize(&Value::Index(2)), Err(Error::Index));
}

#[test]
fn arithmetic_refusal_precedes_nodes_then_depth_and_recovers_extreme_operands() {
    for product in [false, true] {
        let left = fin(usize::MAX);
        let right = fin(if product { 2 } else { 1 });
        let budget = Budget::new(0, 0).unwrap();
        let refusal = if product {
            Code::product(left, right, budget)
        } else {
            Code::sum(left, right, budget)
        }
        .unwrap_err();
        assert_eq!(refusal.error(), Error::Overflow);
        let (error, left, right) = refusal.into_parts();
        assert_eq!(error, Error::Overflow);
        assert_eq!(
            (left.width(), left.nodes(), left.depth()),
            (usize::MAX, 1, 1)
        );
        assert_eq!(right.width(), if product { 2 } else { 1 });
    }
    let nodes = Code::sum(fin(1), fin(1), Budget::new(2, 1).unwrap()).unwrap_err();
    assert_eq!(nodes.error(), Error::Limit(Resource::Nodes));
    let depth = Code::sum(fin(1), fin(1), Budget::new(3, 1).unwrap()).unwrap_err();
    assert_eq!(depth.error(), Error::Limit(Resource::Depth));
}

#[test]
fn join_refusal_preserves_distinct_structured_operands() {
    let left = Code::sum(fin(2), fin(1), Budget::MAX).unwrap();
    let right = Code::product(fin(1), fin(2), Budget::MAX).unwrap();
    let refusal = Code::product(left, right, Budget::new(6, 2).unwrap()).unwrap_err();
    assert_eq!(refusal.error(), Error::Limit(Resource::Nodes));
    let (error, left, right) = refusal.into_parts();
    assert_eq!(error, Error::Limit(Resource::Nodes));
    assert_eq!((left.width(), left.nodes(), left.depth()), (3, 3, 2));
    assert_eq!((right.width(), right.nodes(), right.depth()), (2, 3, 2));
    assert_eq!(
        left.decode(&left.index(2).unwrap()),
        Ok(Value::Right(Box::new(Value::Index(0))))
    );
    assert_eq!(right.decode(&right.index(1).unwrap()), Ok(pair(0, 1)));
    assert_eq!(
        left.normalize(&Value::Left(Box::new(Value::Index(1))))
            .unwrap()
            .rank(),
        1
    );
}

#[test]
fn hard_node_cap_and_zero_products_count_both_complete_children() {
    let full = zero_tree(97);
    assert_eq!((full.width(), full.nodes(), full.depth()), (0, 193, 8));
    for zero_left in [false, true] {
        let (left, right) = if zero_left {
            (fin(0), zero_tree(97))
        } else {
            (zero_tree(97), fin(0))
        };
        let refusal = Code::product(left, right, Budget::MAX).unwrap_err();
        assert_eq!(refusal.error(), Error::Limit(Resource::Nodes));
        let (_, left, right) = refusal.into_parts();
        assert_eq!(
            (left.nodes(), right.nodes()),
            if zero_left { (1, 193) } else { (193, 1) }
        );
    }
    let admitted = Code::product(fin(0), zero_tree(96), Budget::MAX).unwrap();
    assert_eq!(
        (admitted.width(), admitted.nodes(), admitted.depth()),
        (0, 193, 9)
    );
    assert_eq!(admitted.index(0), Err(Error::Index));
    let refused = Code::sum(fin(0), zero_tree(2), Budget::new(3, 32).unwrap()).unwrap_err();
    assert_eq!(refused.error(), Error::Limit(Resource::Nodes));
}

#[test]
fn hard_depth_cap_is_root_inclusive_and_lower_budgets_apply_to_the_whole_result() {
    let full = chain(32);
    assert_eq!((full.nodes(), full.depth()), (63, 32));
    let refusal = Code::sum(full, fin(0), Budget::MAX).unwrap_err();
    assert_eq!(refusal.error(), Error::Limit(Resource::Depth));
    let (_, full, leaf) = refusal.into_parts();
    assert_eq!((full.depth(), leaf.depth()), (32, 1));
    let refusal = Code::product(chain(31), fin(0), Budget::new(193, 31).unwrap()).unwrap_err();
    assert_eq!(refusal.error(), Error::Limit(Resource::Depth));
}

#[test]
fn machine_extreme_widths_and_zero_products_do_not_wrap_or_invent_indices() {
    let ordinal = fin(usize::MAX);
    let normal = ordinal.index(usize::MAX - 1).unwrap();
    assert_eq!(ordinal.index(usize::MAX), Err(Error::Index));
    assert_eq!(ordinal.decode(&normal), Ok(Value::Index(usize::MAX - 1)));
    let left = Code::product(fin(usize::MAX), fin(1), Budget::MAX).unwrap();
    let right = Code::product(fin(1), fin(usize::MAX), Budget::MAX).unwrap();
    assert_eq!(left.decode(&normal), Ok(pair(usize::MAX - 1, 0)));
    assert_eq!(right.decode(&normal), Ok(pair(0, usize::MAX - 1)));
    for zero_left in [false, true] {
        let zero = if zero_left {
            Code::product(fin(0), fin(usize::MAX), Budget::MAX)
        } else {
            Code::product(fin(usize::MAX), fin(0), Budget::MAX)
        }
        .unwrap();
        assert_eq!((zero.width(), zero.nodes(), zero.depth()), (0, 3, 2));
        assert_eq!(zero.index(0), Err(Error::Index));
        assert_eq!(zero.normalize(&pair(0, 0)), Err(Error::Index));
    }
    let sum = Code::sum(fin(0), fin(usize::MAX), Budget::MAX).unwrap();
    assert_eq!(
        sum.decode(&normal),
        Ok(Value::Right(Box::new(Value::Index(usize::MAX - 1))))
    );
}

#[derive(Clone, Debug)]
enum Spec {
    Fin(usize),
    Sum(Box<Spec>, Box<Spec>),
    Product(Box<Spec>, Box<Spec>),
}

impl Spec {
    fn code(&self) -> Code {
        match self {
            Self::Fin(width) => fin(*width),
            Self::Sum(left, right) => Code::sum(left.code(), right.code(), Budget::MAX).unwrap(),
            Self::Product(left, right) => {
                Code::product(left.code(), right.code(), Budget::MAX).unwrap()
            }
        }
    }

    fn metrics(&self) -> (usize, usize, usize) {
        match self {
            Self::Fin(width) => (*width, 1, 1),
            Self::Sum(left, right) | Self::Product(left, right) => {
                let (left_width, left_nodes, left_depth) = left.metrics();
                let (right_width, right_nodes, right_depth) = right.metrics();
                let width = if matches!(self, Self::Sum(_, _)) {
                    left_width + right_width
                } else {
                    left_width * right_width
                };
                (
                    width,
                    1 + left_nodes + right_nodes,
                    1 + left_depth.max(right_depth),
                )
            }
        }
    }
}

fn specs() -> impl Strategy<Value = Spec> {
    (0usize..=3)
        .prop_map(Spec::Fin)
        .prop_recursive(4, 31, 2, |child| {
            prop_oneof![
                (child.clone(), child.clone())
                    .prop_map(|(a, b)| Spec::Sum(Box::new(a), Box::new(b))),
                (child.clone(), child).prop_map(|(a, b)| Spec::Product(Box::new(a), Box::new(b))),
            ]
        })
}

fn supplied_values() -> impl Strategy<Value = (Spec, Value)> {
    (1usize..=3, any::<usize>())
        .prop_map(|(width, seed)| (Spec::Fin(width), Value::Index(seed % width)))
        .prop_recursive(4, 31, 2, |child| {
            prop_oneof![
                (child.clone(), child.clone(), any::<bool>()).prop_map(|((a, x), (b, y), left)| (
                    Spec::Sum(Box::new(a), Box::new(b)),
                    if left {
                        Value::Left(Box::new(x))
                    } else {
                        Value::Right(Box::new(y))
                    }
                )),
                (child.clone(), child).prop_map(|((a, x), (b, y))| (
                    Spec::Product(Box::new(a), Box::new(b)),
                    Value::Pair(Box::new(x), Box::new(y))
                )),
            ]
        })
}

fn value_metrics(value: &Value) -> (usize, usize) {
    match value {
        Value::Index(_) => (1, 1),
        Value::Left(child) | Value::Right(child) => {
            let (nodes, depth) = value_metrics(child);
            (1 + nodes, 1 + depth)
        }
        Value::Pair(first, second) => {
            let (left_nodes, left_depth) = value_metrics(first);
            let (right_nodes, right_depth) = value_metrics(second);
            (
                1 + left_nodes + right_nodes,
                1 + left_depth.max(right_depth),
            )
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn generated_supplied_values_roundtrip_with_exact_code_metrics((spec, value) in supplied_values()) {
        let code = spec.code();
        prop_assert_eq!((code.width(), code.nodes(), code.depth()), spec.metrics());
        let normal = code.normalize(&value).unwrap();
        prop_assert!(normal.rank() < normal.width());
        let decoded = code.decode(&normal).unwrap();
        prop_assert_eq!(&decoded, &value);
        let (nodes, depth) = value_metrics(&decoded);
        prop_assert!(nodes <= code.nodes());
        prop_assert!(depth <= code.depth());
    }

    #[test]
    fn generated_ranks_roundtrip_and_empty_codes_refuse(spec in specs(), seed in any::<usize>()) {
        let code = spec.code();
        prop_assert_eq!((code.width(), code.nodes(), code.depth()), spec.metrics());
        if code.width() == 0 {
            prop_assert_eq!(code.index(0), Err(Error::Index));
        } else {
            let normal = code.index(seed % code.width()).unwrap();
            let value = code.decode(&normal).unwrap();
            prop_assert_eq!(code.normalize(&value), Ok(normal));
            let (nodes, depth) = value_metrics(&value);
            prop_assert!(nodes <= code.nodes());
            prop_assert!(depth <= code.depth());
        }
    }

    #[test]
    fn representation_changes_compose_and_preserve_the_original_supplied_value(
        (spec, value) in supplied_values(), seed in any::<usize>()
    ) {
        let source = spec.code();
        let normal = source.normalize(&value).unwrap();
        let middle = fin(source.width());
        let split = seed % (source.width() + 1);
        let target = Code::sum(fin(split), fin(source.width() - split), Budget::MAX).unwrap();
        let intermediate = middle.decode(&normal).unwrap();
        let successive = target.decode(&middle.normalize(&intermediate).unwrap()).unwrap();
        let direct = target.decode(&normal).unwrap();
        prop_assert_eq!(&successive, &direct);
        let restored = source.decode(&target.normalize(&successive).unwrap()).unwrap();
        prop_assert_eq!(&restored, &value);
    }
}
