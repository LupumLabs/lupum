//! Finite category and generator laws, with admission refusals.

use affectus::{SimplexError, SimplexMap};

fn maps<const S: usize, const T: usize>() -> Vec<SimplexMap<S, T>> {
    (0..T.pow(S as u32))
        .filter_map(|mut code| {
            let images = core::array::from_fn(|_| {
                let image = code % T;
                code /= T;
                image
            });
            SimplexMap::new(images).ok()
        })
        .collect()
}

#[test]
fn admission_and_generators() {
    assert_eq!(SimplexMap::<0, 1>::new([]), Err(SimplexError::EmptyOrdinal));
    assert_eq!(
        SimplexMap::<1, 0>::new([0]),
        Err(SimplexError::EmptyOrdinal)
    );
    assert_eq!(
        SimplexMap::<0, 0>::identity(),
        Err(SimplexError::EmptyOrdinal)
    );
    assert_eq!(
        SimplexMap::<2, 2>::new([1, 0]),
        Err(SimplexError::NotMonotone)
    );
    assert_eq!(
        SimplexMap::<1, 2>::new([usize::MAX]),
        Err(SimplexError::OutOfBounds)
    );
    assert_eq!(SimplexMap::<2, 2>::coface(0), Err(SimplexError::WrongShape));
    assert_eq!(
        SimplexMap::<2, 2>::codegeneracy(0),
        Err(SimplexError::WrongShape)
    );
    assert_eq!(
        SimplexMap::<2, 3>::coface(3),
        Err(SimplexError::OutOfBounds)
    );
    assert_eq!(
        SimplexMap::<3, 2>::codegeneracy(2),
        Err(SimplexError::OutOfBounds)
    );
    assert_eq!(
        SimplexMap::<0, 1>::coface(0),
        Err(SimplexError::EmptyOrdinal)
    );
    assert_eq!(SimplexMap::<2, 3>::coface(0).unwrap().images(), &[1, 2]);
    assert_eq!(SimplexMap::<2, 3>::coface(2).unwrap().images(), &[0, 1]);
    assert_eq!(
        SimplexMap::<3, 2>::codegeneracy(0).unwrap().images(),
        &[0, 0, 1]
    );
    assert_eq!(
        SimplexMap::<3, 2>::codegeneracy(1).unwrap().images(),
        &[0, 1, 1]
    );
}

#[test]
fn admission_checks_all_bounds_before_order() {
    assert_eq!(
        SimplexMap::<3, 2>::new([1, 0, 2]),
        Err(SimplexError::OutOfBounds)
    );
    assert_eq!(
        SimplexMap::<3, 2>::new([1, 0, 1]),
        Err(SimplexError::NotMonotone)
    );
}

fn category_laws<const A: usize, const B: usize, const C: usize, const D: usize>() {
    for f in maps::<A, B>() {
        assert_eq!(SimplexMap::<A, A>::identity().unwrap().then(f), f);
        assert_eq!(f.then(SimplexMap::identity().unwrap()), f);
        for g in maps::<B, C>() {
            // Independent pointwise oracle, in addition to associativity.
            for index in 0..A {
                assert_eq!(f.then(g).images()[index], g.images()[f.images()[index]]);
            }
            for h in maps::<C, D>() {
                assert_eq!(f.then(g).then(h), f.then(g.then(h)));
            }
        }
    }
}

#[test]
fn exhaustive_small_category() {
    category_laws::<1, 2, 3, 4>();
    category_laws::<4, 3, 2, 1>();
    category_laws::<3, 3, 3, 3>();
}

#[test]
fn cosimplicial_identities() {
    for i in 0..3 {
        for j in i + 1..4 {
            assert_eq!(
                SimplexMap::<2, 3>::coface(i)
                    .unwrap()
                    .then(SimplexMap::<3, 4>::coface(j).unwrap()),
                SimplexMap::<2, 3>::coface(j - 1)
                    .unwrap()
                    .then(SimplexMap::<3, 4>::coface(i).unwrap()),
            );
        }
    }
    for i in 0..3 {
        for j in i..3 {
            assert_eq!(
                SimplexMap::<5, 4>::codegeneracy(i)
                    .unwrap()
                    .then(SimplexMap::<4, 3>::codegeneracy(j).unwrap()),
                SimplexMap::<5, 4>::codegeneracy(j + 1)
                    .unwrap()
                    .then(SimplexMap::<4, 3>::codegeneracy(i).unwrap()),
            );
        }
    }
    for i in 0..4 {
        for j in 0..3 {
            let left = SimplexMap::<3, 4>::coface(i)
                .unwrap()
                .then(SimplexMap::<4, 3>::codegeneracy(j).unwrap());
            let right = if i < j {
                SimplexMap::<3, 2>::codegeneracy(j - 1)
                    .unwrap()
                    .then(SimplexMap::<2, 3>::coface(i).unwrap())
            } else if i == j || i == j + 1 {
                SimplexMap::identity().unwrap()
            } else {
                SimplexMap::<3, 2>::codegeneracy(j)
                    .unwrap()
                    .then(SimplexMap::<2, 3>::coface(i - 1).unwrap())
            };
            assert_eq!(left, right);
        }
    }
}
