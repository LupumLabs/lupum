//! Resource capacity and branch isolation.

use lupum::{EnvResource, EnvWorld, Forkable, WorldError};
use proptest::prelude::*;

struct Samples(Vec<u8>);
struct Scale(u32);
struct Denied;

impl EnvResource for Samples {}
impl EnvResource for Scale {}
impl EnvResource for Denied {}

impl Forkable for Samples {
    type Error = core::convert::Infallible;

    fn try_fork(&self) -> Result<Self, Self::Error> {
        Ok(Self(self.0.clone()))
    }
}

impl Forkable for Denied {
    type Error = ();

    fn try_fork(&self) -> Result<Self, Self::Error> {
        Err(())
    }
}

#[test]
fn a_non_branching_resource_is_refused_before_any_fallible_copy() {
    let mut world = EnvWorld::new(2);
    world.insert_forkable(Denied).unwrap();
    assert!(matches!(world.try_fork(), Err(WorldError::Fork(0))));
    world.insert_resource(Scale(7)).unwrap();
    assert!(matches!(world.try_fork(), Err(WorldError::Unforkable(1))));
    assert_eq!(world.get_resource::<Scale>().unwrap().0, 7);
    assert!(world.get_resource::<Denied>().is_some());
}

#[test]
fn branch_mutation_preserves_the_base_and_grandchild_capacity() {
    let mut base = EnvWorld::new(1);
    base.insert_forkable(Samples(vec![1, 2])).unwrap();
    let mut branch = base.try_fork().unwrap();
    branch.get_resource_mut::<Samples>().unwrap().0[0] = 4;
    let mut child = branch.try_fork().unwrap();
    assert_eq!(child.insert_resource(Scale(1)), Err(WorldError::Full));
    assert_eq!(child.get_resource::<Samples>().unwrap().0, [4, 2]);
    assert_eq!(base.get_resource::<Samples>().unwrap().0, [1, 2]);
}

proptest! {
    #[test]
    fn insertion_never_replaces_an_existing_resource(capacity in 0u16..4, edits in prop::collection::vec((any::<bool>(),any::<u8>()), 1..48)) {
        let mut world = EnvWorld::new(capacity);
        let mut expected = [None; 2];
        for (sample, value) in edits {
            let index = usize::from(sample);
            let want = if expected[index].is_some() {
                Err(WorldError::Duplicate)
            } else if expected.iter().flatten().count() == usize::from(capacity) {
                Err(WorldError::Full)
            } else {
                expected[index] = Some(value);
                Ok(())
            };
            let got = if sample {
                world.insert_resource(Samples(vec![value]))
            } else {
                world.insert_resource(Scale(u32::from(value)))
            };
            prop_assert_eq!(got,want);
            prop_assert_eq!(world.get_resource::<Scale>().map(|s|s.0),expected[0].map(u32::from));
            prop_assert_eq!(world.get_resource::<Samples>().map(|s|s.0[0]),expected[1]);
        }
    }
}
