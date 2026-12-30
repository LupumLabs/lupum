//! Registers, sets and maps that know of each other by frames alone.

use std::sync::Arc;

use proptest::prelude::*;
use rhapsode::collections::{
    CollectionLimits, Frame as _, FrameLimits, MapChange, MapClaim, MapEdit, MapSnapshot,
    RegisterChange, RegisterClaim, RegisterEdit, RegisterSnapshot, SetChange, SetClaim, SetEdit,
    SetSnapshot,
};
use rhapsode::domain::{Scope, Writer};
use rhapsode::{FrameError, MultiValueRegister, ObservedMap, ObservedSet};

const ID: Scope = Scope {
    object: 1,
    domain: 2,
    generation: 3,
};

type Bytes = Vec<u8>;

/// Commits the edits only once their frame is made.
macro_rules! publish {
    ($owner:expr, $edits:expr, $bounds:expr) => {{
        let edit = $owner.prepare($edits).unwrap();
        let frame = edit.change().to_bytes($bounds);
        if frame.is_ok() {
            edit.commit();
        }
        frame
    }};
}

// Nothing but a frame bounds an item, so only a host that encodes first can always send what it
// holds.
macro_rules! an_edit_whose_frame_is_refused_leaves_no_trace {
    ($name:ident, $view:ident, $change:ident, $put:expr, $end:expr) => {
        #[test]
        fn $name() {
            let [mut ada, mut bea] = [1, 2].map(|station| {
                $view::new(
                    ID,
                    Writer::assume_exclusive(station),
                    CollectionLimits::default(),
                )
            });
            let bounds = FrameLimits::default();
            let long = || vec![7; bounds.max_item_bytes + 1];
            let frame = publish!(ada, vec![$put(vec![1])], bounds).unwrap();
            bea.receive(&$change::from_bytes(&frame, bounds).unwrap())
                .unwrap();
            let before = bea.snapshot();
            // The first edit of the batch would remove, and the second is what does not fit.
            let edits = || vec![$end(vec![1]), $put(long())];
            assert_eq!(
                publish!(ada, edits(), bounds),
                Err(FrameError::InvalidFormat)
            );
            assert_eq!(ada.snapshot(), before);
            // Its dots are free, so nobody misses them.
            let frame = publish!(ada, vec![$put(vec![2])], bounds).unwrap();
            bea.receive(&$change::from_bytes(&frame, bounds).unwrap())
                .unwrap();
            assert_eq!(bea.snapshot(), ada.snapshot());
            assert_eq!(bea.claim().holdings().seen().run_count(), 1);
            // The replica itself has nothing against it, and then nothing that it says fits.
            ada.apply_batch(edits()).unwrap();
            let state = ada.snapshot().to_bytes(bounds);
            assert_eq!(state, Err(FrameError::InvalidFormat));
        }
    };
}

an_edit_whose_frame_is_refused_leaves_no_trace!(
    an_assignment_whose_frame_is_refused_leaves_no_trace,
    MultiValueRegister,
    RegisterChange,
    RegisterEdit::Assign,
    |_| RegisterEdit::Clear
);
an_edit_whose_frame_is_refused_leaves_no_trace!(
    an_insertion_whose_frame_is_refused_leaves_no_trace,
    ObservedSet,
    SetChange,
    SetEdit::Insert,
    SetEdit::Remove
);
an_edit_whose_frame_is_refused_leaves_no_trace!(
    a_put_whose_frame_is_refused_leaves_no_trace,
    ObservedMap,
    MapChange,
    |item: Vec<u8>| MapEdit::Put(item.clone(), item),
    MapEdit::Remove
);

#[test]
fn changes_of_shared_items_cross_threads() {
    fn check<T: Send + Sync + 'static>() {}
    check::<MapChange<Arc<[u8]>, Arc<[u8]>>>();
}

/// What one replica does: edit, and send the change to those of `reaches`, or claim from another.
#[derive(Clone, Debug)]
enum Step {
    Edit(Vec<(bool, u8, u8)>, [bool; 3]),
    Claim(usize),
    Restart,
}

fn script() -> impl Strategy<Value = Vec<(usize, Step)>> {
    let edits = prop::collection::vec((prop::bool::weighted(0.7), 0u8..4, 0u8..4), 1..4);
    let step = prop_oneof![
        4 => (edits, any::<[bool; 3]>()).prop_map(|(edits, reaches)| Step::Edit(edits, reaches)),
        2 => (0usize..3).prop_map(Step::Claim),
        1 => Just(Step::Restart),
    ];
    prop::collection::vec((0usize..3, step), 0..30)
}

/// Items of different lengths, the empty one among them.
fn item(name: u8) -> Bytes {
    vec![name; name.into()]
}

macro_rules! whatever_replicas_say_arrives {
    ($name:ident, $view:ty, $change:ty, $snapshot:ty, $claim:ty, $edit:expr) => {
        proptest! {
            #[test]
            fn $name(script in script()) {
                let bounds = FrameLimits::default();
                let hear = |change: &$change| {
                    let frame = change.to_bytes(bounds).unwrap();
                    let heard = <$change>::from_bytes(&frame, bounds).unwrap();
                    assert_eq!(&heard, change);
                    heard
                };
                let answer = |replicas: &mut [$view], asking: usize, asked: usize| {
                    let claim = replicas[asking].claim();
                    let heard = <$claim>::from_bytes(&claim.to_bytes(bounds).unwrap(), bounds).unwrap();
                    assert_eq!(heard, claim);
                    let change = replicas[asked].changes_since(&heard).unwrap();
                    replicas[asking].receive(&hear(&change)).unwrap();
                };
                let writer = |at: usize| Writer::assume_exclusive(at as u32 + 1);
                let mut replicas = [0, 1, 2].map(|at| <$view>::new(ID, writer(at), CollectionLimits::default()));
                for (at, step) in script {
                    match step {
                        Step::Edit(edits, reaches) => {
                            let edits = edits.into_iter().map($edit).collect();
                            let applied = replicas[at].apply_batch(edits).unwrap();
                            let change = hear(applied.change());
                            for (to, _) in reaches.iter().enumerate().filter(|&(_, &reached)| reached) {
                                replicas[to].receive(&change).unwrap();
                            }
                        }
                        Step::Claim(asked) => answer(&mut replicas, at, asked),
                        Step::Restart => {
                            let whole = replicas[at].snapshot();
                            let frame = whole.to_bytes(bounds).unwrap();
                            let kept = <$snapshot>::from_bytes(&frame, bounds).unwrap();
                            let heard = <$change>::from_bytes(&frame, bounds).unwrap();
                            assert_eq!((&kept, heard), (&whole, whole.clone().into()));
                            let told = <$change>::from_bytes(&frame, bounds).unwrap();
                            assert_eq!(told, whole.clone().into());
                            replicas[at] = <$view>::restore(kept, writer(at), CollectionLimits::default()).unwrap();
                            assert_eq!(replicas[at].snapshot(), whole);
                        }
                    }
                }
                // The first hears of everything, and then the others do from it.
                for (asking, asked) in [(0, 1), (0, 2), (1, 0), (2, 0)] {
                    answer(&mut replicas, asking, asked);
                }
                let [ada, bea, cyd] = replicas.map(|replica| replica.snapshot());
                assert_eq!((&bea, &cyd), (&ada, &ada));
            }
        }
    };
}

whatever_replicas_say_arrives!(
    whatever_registers_say_arrives,
    MultiValueRegister<Bytes>,
    RegisterChange<Bytes>,
    RegisterSnapshot<Bytes>,
    RegisterClaim,
    |(put, _, value)| match put {
        true => RegisterEdit::Assign(item(value)),
        false => RegisterEdit::Clear,
    }
);
whatever_replicas_say_arrives!(
    whatever_sets_say_arrives,
    ObservedSet<Bytes>,
    SetChange<Bytes>,
    SetSnapshot<Bytes>,
    SetClaim,
    |(put, key, _)| match put {
        true => SetEdit::Insert(item(key)),
        false => SetEdit::Remove(item(key)),
    }
);
whatever_replicas_say_arrives!(
    whatever_maps_say_arrives,
    ObservedMap<Bytes, Bytes>,
    MapChange<Bytes, Bytes>,
    MapSnapshot<Bytes, Bytes>,
    MapClaim,
    |(put, key, value)| match put {
        true => MapEdit::Put(item(key), item(value)),
        false => MapEdit::Remove(item(key)),
    }
);
