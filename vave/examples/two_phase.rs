//! Pause two independently written phases at their boundary and resume them.

use vav::surface::{Phase, Sequence};
use vave::{
    continuation::{sequence, two_phase},
    desc::{
        self,
        prepared::{Limits, PrepareError},
    },
};

const FIRST: &str = "
fn prepare(input: ::vav::owned::Owner, seed: ::core::primitive::bool, flip: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let x = input.append(seed);
    let y = x.append(x.cursor_is_odd() && flip);
    y
}";

const SECOND: &str = "
fn finish(input: ::vav::owned::Owner, seed: ::core::primitive::bool, flip: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let x = input.append(flip);
    let y = x.refuse_after_append(x.cursor_is_odd() && !seed);
    y
}";

const WHOLE: &str = "
fn whole(input: ::vav::owned::Owner, seed: ::core::primitive::bool, flip: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let first = input.append(seed);
    let second = first.append(first.cursor_is_odd() && flip);
    let third = second.append(flip);
    let last = third.refuse_after_append(third.cursor_is_odd() && !seed);
    last
}";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let first = Sequence::parse(FIRST.parse()?)?.admit_named(2)?;
    let second = Sequence::parse(SECOND.parse()?)?.admit_named(2)?;
    let plan = two_phase::Prepared::new(first.then(second, 4)?.capture(vec![false, true])?)?;
    let room = Limits {
        prefix: 4,
        trace: 8,
    };

    let mut store = desc::Store::new()?;
    let owner = store.allocate(4);
    let cut = Limits {
        prefix: plan.names().join(),
        ..room
    };
    let two_phase::Progress::Paused {
        error: PrepareError::PrefixLimit,
        residual,
    } = plan
        .start(&mut store, owner, cut)
        .map_err(|error| error.into_parts().0)?
    else {
        panic!("expected prefix limit at the phase boundary");
    };
    let pending = residual.stage();
    assert_eq!(pending.phase(), Phase::Second);
    assert_eq!(residual.sequence().receipt_count(), 2);
    println!(
        "Paused at {}::{}",
        pending.function().as_str(),
        pending.owner().as_str()
    );

    let two_phase::Progress::Stopped(execution) = residual.resume(&mut store, room) else {
        panic!("the remaining operations fit within the new limits");
    };
    let stage = execution.stage();
    let actual = execution.sequence();
    assert_eq!(actual.stop(), sequence::Stop::Refused);
    assert_eq!(actual.receipt_count(), 4);
    let state = store.view(actual.owner().unwrap())?;
    println!(
        "{}::{} refused after writing {:?}",
        stage.function().as_str(),
        stage.owner().as_str(),
        state.prefix
    );

    let whole = Sequence::parse(WHOLE.parse()?)?.admit(4)?;
    let whole = sequence::Prepared::new(whole.capture(vec![false, true])?)?;
    let mut baseline = desc::Store::new()?;
    let owner = baseline.allocate(4);
    let sequence::Progress::Stopped(expected) = whole
        .start(&mut baseline, owner, room)
        .map_err(|error| error.into_parts().0)?
    else {
        panic!("the whole sequence fits within the limits");
    };
    assert_eq!(actual.stop(), expected.stop());
    assert_eq!(actual.receipt_count(), expected.receipt_count());
    for index in 0..expected.receipt_count() {
        assert_eq!(
            actual.receipt(index).unwrap().outcome(),
            expected.receipt(index).unwrap().outcome()
        );
    }
    assert_eq!(store.trace(), baseline.trace());
    assert_eq!(state, baseline.view(expected.owner().unwrap())?);
    Ok(())
}
