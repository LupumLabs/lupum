extern crate alloc;

use alloc::{boxed::Box, string::ToString};

use crate::kairos::{
    Clock, ClockConfig, ClockError, DynClock, DynLocalClock, InvalidStationId, LocalClock,
    LockableClock, TickCounter, TimeSource,
};

#[test]
fn test_invalid_station_id() {
    let clock = Clock::new(TickCounter::new(), 1 << 31, ClockConfig::default());
    assert!(clock.is_ok());

    let result = Clock::new(TickCounter::new(), 0, ClockConfig::default());
    assert!(matches!(
        result,
        Err(ClockError::InvalidStationId(InvalidStationId))
    ));
    let result = Clock::with_default_config(TickCounter::new(), 0);
    assert!(matches!(
        result,
        Err(ClockError::InvalidStationId(InvalidStationId))
    ));
    assert_eq!(
        InvalidStationId.to_string(),
        "invalid station_id: station_id must be non-zero"
    );
}

#[test]
fn test_construction_preserves_or_erases_the_source_by_type() {
    let concrete = Clock::with_default_config(TickCounter::new(), 1).unwrap();
    let _: &Clock<TickCounter> = &concrete;

    let source: Box<dyn TimeSource> = Box::new(TickCounter::new());
    let erased: DynClock = Clock::with_default_config(source, 2).unwrap();
    assert_eq!(erased.now(0u16).station_id(), 2);

    let source: Box<dyn TimeSource> = Box::new(TickCounter::new());
    let local: DynLocalClock = LocalClock::new(source, 3).unwrap();
    assert_eq!(local.now(0u16).station_id(), 3);
}

#[test]
fn test_clock_construction_matches_atomic_capability() {
    let invalid = Clock::with_default_config(TickCounter::new(), 0);
    assert!(matches!(
        invalid,
        Err(ClockError::InvalidStationId(InvalidStationId))
    ));

    let result = Clock::with_default_config(TickCounter::new(), 7);
    if Clock::<TickCounter>::is_supported() {
        let clock = result.expect("reported lock-free capability must construct");
        assert_eq!(clock.station_id(), 7);
        let lockable = LockableClock::with_default_config(TickCounter::new(), 7).unwrap();
        assert_eq!(lockable.station_id(), 7);
        assert!(lockable.try_into_clock().is_ok());
    } else {
        assert!(matches!(result, Err(ClockError::LockingFallback)));
        let lockable = LockableClock::with_default_config(TickCounter::new(), 7)
            .expect("portable construction must not require lock-free atomics");
        assert!(lockable.try_into_clock().is_err());
    }
}
