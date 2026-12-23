use minerva::metis::{Composer, Dot, DotSet, DotStore, Dotted};

use crate::{ElementId, Error, Identity, Limits, Resource, SyncLimits, SyncMode, Writer};

#[derive(Debug)]
pub(crate) struct Owner<S> {
    pub(crate) identity: Identity,
    pub(crate) limits: Limits,
    pub(crate) composer: Composer<S>,
}

pub(crate) fn ensure_count(resource: Resource, required: u128, limit: usize) -> Result<(), Error> {
    if required > limit as u128 {
        Err(Error::LimitExceeded {
            resource,
            limit,
            required,
        })
    } else {
        Ok(())
    }
}

pub(crate) fn context_len(context: &DotSet) -> u128 {
    context
        .stations()
        .map(|station| u128::from(station.floor()))
        .sum::<u128>()
        + context.exceptions_len() as u128
}

pub(crate) fn check_context(context: &DotSet, limits: Limits) -> Result<(), Error> {
    ensure_count(
        Resource::ContextStations,
        context.station_count() as u128,
        limits.context_stations,
    )?;
    ensure_count(
        Resource::ContextExceptions,
        context.exceptions_len() as u128,
        limits.context_exceptions,
    )
}

pub(crate) fn check_state<S>(state: &Dotted<S>, live: u128, limits: Limits) -> Result<(), Error> {
    check_context(state.context(), limits)?;
    ensure_count(Resource::LiveBindings, live, limits.live_bindings)
}

// Direct preflight body shared with its owned extraction contact.
fn preflight_context(
    context: &DotSet,
    limits: Limits,
    dot: Dot,
    live_after: u128,
) -> Result<(), Error> {
    let mut projected_context = context.clone();
    let _ = projected_context.insert(dot);
    check_context(&projected_context, limits)?;
    ensure_count(Resource::LiveBindings, live_after, limits.live_bindings)
}

// Local candidates extend the current high water. Preserve the arbitrary-dot
// projection above for nonfresh callers, including gap closure and saturation.
fn preflight_local_context(
    context: &DotSet,
    limits: Limits,
    dot: Dot,
    live_after: u128,
) -> Result<(), Error> {
    let station = dot.station();
    let high_water = context.high_water_of(station);
    if high_water == u64::MAX || dot.counter() != high_water.saturating_add(1) {
        return preflight_context(context, limits, dot, live_after);
    }
    let (new_station, sparse) = match context.station(station) {
        None => (true, false),
        Some(row) => (false, row.high_water() > row.floor()),
    };
    // Widen before adding: station counts are exact lengths, not saturating
    // observations. Only the aggregate exception count saturates.
    let stations_after = context.station_count() as u128 + if new_station { 1 } else { 0 };
    ensure_count(
        Resource::ContextStations,
        stations_after,
        limits.context_stations,
    )?;
    let exceptions_after = context
        .exceptions_len()
        .saturating_add(if sparse { 1 } else { 0 });
    ensure_count(
        Resource::ContextExceptions,
        exceptions_after as u128,
        limits.context_exceptions,
    )?;
    ensure_count(Resource::LiveBindings, live_after, limits.live_bindings)
}

pub(crate) fn check_identity(expected: Identity, received: Identity) -> Result<(), Error> {
    if expected == received {
        Ok(())
    } else {
        Err(Error::IdentityMismatch { expected, received })
    }
}

impl<S: DotStore + Clone> Owner<S> {
    pub(crate) fn new(identity: Identity, writer: Writer, limits: Limits) -> Self {
        Self {
            identity,
            limits,
            composer: Composer::new(writer.station()),
        }
    }

    pub(crate) fn adopt(
        identity: Identity,
        writer: Writer,
        limits: Limits,
        state: Dotted<S>,
    ) -> Self {
        Self {
            identity,
            limits,
            composer: Composer::adopt(writer.station(), state),
        }
    }

    pub(crate) fn next(composer: &Composer<S>) -> Result<(), Error> {
        let station = composer.station();
        if composer.state().context().high_water_of(station) == u64::MAX {
            Err(Error::CounterExhausted { station })
        } else {
            Ok(())
        }
    }

    /// Checks a direct edit before publication against its fresh candidate dot.
    ///
    /// The caller computes the exact post-edit live count after `next_local_dot`
    /// has preserved counter-error precedence. This method then checks the
    /// canonical projected context before live bindings, matching `check_state`.
    pub(crate) fn preflight_local_event(&self, dot: Dot, live_after: u128) -> Result<(), Error> {
        preflight_local_context(
            self.composer.state().context(),
            self.limits,
            dot,
            live_after,
        )
    }

    /// Reads the exact next event dot only after refusing a saturated counter.
    pub(crate) fn next_local_dot(&self) -> Result<Dot, Error> {
        Self::next(&self.composer)?;
        Ok(self.composer.state().next_dot(self.composer.station()))
    }

    pub(crate) fn receive_frontier(&self, context: &DotSet) -> Result<(), Error> {
        let station = self.composer.station();
        let held = self.composer.state().context().high_water_of(station);
        let incoming = context.high_water_of(station);
        if incoming > held {
            Err(Error::WriterAhead {
                station,
                held,
                incoming,
            })
        } else {
            Ok(())
        }
    }

    pub(crate) fn element(&self, dot: Dot) -> ElementId {
        ElementId::new(self.identity, dot)
    }

    pub(crate) fn sync(
        &self,
        identity: Identity,
        context: &DotSet,
        live: usize,
        limits: SyncLimits,
    ) -> Result<(Dotted<S>, SyncMode), Error> {
        check_identity(self.identity, identity)?;
        check_context(context, self.limits)?;
        // novel_to visits support, support() visits it again, and frame_delta
        // visits logical context plus selected support. A conservative bound
        // avoids traversing a prefix merely to discover that it is too large.
        let state = self.composer.state();
        let visits = context_len(state.context()) + 3 * live as u128;
        if visits <= limits.delta_dot_visits as u128 {
            let delta = state.delta_for(context);
            // A delta leaves out the prefixes that the peer holds, so each dot past
            // one can cost it an exception that the full state does not need.
            if check_context(delta.context(), limits.output).is_ok() {
                // The family's caller checks surviving bindings, which the full
                // state holds as well.
                return Ok((delta, SyncMode::Delta));
            }
        }
        check_state(state, live as u128, limits.output)?;
        Ok((state.clone(), SyncMode::FullState))
    }
}

// Owned admission contacts preserve the original input on every ordinary result.
#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
fn preflight_context_extraction_root(
    context: DotSet,
    limits: Limits,
    dot: Dot,
    live_after: u128,
) -> (DotSet, Result<(), Error>) {
    let result = preflight_context(&context, limits, dot, live_after);
    (context, result)
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
fn preflight_local_context_extraction_root(
    context: DotSet,
    limits: Limits,
    dot: Dot,
    live_after: u128,
) -> (DotSet, Result<(), Error>) {
    let result = preflight_local_context(&context, limits, dot, live_after);
    (context, result)
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
fn check_context_extraction_root(context: DotSet, limits: Limits) -> (DotSet, Result<(), Error>) {
    let result = check_context(&context, limits);
    (context, result)
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
fn check_state_extraction_root(
    state: Dotted<minerva::metis::DotFun<u8>>,
    live: u128,
    limits: Limits,
) -> (Dotted<minerva::metis::DotFun<u8>>, Result<(), Error>) {
    let result = check_state(&state, live, limits);
    (state, result)
}

#[cfg(test)]
mod structural_admission_controls {
    use super::*;
    use alloc::vec::Vec;
    use core::num::NonZeroU64;
    use minerva::metis::DotFun;
    use proptest::prelude::*;

    fn dot(station: u32, counter: u64) -> Dot {
        Dot::new(station, NonZeroU64::new(counter).unwrap())
    }

    #[test]
    fn structural_admission_ensure_count_exact_boundaries() {
        for limit in [0, 1, usize::MAX] {
            assert_eq!(
                ensure_count(Resource::LiveBindings, limit as u128, limit),
                Ok(())
            );
            let required = limit as u128 + 1;
            assert_eq!(
                ensure_count(Resource::LiveBindings, required, limit),
                Err(Error::LimitExceeded {
                    resource: Resource::LiveBindings,
                    limit,
                    required
                })
            );
        }
    }

    #[test]
    fn structural_admission_context_and_state_refusal_precedence() {
        let mut context = DotSet::new();
        for (station, counter) in [(7, 3), (7, 5), (9, 2)] {
            let _ = context.insert(dot(station, counter));
        }
        let state = Dotted::try_new(DotFun::<u8>::new(), context.clone()).unwrap();
        let before = state.clone();
        for (limits, expected) in [
            (
                Limits::new(0, 0, 0),
                Error::LimitExceeded {
                    resource: Resource::ContextStations,
                    limit: 0,
                    required: 2,
                },
            ),
            (
                Limits::new(0, 2, 0),
                Error::LimitExceeded {
                    resource: Resource::ContextExceptions,
                    limit: 0,
                    required: 3,
                },
            ),
            (
                Limits::new(0, 2, 3),
                Error::LimitExceeded {
                    resource: Resource::LiveBindings,
                    limit: 0,
                    required: 1,
                },
            ),
        ] {
            assert_eq!(check_state(&state, 1, limits), Err(expected));
            assert_eq!(state, before);
        }
        assert_eq!(check_context(&DotSet::new(), Limits::new(0, 0, 0)), Ok(()));
        assert_eq!(check_state(&state, 1, Limits::new(1, 2, 3)), Ok(()));
        assert_eq!(
            check_state(
                &state,
                u128::MAX,
                Limits::new(usize::MAX, usize::MAX, usize::MAX)
            ),
            Err(Error::LimitExceeded {
                resource: Resource::LiveBindings,
                limit: usize::MAX,
                required: u128::MAX
            })
        );
    }

    #[test]
    fn structural_admission_preflight_preserves_original_on_every_result() {
        let mut context = DotSet::new();
        let _ = context.insert(dot(7, 1));
        let before = context.clone();
        for (limits, expected) in [
            (
                Limits::new(0, 1, 0),
                Err(Error::LimitExceeded {
                    resource: Resource::ContextStations,
                    limit: 1,
                    required: 2,
                }),
            ),
            (
                Limits::new(0, 2, 0),
                Err(Error::LimitExceeded {
                    resource: Resource::ContextExceptions,
                    limit: 0,
                    required: 1,
                }),
            ),
            (
                Limits::new(0, 2, 1),
                Err(Error::LimitExceeded {
                    resource: Resource::LiveBindings,
                    limit: 0,
                    required: 1,
                }),
            ),
            (Limits::new(1, 2, 1), Ok(())),
        ] {
            assert_eq!(preflight_context(&context, limits, dot(9, 3), 1), expected);
            assert_eq!(context, before);
        }
        assert_eq!(
            preflight_context(&DotSet::new(), Limits::new(0, 0, 0), dot(7, 1), 0),
            Err(Error::LimitExceeded {
                resource: Resource::ContextStations,
                limit: 0,
                required: 1
            })
        );
    }

    fn dense_prefix(station: u32, floor: u64) -> DotSet {
        let mut bytes = Vec::from([1]);
        bytes.extend_from_slice(&1u32.to_be_bytes());
        bytes.extend_from_slice(&station.to_be_bytes());
        bytes.extend_from_slice(&floor.to_be_bytes());
        bytes.extend_from_slice(&0u32.to_be_bytes());
        DotSet::from_bytes(&bytes).unwrap()
    }

    #[test]
    fn allocation_free_preflight_boundaries_and_fallback() {
        let mut sparse = dense_prefix(7, 2);
        for event in [dot(7, 4), dot(7, 5), dot(9, 8)] {
            let _ = sparse.insert(event);
        }
        let contexts = [
            DotSet::new(),
            dense_prefix(7, 9),
            sparse,
            dense_prefix(7, u64::MAX - 1),
            dense_prefix(7, u64::MAX),
        ];
        for context in contexts {
            let before = context.clone();
            for station in [7, 9, 11] {
                let next = context.next_dot(station);
                for event in [
                    next,
                    dot(station, 1),
                    dot(station, 3),
                    dot(station, u64::MAX),
                ] {
                    for limits in [
                        Limits::new(0, 0, 0),
                        Limits::new(0, 1, 0),
                        Limits::new(1, 2, 3),
                        Limits::new(usize::MAX, usize::MAX, usize::MAX),
                    ] {
                        for live in [0, 1, u128::MAX] {
                            assert_eq!(
                                preflight_local_context(&context, limits, event, live),
                                preflight_context(&context, limits, event, live),
                            );
                            assert_eq!(context, before);
                        }
                    }
                }
            }
        }
        // A nonfresh gap closure removes old exceptions. The real fallback
        // must handle it rather than applying the fresh sparse increment.
        let mut gap = dense_prefix(7, 2);
        let _ = gap.insert(dot(7, 4));
        let _ = gap.insert(dot(7, 5));
        let before = gap.clone();
        assert_eq!(gap.exceptions_len(), 2);
        assert_eq!(
            preflight_local_context(&gap, Limits::new(0, 1, 0), dot(7, 3), 0),
            Ok(()),
        );
        assert_eq!(gap, before);
    }

    proptest! {
        #[test]
        fn allocation_free_preflight_matches_actual_projection(
            events in prop::collection::vec((0u32..8, 1u64..128), 0..64),
            station in 0u32..10,
            arbitrary_counter in 1u64..160,
            station_limit in 0usize..12,
            exception_limit in 0usize..70,
            live_limit in 0usize..70,
            live in prop_oneof![0u128..80, Just(u128::MAX)],
        ) {
            let mut context = DotSet::new();
            for (writer, counter) in events {
                let _ = context.insert(dot(writer, counter));
            }
            let before = context.clone();
            let next = context.next_dot(station);
            let summary = context.station(station);
            let new_station = usize::from(summary.is_none());
            let sparse = usize::from(summary.is_some_and(|row| row.high_water() > row.floor()));
            let mut projected = context.clone();
            prop_assert!(projected.insert(next));
            prop_assert_eq!(projected.station_count(), context.station_count() + new_station);
            prop_assert_eq!(projected.exceptions_len(), context.exceptions_len().saturating_add(sparse));
            let limits = Limits::new(live_limit, station_limit, exception_limit);
            for event in [next, dot(station, arbitrary_counter)] {
                prop_assert_eq!(
                    preflight_local_context(&context, limits, event, live),
                    preflight_context(&context, limits, event, live),
                );
                prop_assert_eq!(&context, &before);
            }
        }
    }
}
