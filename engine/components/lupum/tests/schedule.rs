//! A conservation check and a lazy display share one atomic solver.
use core::sync::atomic::{AtomicUsize, Ordering};
use lupum::prelude::*;
#[cfg(feature = "viewport")]
use lupum::{Presentation, viewport::*};

const RUN: CancelSignal<'static> = CancelSignal::NEVER;
struct Tank;

impl Environment for Tank {
    type State = u32;
    type Scratch = u32;
    type Action = u32;
    type Delta = u32;
    type Observation = u32;
    type Certificate = ();
    type Refusal = ();
    type Error = &'static str;

    fn step(
        state: &u32,
        amount: &u32,
        scratch: &mut u32,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        ctx.work().charge(3).map_err(|_| "work")?;
        *scratch = state.checked_add(*amount).ok_or("overflow")?;
        if *amount == 0 {
            return Ok(Proposal::Refused {
                reason: (),
                observation: *state,
            });
        }
        Ok(Proposal::accept(*amount, *scratch, ()))
    }

    fn commit(state: &mut u32, _: &mut u32, amount: u32) {
        *state += amount;
    }
}

fn app(capacity: u16) -> EnvAppBuilder<Tank> {
    EnvAppBuilder::new(0, 0, Limits::new(10, 100, 100).unwrap(), capacity)
}

struct Conservation;

impl EnvPlugin<Tank> for Conservation {
    fn build(&self, app: &mut EnvAppBuilder<Tank>) {
        let _ = app.on_observe(|_, ctx| {
            assert_eq!(ctx.spent_work(), 10);
            ctx.work().charge(1).map_err(|_| "work")
        });
        let _ = app.on_verify(|candidate, ctx| {
            assert_eq!(ctx.spent_work(), 6);
            let prepared = *candidate.scratch().ok_or("no update")?;
            assert_eq!(*candidate.current + *candidate.action, prepared);
            ctx.work().charge(4).map_err(|_| "work")?;
            if prepared > 5 {
                return Err("capacity");
            }
            Ok(VerifyAction::Accept)
        });
        let _ = app.on_admit(|_, _, ctx| {
            assert_eq!(ctx.spent_work(), 0);
            ctx.work().charge(1).map_err(|_| "work")
        });
        let _ = app.on_admit(|_, _, ctx| {
            assert_eq!(ctx.spent_work(), 1);
            ctx.work().charge(2).map_err(|_| "work")
        });
    }
}

#[test]
fn stages_preserve_insertion_order_and_short_circuit_before_publication() {
    let mut app = app(5);
    app.add_plugin(Conservation).unwrap();
    let mut app = app.build().unwrap();
    assert_eq!(app.step(&4, RUN).unwrap().spent_work(), 11);
    assert_eq!(app.step(&2, RUN), Err(StepError::Environment("capacity")));
    assert_eq!(*app.state(), 4);
    assert_eq!((app.steps_left(), app.work_left()), (8, 77));
    app.step(&1, RUN).unwrap();
    assert_eq!(*app.state(), 5);
}

#[test]
fn partial_plugin_never_runs_even_if_registration_errors_are_ignored() {
    for cap in 0..4 {
        let mut app = app(cap);
        assert_eq!(
            app.add_plugin(Conservation).err(),
            Some(ScheduleError::Full)
        );
        assert_eq!(app.build().err(), Some(ScheduleError::Full));
    }
}

#[test]
fn a_caught_child_panic_cannot_enable_a_partial_plugin() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    struct Parent;
    struct Child;
    impl EnvPlugin<Tank> for Parent {
        fn build(&self, app: &mut EnvAppBuilder<Tank>) {
            assert!(catch_unwind(AssertUnwindSafe(|| app.add_plugin(Child).map(|_| ()))).is_err());
        }
    }
    impl EnvPlugin<Tank> for Child {
        fn build(&self, app: &mut EnvAppBuilder<Tank>) {
            app.on_admit(|_, _, _| unreachable!()).unwrap();
            panic!("unavailable");
        }
    }
    let mut app = app(1);
    assert_eq!(app.add_plugin(Parent).err(), Some(ScheduleError::Building));
    assert_eq!(app.build().err(), Some(ScheduleError::Building));
}

#[test]
fn downstream_matches_work_with_or_without_viewport() {
    fn classify(error: StepError<&str>) -> &'static str {
        match error {
            StepError::Terminal => "terminal",
            StepError::Cancelled => "stop",
            StepError::Budget => "budget",
            StepError::Environment(_) => "failure",
            _ => "extension",
        }
    }
    assert_eq!(classify(StepError::Budget), "budget");
    #[cfg(feature = "viewport")]
    assert_eq!(classify(StepError::NoFrame), "extension");
}

#[test]
fn verification_can_refuse_but_never_reinstate_a_delta() {
    let mut app = app(3);
    app.on_verify(|candidate, _| {
        Ok(VerifyAction::Refuse {
            reason: (),
            observation: *candidate.current + 1,
        })
    })
    .unwrap();
    app.on_verify(|candidate, _| {
        assert!(candidate.scratch().is_none());
        Ok(VerifyAction::Accept)
    })
    .unwrap();
    app.on_observe(|candidate, _| {
        assert!(candidate.scratch().is_none());
        Ok(())
    })
    .unwrap();
    let mut app = app.build().unwrap();
    for (amount, expected) in [(4, 1), (0, 0)] {
        assert_eq!(
            app.step(&amount, RUN),
            Ok(StepOutcome::Refused {
                reason: (),
                observation: expected,
                spent_work: 3,
            })
        );
        assert_eq!(*app.state(), 0);
    }
}

#[test]
fn refused_attempts_never_expose_scratch_to_observers() {
    let mut app = app(1);
    app.on_observe(|candidate, ctx| {
        assert!(candidate.scratch().is_none());
        ctx.work().charge(1).map_err(|_| "observer")
    })
    .unwrap();
    let mut app = app.build().unwrap();
    assert!(matches!(
        app.step(&0, RUN),
        Ok(StepOutcome::Refused { spent_work: 4, .. })
    ));
}

#[test]
fn cancellation_between_stages_blocks_observation_and_commit() {
    let mut app = app(2);
    app.on_verify(|_, ctx| {
        ctx.work().charge(2).map_err(|_| "work")?;
        Ok(VerifyAction::Keep)
    })
    .unwrap();
    app.on_observe(|_, _| panic!("cancelled")).unwrap();
    let mut app = app.build().unwrap();
    let polls = AtomicUsize::new(0);
    let stop = || polls.fetch_add(1, Ordering::Relaxed) == 2;
    assert_eq!(
        app.step(&3, CancelSignal::new(&stop)),
        Err(StepError::Cancelled)
    );
    assert_eq!((*app.state(), app.work_left()), (0, 94));
}

#[test]
fn a_poisoned_stage_cannot_reach_the_next_system() {
    let mut app = app(2);
    app.on_verify(|_, ctx| {
        let _ = ctx.work().charge(u64::MAX);
        Ok(VerifyAction::Accept)
    })
    .unwrap();
    app.on_observe(|_, _| panic!("unverified")).unwrap();
    let mut app = app.build().unwrap();
    assert_eq!(app.step(&1, RUN), Err(StepError::Budget));
    assert_eq!((*app.state(), app.work_left()), (0, 96));
}

#[cfg(feature = "viewport")]
fn extract(
    source: Presentation<'_, Tank>,
    _: &ViewRequest,
    ctx: &mut StepContext<'_>,
) -> Result<SceneFrame, &'static str> {
    ctx.work().charge(4).map_err(|_| "display")?;
    let value = match source {
        Presentation::Committed(value) => *value,
        Presentation::Refused {
            current,
            observation,
            ..
        } => {
            assert_eq!(current, observation);
            *observation
        }
        Presentation::Pending {
            current,
            scratch,
            delta,
            observation,
            ..
        } => {
            assert_eq!(*current + *delta, *scratch);
            assert_eq!(scratch, observation);
            *observation
        }
    };
    let mut frame = SceneFrame::from_mesh(Mesh::new(
        PrimitiveTopology::TriangleList,
        Box::new([
            Vec3::ZERO,
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
        ]),
    ));
    frame.controls = Box::new([ViewportControl::Timeline {
        time_base: None,
        frames: value,
        saved_times: Box::new([]),
    }]);
    Ok(frame)
}

#[cfg(feature = "viewport")]
#[test]
fn presentation_is_explicit_and_preview_does_not_publish_state() {
    let mut app = app(1);
    app.add_view(ViewId::DEFAULT, extract).unwrap();
    let mut app = app.build().unwrap();
    app.step(&3, RUN).unwrap();
    let mut display = 11;
    let pending = app.prepare(&4, RUN).unwrap();
    let frame = pending
        .present(&ViewRequest::default(), &mut display, RUN)
        .unwrap();
    assert!(matches!(
        frame.controls[0],
        ViewportControl::Timeline { frames: 7, .. }
    ));
    drop(pending);
    let frame = app
        .present(&ViewRequest::default(), &mut display, RUN)
        .unwrap();
    assert!(matches!(
        frame.controls[0],
        ViewportControl::Timeline { frames: 3, .. }
    ));
    assert!(matches!(
        app.present(&ViewRequest::default(), &mut display, RUN),
        Err(StepError::Budget)
    ));
    assert_eq!((*app.state(), app.work_left(), display), (3, 92, 0));
    let pending = app.prepare(&0, RUN).unwrap();
    display = 5;
    let frame = pending
        .present(&ViewRequest::default(), &mut display, RUN)
        .unwrap();
    assert!(matches!(
        frame.controls[0],
        ViewportControl::Timeline { frames: 3, .. }
    ));
    assert_eq!(display, 0);
    assert!(matches!(
        pending.present(&ViewRequest::default(), &mut display, RUN),
        Err(StepError::Budget)
    ));
}

#[cfg(feature = "viewport")]
#[test]
fn missing_presenter_bills_each_request_before_reporting_no_frame() {
    let mut app = app(0).build().unwrap();
    let mut display = 2;
    assert!(matches!(
        app.present(&ViewRequest::default(), &mut display, RUN),
        Err(StepError::NoFrame)
    ));
    assert_eq!(display, 1);
    let pending = app.prepare(&1, RUN).unwrap();
    assert!(matches!(
        pending.present(&ViewRequest::default(), &mut display, RUN),
        Err(StepError::NoFrame)
    ));
    assert_eq!(display, 0);
    drop(pending);
    assert!(matches!(
        app.present(&ViewRequest::default(), &mut display, RUN),
        Err(StepError::Budget)
    ));
    assert_eq!(app.work_left(), 96);
}

#[cfg(feature = "viewport")]
#[test]
fn cancelled_extraction_discards_the_frame_and_keeps_the_display_debit() {
    let mut app = app(1);
    app.add_view(ViewId::DEFAULT, extract).unwrap();
    let app = app.build().unwrap();
    let mut display = 10;
    let polled = core::sync::atomic::AtomicBool::new(false);
    let stop = || polled.swap(true, Ordering::Relaxed);
    assert!(matches!(
        app.present(
            &ViewRequest::default(),
            &mut display,
            CancelSignal::new(&stop)
        ),
        Err(StepError::Cancelled)
    ));
    assert_eq!((app.work_left(), app.steps_left(), display), (100, 10, 5));
}

#[cfg(feature = "viewport")]
#[test]
fn duplicate_presenters_poison_the_whole_schedule() {
    let mut app = app(3);
    app.add_view(ViewId::DEFAULT, extract).unwrap();
    assert_eq!(
        app.add_view(ViewId::DEFAULT, extract).err(),
        Some(ScheduleError::DuplicateView)
    );
    assert_eq!(app.build().err(), Some(ScheduleError::DuplicateView));
}

#[cfg(feature = "viewport")]
#[test]
fn immutable_views_are_bounded_and_only_charge_the_viewer() {
    let mut full = app(17);
    let mut builder = app(16);
    for id in 0..MAX_VIEWS as u16 {
        full.add_view(ViewId(id), extract).unwrap();
        if id != 15 {
            builder.add_view(ViewId(id), extract).unwrap();
        }
    }
    let alternate = ViewRequest::new(ViewId(15))
        .with_compare(CompareMode::SignedDifference)
        .with_slice(SliceAxis::Z, 2)
        .with_frame_range(3, 7);
    builder
        .add_view(alternate.view, |source, request, ctx| {
            assert_eq!(request.view, ViewId(15));
            assert_eq!(request.compare, Some(CompareMode::SignedDifference));
            assert_eq!(request.slice, Some((SliceAxis::Z, 2)));
            assert_eq!(request.frame_range, Some([3, 7]));
            ctx.work().charge(1).map_err(|_| "alternate")?;
            extract(source, request, ctx)
        })
        .unwrap();
    assert_eq!(
        full.add_view(ViewId(16), extract).err(),
        Some(ScheduleError::Full)
    );
    assert_eq!(full.build().err(), Some(ScheduleError::Full));
    let app = builder.build().unwrap();
    let mut display = 13;
    app.present(&alternate, &mut display, RUN).unwrap();
    app.present(&ViewRequest::default(), &mut display, RUN)
        .unwrap();
    let mut request = ViewRequest::new(ViewId(16));
    assert_eq!(
        app.present(&request, &mut display, RUN).err(),
        Some(StepError::NoFrame)
    );
    request.view = ViewId::DEFAULT;
    request.frame_range = Some([2, 2]);
    assert_eq!(
        app.present(&request, &mut display, RUN).err(),
        Some(StepError::NoFrame)
    );
    assert_eq!((app.work_left(), app.steps_left(), display), (100, 10, 0));
}
