//! A local display grant, independent of transport and solver budgets.

use lupum::{
    CancelSignal, EnvAppBuilder, Operation, PendingSettlement, Presentation, Receipt, Rollout,
    StepContext, viewport::*,
};

type Extractor<C> = fn(
    Presentation<'_, C>,
    &ViewRequest,
    &mut StepContext<'_>,
) -> Result<SceneFrame, <C as lupum::Environment>::Error>;

pub fn session<C: Operation<Scratch = ()>>(
    initial: C::State,
    extract: Extractor<C>,
    choice: ControlBinding<C::Action>,
) -> Rollout<C> {
    let manifest = C::manifest().unwrap();
    let limits = manifest.limits();
    let mut app = EnvAppBuilder::<C>::new(initial, (), limits, 1);
    app.add_view(ViewId::DEFAULT, extract).unwrap();
    let mut bindings = ControlBindings::default();
    bindings.insert(0, choice).unwrap();
    Rollout::trusted_native_with_viewport(
        manifest.name(),
        app.build().unwrap(),
        &super::support::policy(manifest),
        limits,
        ViewportPolicy::new(2048, 32).allow_controls(),
        bindings,
    )
    .unwrap()
}

pub fn publish<C: Operation>(step: PendingSettlement<'_, C>) -> &Receipt {
    step.stage_presentation(&ViewRequest::default(), &mut 33, CancelSignal::NEVER)
        .unwrap()
        .commit()
        .unwrap()
}

pub fn check_committed<C: Operation>(run: &Rollout<C>, index: u32) {
    let scene = run.displayed().unwrap();
    assert!(
        matches!(&*scene.frame().controls, [ViewportControl::Choice {selected, ..}] if *selected == index)
    );
    let fresh = run
        .present(&ViewRequest::default(), &mut 33, CancelSignal::NEVER)
        .unwrap();
    assert_eq!(&fresh, scene);
}

pub fn unsupported_requests() -> [ViewRequest; 3] {
    let mut requests = [ViewRequest::default(); 3];
    requests[0].compare = Some(CompareMode::SideBySide);
    requests[1].slice = Some((SliceAxis::X, 0));
    requests[2].frame_range = Some([0, 1]);
    requests
}

pub fn bars(scene: &ViewportScene, layer: usize) -> &[f32] {
    let RenderLayer::Series1D(series) = &scene.frame().layers[layer] else {
        panic!("missing series")
    };
    assert_eq!(series.style, SeriesStyle::Bars);
    let SeriesData::Samples(values) = &series.data else {
        panic!("expected samples")
    };
    values
}
