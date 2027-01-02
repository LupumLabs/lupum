//! Compile both public vocabularies together, including unused names.
#![deny(ambiguous_glob_reexports)]

pub use bevy::prelude::*;
pub use lupum::prelude::*;

#[derive(Resource)]
struct Level(u32);
impl EnvResource for Level {}

#[test]
fn separate_resource_owners_need_no_type_aliases() {
    let mut host = App::new();
    host.insert_resource(Level(3));
    let world: &World = host.world();
    let mut solver = EnvWorld::new(1);
    solver.insert_resource(Level(7)).unwrap();
    assert_eq!(world.resource::<Level>().0, 3);
    assert_eq!(solver.get_resource::<Level>().unwrap().0, 7);
    assert_eq!(Transform::IDENTITY.rotation, Quat::IDENTITY);
    assert_eq!(GateMode::AllSteps, GateMode::default());
}

#[test]
fn ecs_schedules_and_lupum_limits_keep_distinct_meanings() {
    use bevy_app::prelude::*;
    use bevy_ecs::prelude::*;
    use lupum::prelude::*;
    let mut app = App::new();
    app.add_systems(Update, || {});
    let _: Schedule = Schedule::default();
    let limits = Limits::new(1, 2, 3).unwrap();
    assert_eq!(limits.work(), 2);
}

#[test]
fn rlvr_and_viewport_prelude_exports_coexist_with_bevy() {
    #[allow(dead_code)]
    fn assert_generic_exports<'a, E: Environment, V: Verifier<E>>(
        _: Option<&VerifierSession<'a, E, V>>,
        _: Option<Presentation<'a, E>>,
    ) {
    }

    let sum = ExactSum64::from_f64(1.5).unwrap();
    assert_eq!(sum.signum(), 1);
    let _lane_score: Option<LaneScore> = None;
    let _batch: Option<EpisodeBatch> = None;
    let view = ViewId(0);
    let request = ViewRequest::new(view);
    assert_eq!(request.view, view);
    let _policy = ViewportPolicy::new(1024, 1024);
    let _builder = SceneBuilder::new(lupum::viewport::MeshSource::Screen);
    let _scaling = OrthoScaling::FixedVertical { height: 2.0 };
    let _camera: Option<ViewportCamera> = None;
}
