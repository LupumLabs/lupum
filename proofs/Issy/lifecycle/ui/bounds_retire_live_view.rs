use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::release::{
    Attempt,
    borrowed::{Borrowed, ReleaseResource},
};
use issy_lifecycle::runtime::with_runtime;

struct Keep;

impl ReleaseResource<Bounds> for Keep {
    fn try_release(self, _: &mut Bounds) -> Attempt<Self> {
        Attempt::Retryable(self)
    }
}

fn main() {
    let mut resource = match Bounds::new(1, 9) {
        Ok(bounds) => bounds,
        Err(_) => panic!(),
    };
    with_runtime(|runtime| {
        let (_, mut retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut resource, Keep),
                |_| (),
            )
            .unwrap_or_else(|_| panic!());
        let view: &Bounds = retiring.resource_mut();
        let finish = retiring.try_finish_resource(runtime);
        assert_eq!(view.lower(), 1);
        drop(finish);
    });
}
