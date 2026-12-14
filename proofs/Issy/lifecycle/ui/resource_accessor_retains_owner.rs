use issy_lifecycle::release::borrowed::{Borrowed, Readiness};
use issy_lifecycle::runtime::with_runtime;

fn main() {
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, mut retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, Readiness { ready: false }),
                |_| (),
            )
            .unwrap_or_else(|_| panic!());
        let resource = retiring.resource_mut();
        let _ = retiring.try_finish_resource(runtime);
        *resource = 9;
    });
}
