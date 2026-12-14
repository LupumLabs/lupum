use issy_lifecycle::release::borrowed::{Borrowed, Readiness};
use issy_lifecycle::runtime::with_runtime;

fn main() {
    let mut target = 7;
    with_runtime(|outer| {
        let (_, retiring) = outer
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, Readiness { ready: true }),
                |_| (),
            )
            .unwrap_or_else(|_| panic!());
        with_runtime(|inner| {
            let _ = retiring.try_finish_resource(inner);
        });
    });
}
