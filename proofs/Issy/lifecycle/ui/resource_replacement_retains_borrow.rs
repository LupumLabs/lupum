use issy_lifecycle::release::borrowed::{Borrowed, Readiness};
use issy_lifecycle::runtime::{Finish, with_runtime};

fn main() {
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, Readiness { ready: false }),
                |_| (),
            )
            .unwrap_or_else(|_| panic!());
        if let Finish::Retryable(mut remaining) = retiring.try_finish_resource(runtime) {
            let _ = remaining.replace_resource(11);
            target = 9;
            let _ = remaining.try_finish_resource(runtime);
        }
    });
}
