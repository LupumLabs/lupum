use issy_lifecycle::release::Attempt;
use issy_lifecycle::release::borrowed::{Borrowed, ReleaseResource};
use issy_lifecycle::runtime::{Finish, with_runtime};

struct Unknown;

impl ReleaseResource<u32> for Unknown {
    fn try_release(self, _: &mut u32) -> Attempt<Self> {
        Attempt::uncertain(self)
    }
}

fn main() {
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, Unknown),
                |_| (),
            )
            .unwrap_or_else(|_| panic!());
        if let Finish::Uncertain(remaining) = retiring.try_finish_resource(runtime) {
            let _ = remaining.try_finish_resource(runtime);
        }
    });
}
