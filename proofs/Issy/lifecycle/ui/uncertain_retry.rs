use issy_lifecycle::release::{Attempt, Release};
use issy_lifecycle::runtime::{Finish, with_runtime};

struct Close;
impl Release for Close {
    fn try_release(self) -> Attempt<Self> {
        Attempt::uncertain(self)
    }
}

fn main() {
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group((), |_: &mut (), _| {}, Close, |_| ())
            .unwrap_or_else(|_| panic!());
        if let Finish::Uncertain(uncertain) = retiring.try_finish(runtime) {
            uncertain.try_finish(runtime);
        }
    });
}
