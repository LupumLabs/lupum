use issy_lifecycle::release::{Attempt, Release};

struct Close;
impl Release for Close {
    fn try_release(self) -> Attempt<Self> {
        Attempt::uncertain(self)
    }
}

fn main() {
    if let Attempt::Uncertain(remaining) = Close.try_release() {
        let _again = remaining.0.try_release();
    }
}
