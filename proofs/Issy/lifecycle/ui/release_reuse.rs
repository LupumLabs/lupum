use issy_lifecycle::release::{Attempt, Release};

struct Close;
impl Release for Close {
    fn try_release(self) -> Attempt<Self> {
        Attempt::Retryable(self)
    }
}

fn main() {
    let close = Close;
    let _pending = close.try_release();
    let _again = close.try_release();
}
