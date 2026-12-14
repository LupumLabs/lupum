use issy_lifecycle::runtime::with_runtime;

fn main() {
    with_runtime(|outer| {
        let (event, _) = outer
            .with_group(
                (),
                |_: &mut (), _| {},
                (),
                |session| session.notification(1),
            )
            .unwrap_or_else(|_| panic!());
        with_runtime(|inner| {
            let _ = inner.enqueue(event);
        });
    });
}
