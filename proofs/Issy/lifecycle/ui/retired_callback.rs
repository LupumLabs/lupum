use issy_lifecycle::runtime::with_runtime;

fn main() {
    with_runtime(|runtime| {
        let (_, mut retiring) = runtime
            .with_group((), |_: &mut (), _| {}, (), |_| ())
            .unwrap_or_else(|_| panic!());
        retiring.dispatch();
    });
}
