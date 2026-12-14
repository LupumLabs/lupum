use issy_lifecycle::runtime::with_runtime;

fn main() {
    let mut audit = 0;
    with_runtime(|runtime| {
        let _ = runtime.with_group(
            (),
            |_: &mut (), _| audit = 1,
            (),
            |session| {
                audit = 2;
                session.dispatch();
            },
        );
    });
}
