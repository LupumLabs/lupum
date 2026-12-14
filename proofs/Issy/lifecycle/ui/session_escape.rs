use issy_lifecycle::runtime::with_runtime;

fn main() {
    with_runtime(|runtime| {
        let _ = runtime.with_group((), |_: &mut (), _| {}, (), |session| session);
    });
}
