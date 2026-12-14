use issy_lifecycle::bounds::Bounds;

fn main() {
    let mut bounds = match Bounds::new(1, 9) {
        Ok(bounds) => bounds,
        Err(_) => panic!(),
    };
    bounds.pair.left = 0;
}
