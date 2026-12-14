//! Parallel generators, free composition, and an inner nerve face.
use affectus::SimplexMap;
use potentia::{Incidence, Nerve, Quiv, QuivMap};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let q = Quiv::new(
        ["Input", "Middle", "Output"],
        [
            Incidence::new(0, 1),
            Incidence::new(0, 1),
            Incidence::new(1, 2),
            Incidence::new(1, 1),
        ],
    )?;
    let f = q.arrow(0).unwrap().path::<4>()?;
    let g = q.arrow(2).unwrap().path::<4>()?;
    let fg = f.then(&g)?;
    assert_ne!(fg, q.path::<4>(0, &[1, 2])?);
    let spine = Nerve::new(fg, [0, 1, 2])?;
    let face = spine.reindex(SimplexMap::<2, 3>::coface(1)?);
    assert_eq!(face.morphism(0), Some(fg));
    assert_eq!(QuivMap::identity(&q).map_path(&fg)?, fg);
    println!("{fg:?}; inner face {face:?}");
    Ok(())
}
