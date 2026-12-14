//! Indexing, masks, and every refusal.

use cubical::KernelError;

#[test]
fn index_decode_round_trip() {
    fn round<const K: usize>(extent: [usize; K]) {
        let n = cubical::cells(&extent).expect("small box");
        for c in 0..n {
            let v = cubical::decode(&extent, c).expect("below cells");
            assert!(cubical::inside(&extent, &v));
            assert_eq!(cubical::index(&extent, &v), Ok(c));
        }
        assert_eq!(cubical::decode(&extent, n), Err(KernelError::Vertex));
    }
    round::<0>([]);
    round([0]);
    round([4]);
    round([2, 3]);
    round([1, 0, 2]);
    round([3, 1, 2, 1]);
    round([1; 16]);
    // Axis 0 is least significant.
    assert_eq!(cubical::index(&[2, 3], &[1, 0]), Ok(1));
    assert_eq!(cubical::index(&[2, 3], &[0, 1]), Ok(3));
    assert_eq!(cubical::index(&[2, 3], &[2, 3]), Ok(11));
}

#[test]
fn inside_and_cells() {
    assert!(cubical::inside(&[2, 3], &[2, 3]));
    assert!(!cubical::inside(&[2, 3], &[3, 0]));
    assert!(!cubical::inside(&[2, 3], &[0, 4]));
    assert!(cubical::inside::<0>(&[], &[]));
    assert_eq!(cubical::cells::<0>(&[]), Ok(1));
    assert_eq!(cubical::cells(&[0, 0]), Ok(1));
    assert_eq!(cubical::cells(&[2, 3]), Ok(12));
    assert_eq!(cubical::cells(&[usize::MAX - 1]), Ok(usize::MAX));
}

#[test]
fn card_and_odd() {
    let mut a: u32 = 0;
    for _ in 0..100_000 {
        assert_eq!(cubical::card(a), a.count_ones());
        assert_eq!(cubical::odd(a), a.count_ones() % 2 == 1);
        a = a.wrapping_mul(2_654_435_761).wrapping_add(12_345);
    }
    assert_eq!(cubical::card(u32::MAX), 32);
    assert!(!cubical::odd(u32::MAX));
}

#[test]
fn masks_beyond_the_axes() {
    let extent = [1, 1];
    let marks = [true; 4];
    assert_eq!(cubical::below(&extent, &marks, &[1, 1], 0b100), Ok(false));
    assert_eq!(cubical::above(&extent, &marks, &[0, 0], 0b100), Ok(false));
    assert_eq!(
        cubical::cube_below(&extent, &marks, &[1, 1], 0b111),
        Ok(false)
    );
    assert_eq!(
        cubical::cube_below(&extent, &marks, &[1, 1], 0b11),
        Ok(true)
    );
    assert_eq!(cubical::below(&extent, &marks, &[1, 1], 1 << 31), Ok(false));
    // Zero coordinate in the mask, and a step out of the box.
    assert_eq!(cubical::below(&extent, &marks, &[0, 1], 0b01), Ok(false));
    assert_eq!(cubical::above(&extent, &marks, &[1, 0], 0b01), Ok(false));
    // A vertex beyond the box can have a legal vertex below it.
    assert_eq!(cubical::below(&extent, &marks, &[2, 1], 0b01), Ok(true));
    assert_eq!(
        cubical::above(&extent, &marks, &[usize::MAX, 0], 0b01),
        Ok(false)
    );
}

#[test]
fn refuses_length() {
    let extent = [1, 1];
    let short = [true; 3];
    let marks = [true; 4];
    let v = [0, 0];
    assert_eq!(
        cubical::legal(&extent, &short, &v),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::below(&extent, &short, &v, 0),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::above(&extent, &short, &v, 0),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::cube_below(&extent, &short, &v, 0),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::top_filling(&extent, &short),
        Err(KernelError::Length)
    );
    assert_eq!(cubical::chordal(&extent, &short), Err(KernelError::Length));
    assert_eq!(
        cubical::diamond_free(&extent, &short),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::pair_graph(&extent, &short, &v),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::euler_at(&extent, &short, &[0; 4], &v),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[0; 5], &v),
        Err(KernelError::Length)
    );
    let mut out = [9i64; 5];
    assert_eq!(
        cubical::euler_table(&extent, &marks, &mut out),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::certified_table(&extent, &marks, &mut out),
        Err(KernelError::Length)
    );
    assert_eq!(out, [9; 5]);
    let mut out = [9i64; 4];
    assert_eq!(
        cubical::euler_table(&extent, &short, &mut out),
        Err(KernelError::Length)
    );
    assert_eq!(
        cubical::certified_table(&extent, &short, &mut out),
        Err(KernelError::Length)
    );
    assert_eq!(out, [9; 4]);
}

#[test]
fn refuses_vertex() {
    assert_eq!(cubical::index(&[1, 2], &[2, 0]), Err(KernelError::Vertex));
    assert_eq!(cubical::index(&[1, 2], &[0, 3]), Err(KernelError::Vertex));
    assert_eq!(cubical::decode(&[1, 2], 6), Err(KernelError::Vertex));
    assert_eq!(
        cubical::decode(&[1, 2], usize::MAX),
        Err(KernelError::Vertex)
    );
    // Outside the box is illegal, not refused.
    assert_eq!(cubical::legal(&[1, 2], &[true; 6], &[2, 0]), Ok(false));
}

#[test]
fn refuses_axes() {
    let extent = [1usize; 17];
    assert_eq!(cubical::cells(&extent), Err(KernelError::Axes));
    assert_eq!(cubical::index(&extent, &[0; 17]), Err(KernelError::Axes));
    assert_eq!(cubical::decode(&extent, 0), Err(KernelError::Axes));
    assert_eq!(
        cubical::legal(&extent, &[], &[0; 17]),
        Err(KernelError::Axes)
    );
    assert_eq!(cubical::top_filling(&extent, &[]), Err(KernelError::Axes));
    assert_eq!(cubical::cells(&[0usize; 17]), Err(KernelError::Axes));
    assert_eq!(cubical::cells(&[1usize; cubical::MAX_AXES]), Ok(1 << 16));
}

#[test]
fn refuses_size() {
    assert_eq!(cubical::cells(&[usize::MAX]), Err(KernelError::Size));
    assert_eq!(cubical::cells(&[usize::MAX, 0]), Err(KernelError::Size));
    // Each extent plus one fits; the product of the radices does not, on any
    // pointer width.
    assert_eq!(cubical::cells(&[usize::MAX - 1, 1]), Err(KernelError::Size));
    assert_eq!(cubical::index(&[usize::MAX], &[0]), Err(KernelError::Size));
    assert_eq!(cubical::decode(&[usize::MAX], 0), Err(KernelError::Size));
    assert_eq!(
        cubical::legal(&[usize::MAX], &[], &[0]),
        Err(KernelError::Size)
    );
    let mut out: [i64; 0] = [];
    assert_eq!(
        cubical::certified_table(&[usize::MAX - 1, 1], &[], &mut out),
        Err(KernelError::Size)
    );
}

#[test]
fn refuses_overflow() {
    // In the full square, the recursion at 11 is out[01] + out[10] - out[00].
    let extent = [1, 1];
    let marks = [true; 4];
    let top = [1, 1];
    let max = i64::MAX;
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[0, max, max, 0], &top),
        Err(KernelError::Overflow)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[-1, max, 0, 0], &top),
        Err(KernelError::Overflow)
    );
    let min = i64::MIN;
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[1, min, 0, 0], &top),
        Err(KernelError::Overflow)
    );
    // Partial sums beyond i64 do not refuse when the sum fits.
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[max, max, max, 0], &top),
        Ok(max)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[0, min, min, min], &top),
        Err(KernelError::Overflow)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[min, 0, 0, 0], &top),
        Err(KernelError::Overflow)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[1, 0, min, 0], &top),
        Err(KernelError::Overflow)
    );
    assert_eq!(
        cubical::euler_at(&extent, &marks, &[0, min, 0, 0], &top),
        Ok(min)
    );
}
