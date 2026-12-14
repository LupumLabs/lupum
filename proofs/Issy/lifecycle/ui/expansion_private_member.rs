use core::marker::PhantomData;
use issy_lifecycle::bounds_scope::Member;

fn main() {
    let member = Member {
        index: 2,
        brand: PhantomData,
    };
    assert_eq!(member.index(), 2);
}
