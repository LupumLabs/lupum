//! A bounded retry through the public retirement interface.

use super::release::borrowed::{Borrowed, ReleaseResource};
use super::runtime::{Finish, Retiring, Runtime};

pub fn finish_twice<'a, 'id, S, X: ReleaseResource<u32>>(
    owner: Retiring<'id, S, Borrowed<'a, u32, X>>,
    runtime: &mut Runtime<'id>,
    replacement: u32,
) -> Finish<'id, S, Borrowed<'a, u32, X>> {
    match owner.try_finish_resource(runtime) {
        Finish::Retryable(mut remaining) => {
            *remaining.resource_mut() = replacement;
            remaining.try_finish_resource(runtime)
        }
        other => other,
    }
}
